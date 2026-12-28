import Mathlib

/- FRACTAL_CANDIDATES | PreLean r1 | Lean v4.33.0
   Mathlib db584cd6d46c92f209a44c0f1c829460d327499d
   Source candidate. Compilation pending. -/

/- FractalCandidates/Spine/Basic.lean -/
/-!
Shared definitions. Index n in Lean corresponds to j = n+1 in the text.
S n is the sum starting at n, so the remaining tail is S (n+1).
The real Dirichlet series starts at 2 and is used only for s ≥ 5.
-/
noncomputable section
open Filter Topology Set
namespace FractalCandidates

def A (s : ℕ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 2)⁻¹ ^ s
def S (n : ℕ) : ℝ := A (2*n+5)
def w (n : ℕ) : ℝ := S n - S (n+1)

abbrev Bits := ℕ → Fin 2
def k (a : Bits) : ℝ := ∑' n, w n * (a n : ℝ)
def K : Set ℝ := Set.range k
def sumset (m : ℕ) : Set ℝ :=
  Set.range (fun x : Fin m → K => ∑ i, (x i : ℝ))

structure ScaleSpec : Prop where
  pos : ∀ n, 0 < S n
  lower : ∀ n, 3 * S (n+1) < w n
  upper : ∀ n, w n < 4 * S (n+1)
  decreasing : StrictAnti (fun n => w n / S (n+1))
  asymp : Tendsto (fun n => (4 : ℝ)^n * S n) atTop (𝓝 (1/32 : ℝ))

namespace ScaleSpec
variable (h : ScaleSpec)
include h

theorem wpos (n : ℕ) : 0 < w n := by
  linarith [h.pos (n+1), h.lower n]

theorem vanishes : Tendsto S atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)).mul h.asymp
  have he (n : ℕ) : (4 : ℝ)⁻¹ ^ n * (4^n * S n) = S n := by
    rw [inv_pow, inv_mul_cancel_left₀ (by positivity : (4 : ℝ)^n ≠ 0)]
  simpa only [he, zero_mul] using ht

theorem shifted_asymp :
    Tendsto (fun n => (4 : ℝ)^n * S (n+1)) atTop (𝓝 (1/128 : ℝ)) := by
  have t := (h.asymp.comp (tendsto_add_atTop_nat 1)).div_const (4 : ℝ)
  simp only [Function.comp_def, pow_succ] at t
  convert t using 1
  · ext n
    ring
  · norm_num

theorem weight_asymp :
    Tendsto (fun n => (4 : ℝ)^n * w n) atTop (𝓝 (3/128 : ℝ)) := by
  simpa only [w, mul_sub, show (1/32 : ℝ) - 1/128 = 3/128 by norm_num] using
    h.asymp.sub h.shifted_asymp

theorem ratio_limit :
    Tendsto (fun n => w n / S (n+1)) atTop (𝓝 3) := by
  have hl := h.weight_asymp.div h.shifted_asymp (by norm_num)
  convert hl using 1
  · ext n
    exact (mul_div_mul_left _ _ (by positivity : (4 : ℝ)^n ≠ 0)).symm
  · norm_num

theorem tail (n : ℕ) : HasSum (fun k : ℕ => w (k+n)) (S n) := by
  have tel (m : ℕ) : (∑ i ∈ Finset.range m, w (i+n)) = S n - S (m+n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, w, Nat.succ_add]
      ring
  have hs : Summable (fun k => w (k+n)) :=
    summable_of_sum_range_le (c := S n) (fun k => (h.wpos _).le) fun m => by
      rw [tel]
      exact sub_le_self _ (h.pos _).le
  apply (hasSum_iff_tendsto_nat hs).2
  simp_rw [tel]
  simpa only [Function.comp_def, sub_zero] using
    (tendsto_const_nhds (x := S n)).sub (h.vanishes.comp (tendsto_add_atTop_nat n))

theorem total : HasSum w (S 0) := by simpa using h.tail 0

end ScaleSpec
end FractalCandidates

end

/- FractalCandidates/Spine/Dimension.lean -/
/-!
BX02.  Variable finite alphabets and Hausdorff dimension.
The upper bound uses finite prefix covers. For the lower bound we recover
the usual base-q expansion from the code. The resulting Hölder map covers
[0,1], which avoids building a separate measure on the sequence space.
-/

noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace FractalCandidates

section Coding

variable {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def code (d : ℕ → Fin q → E) (x : ℕ → Fin q) : E :=
  ∑' n, w n • d n (x n)

structure Alphabet (d : ℕ → Fin q → E) (δ L B : ℝ) : Prop where
  card : 2 ≤ q
  pos : 0 < δ
  nonneg : 0 ≤ L
  gap : L < 3 * δ
  bounded : ∀ n i, ‖d n i‖ ≤ B
  separated : ∀ n i j, i ≠ j → δ ≤ dist (d n i) (d n j)
  diam : ∀ n i j, dist (d n i) (d n j) ≤ L

structure CodeSpec (d : ℕ → Fin q → E) : Prop where
  inj : Function.Injective (code d)
  embedding : Topology.IsEmbedding (code d)
  dimension : dimH (Set.range (code d)) = ENNReal.ofReal (Real.log q / Real.log 4)

variable [CompleteSpace E] {d : ℕ → Fin q → E} {δ L B : ℝ}

theorem summable_code (hs : ScaleSpec) (hd : Alphabet d δ L B) (x : ℕ → Fin q) :
    Summable (fun n => w n • d n (x n)) := by
  have hw : Summable w := hs.total.summable
  refine Summable.of_norm_bounded (hw.mul_right B) fun n => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs.wpos n)]
  exact mul_le_mul_of_nonneg_left (hd.bounded n _) (hs.wpos n).le

theorem continuous_code (hs : ScaleSpec) (hd : Alphabet d δ L B) :
    Continuous (code d) := by
  have hw : Summable w := hs.total.summable
  unfold code
  refine continuous_tsum (u := fun n => w n * B) ?_ (hw.mul_right B) ?_
  · intro n
    have hc : Continuous (d n) := continuous_of_discreteTopology
    exact continuous_const.smul (hc.comp (continuous_apply n))
  · intro n x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs.wpos n)]
    exact mul_le_mul_of_nonneg_left (hd.bounded n _) (hs.wpos n).le

/-- Uniform remainder estimate after any given prefix. -/
theorem code_remainder (hs : ScaleSpec) (hd : Alphabet d δ L B)
    (x y : ℕ → Fin q) (j : ℕ) :
    ‖code d x - code d y -
      ∑ i ∈ Finset.range j, (w i • d i (x i) - w i • d i (y i))‖ ≤ S j * L := by
  have h := (summable_code hs hd x).sub (summable_code hs hd y)
  unfold code
  rw [← (summable_code hs hd x).tsum_sub (summable_code hs hd y),
      ← h.sum_add_tsum_nat_add j, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((hs.tail j).mul_right L) fun k => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hs.wpos _), ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hd.diam _ _ _) (hs.wpos _).le

private theorem scale_bounds (hs : ScaleSpec) (n : ℕ) :
    (1 : ℝ) / 32 ≤ 4 ^ n * S n ∧ (4 : ℝ) ^ n * S n ≤ S 0 := by
  have hm : Antitone (fun j => (4 : ℝ) ^ j * S j) := by
    refine antitone_nat_of_succ_le fun j => ?_
    have hj := hs.lower j
    unfold w at hj
    change (4 : ℝ) ^ (j+1) * S (j+1) ≤ 4 ^ j * S j
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨ge_of_tendsto hs.asymp ((eventually_ge_atTop n).mono fun _ h => hm h),
    by simpa using hm (Nat.zero_le n)⟩

theorem code_dist_upper (hs : ScaleSpec) (hd : Alphabet d δ L B)
    (x y : ℕ → Fin q) (n : ℕ) (hxy : ∀ i < n, x i = y i) :
    dist (code d x) (code d y) ≤ S 0 * L / 4 ^ n := by
  have hz : (∑ i ∈ Finset.range n, (w i • d i (x i) - w i • d i (y i))) = 0 := by
    exact Finset.sum_eq_zero fun i hi => by rw [hxy i (Finset.mem_range.mp hi), sub_self]
  have hr := code_remainder hs hd x y n
  rw [hz, sub_zero, ← dist_eq_norm] at hr
  apply hr.trans
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 ^ n)]
  calc
    _ = (4 : ℝ) ^ n * S n * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (scale_bounds hs n).2 hd.nonneg

theorem code_dist_lower (hs : ScaleSpec) (hd : Alphabet d δ L B)
    (x y : ℕ → Fin q) (hxy : x ≠ y) :
    ((3 * δ - L) / 128) / 4 ^ (PiNat.firstDiff x y) ≤ dist (code d x) (code d y) := by
  let j := PiNat.firstDiff x y
  have hz : (∑ i ∈ Finset.range j, (w i • d i (x i) - w i • d i (y i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : x i = y i := PiNat.apply_eq_of_lt_firstDiff (Finset.mem_range.mp hi)
    rw [hi', sub_self]
  have hr := code_remainder hs hd x y (j+1)
  rw [Finset.sum_range_succ, hz, zero_add, ← smul_sub] at hr
  let a := code d x - code d y
  let b := w j • (d j (x j) - d j (y j))
  have hb : w j * δ ≤ ‖b‖ := by
    unfold b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs.wpos j), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hd.separated _ _ _ (PiNat.apply_firstDiff_ne hxy))
      (hs.wpos j).le
  have ha : ‖b‖ ≤ ‖a‖ + S (j+1) * L := by
    calc
      ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl hr
  have aux : (1 / 128 : ℝ) ≤ 4 ^ j * S (j+1) := by
    have h := (scale_bounds hs (j+1)).1
    rw [pow_succ] at h
    linarith
  change ((3 * δ - L) / 128) / 4 ^ j ≤ dist _ _
  rw [dist_eq_norm]
  calc
    _ ≤ (3 * δ - L) * S (j+1) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ j)]
      nlinarith only [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hd.gap.le)]
    _ ≤ ‖a‖ := by linarith [hb.trans ha, mul_le_mul_of_nonneg_right (hs.lower j).le hd.pos.le]

theorem code_injective (hs : ScaleSpec) (hd : Alphabet d δ L B) :
    Function.Injective (code d) := by
  intro x y he
  by_contra hxy
  have h := code_dist_lower hs hd x y hxy
  rw [he, dist_self] at h
  have hp := sub_pos.mpr hd.gap
  exact (not_lt.mpr h) (by positivity)

theorem code_embedding (hs : ScaleSpec) (hd : Alphabet d δ L B) :
    Topology.IsEmbedding (code d) :=
  ((continuous_code hs hd).isClosedEmbedding (code_injective hs hd)).isEmbedding

end Coding

/-- The symbolic dimension lemma, independent of zeta and linear structure. -/
def DimensionBridge : Prop :=
  ∀ {q : ℕ} {E : Type} [MetricSpace E] {f : (ℕ → Fin q) → E} {c C : ℝ},
    2 ≤ q → 0 < c → 0 ≤ C → Function.Injective f →
    (∀ x y, x ≠ y → c / 4 ^ (PiNat.firstDiff x y) ≤ dist (f x) (f y)) →
    (∀ (x y : ℕ → Fin q) (n : ℕ), (∀ i < n, x i = y i) → dist (f x) (f y) ≤ C / 4 ^ n) →
    dimH (Set.range f) = ENNReal.ofReal (Real.log q / Real.log 4)

section Symbolic

variable {q : ℕ} {E : Type} [MetricSpace E] {f : (ℕ → Fin q) → E}

private theorem fourth_power_identity (hq : 2 ≤ q) {t : ℝ}
    (ht : t = Real.log q / Real.log 4) (n : ℕ) :
    ((4 : ℝ)^n)^t = (q : ℝ)^n := by
  have hql : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hc : (4 : ℝ)^t = (q : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ht,
      mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne',
      Real.exp_log (by linarith : 0 < (q : ℝ))]
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4), hc]

private theorem prefix_upper {C : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hu : ∀ (x y : ℕ → Fin q) (n : ℕ), (∀ i < n, x i = y i) → dist (f x) (f y) ≤ C / 4 ^ n)
    (t : ℝ≥0) (ht : (t : ℝ) = Real.log q / Real.log 4) :
    dimH (Set.range f) ≤ (t : ℝ≥0∞) := by
  classical
  borelize E
  let r (n : ℕ) := ENNReal.ofReal (C / (4 : ℝ)^n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul C
    simpa only [r, inv_pow, div_eq_mul_inv, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal h
  let U (n : ℕ) (p : Fin n → Fin q) := f '' {x : ℕ → Fin q | ∀ i : Fin n, x i = p i}
  have hd (n : ℕ) (p : Fin n → Fin q) : Metric.ediam (U n p) ≤ r n := by
    apply Metric.ediam_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    exact hu x y n fun i hi => (hx ⟨i,hi⟩).trans (hy ⟨i,hi⟩).symm
  have hcov (n : ℕ) : Set.range f ⊆ ⋃ p, U n p := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨fun i : Fin n => x i, x, fun _ => rfl, rfl⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  have hμ := hausdorffMeasure_le_liminf_sum (t : ℝ) (Set.range f) r hr U
    (Eventually.of_forall hd) (Eventually.of_forall hcov)
  refine ne_of_lt (hμ.trans_lt (lt_of_le_of_lt ?_
    (show ENNReal.ofReal (C ^ (t : ℝ)) < ∞ from ENNReal.ofReal_lt_top)))
  apply liminf_le_of_frequently_le'
  refine (Eventually.of_forall fun n => ?_).frequently
  calc
    _ ≤ ∑ _p : Fin n → Fin q, r n ^ (t : ℝ) :=
      Finset.sum_le_sum fun p _ => ENNReal.rpow_le_rpow (hd n p) t.coe_nonneg
    _ = ENNReal.ofReal (C ^ (t : ℝ)) := by
      have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      unfold r
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ C / (4 : ℝ)^n) t.coe_nonneg,
        ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.cast_pow,
        Real.div_rpow hC (by positivity : (0 : ℝ) ≤ 4^n), fourth_power_identity hq ht,
        mul_div_cancel₀ _ (by positivity : (q : ℝ)^n ≠ 0)]

private theorem prefix_lower {c : ℝ} (hq : 2 ≤ q) (hc : 0 < c) (hf : Function.Injective f)
    (hl : ∀ x y, x ≠ y → c / 4 ^ (PiNat.firstDiff x y) ≤ dist (f x) (f y))
    (t : ℝ≥0) (ht : (t : ℝ) = Real.log q / Real.log 4) (htp : 0 < t) :
    (t : ℝ≥0∞) ≤ dimH (Set.range f) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  let g : E → ℝ := fun z => Real.ofDigits (Function.invFun f z)
  have hg (x) : g (f x) = Real.ofDigits x := by
    unfold g
    rw [Function.leftInverse_invFun hf x]
  let K : ℝ≥0 := ⟨(c ^ (t : ℝ))⁻¹, by positivity⟩
  have hhold : HolderOnWith K t g (Set.range f) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    by_cases hxy : x = y
    · simp [hxy]
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg t.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [hg, hg, Real.dist_eq]
    let j := PiNat.firstDiff x y
    calc
      _ ≤ ((q : ℝ) ^ j)⁻¹ :=
        Real.abs_ofDigits_sub_ofDigits_le fun _ hi => PiNat.apply_eq_of_lt_firstDiff hi
      _ = (K : ℝ) * (c / 4 ^ j) ^ (t : ℝ) := by
        change _ = (c ^ (t : ℝ))⁻¹ * _
        rw [Real.div_rpow hc.le (by positivity : (0 : ℝ) ≤ 4^j), fourth_power_identity hq ht,
          ← mul_div_assoc, inv_mul_cancel₀ (by positivity : c ^ (t : ℝ) ≠ 0), one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hl x y hxy) t.coe_nonneg) K.coe_nonneg
  have hinc : Set.Icc (0 : ℝ) 1 ⊆ g '' Set.range f := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Real.ofDigits_SurjOn (b := q) hq hz
    exact ⟨f x, ⟨x,rfl⟩, hg x⟩
  have hone : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_mem_nhds (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1/2)
        (by norm_num : (1 : ℝ)/2 < 1)), Module.finrank_self, Nat.cast_one]
  have h := (dimH_mono hinc).trans (hhold.dimH_image_le htp)
  rw [hone, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr htp.ne'))
    (Or.inl ENNReal.coe_ne_top), one_mul] at h
  exact h

theorem dimensionBridge : DimensionBridge := by
  intro q E _ f c C hq hc hC hf hl hu
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hp := div_pos (Real.log_pos hq') (Real.log_pos (by norm_num : (1 : ℝ) < 4))
  let t : ℝ≥0 := ⟨Real.log q / Real.log 4, hp.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hp.le]
  exact le_antisymm (prefix_upper hq hC hu t rfl)
    (prefix_lower hq hc hf hl t rfl (show 0 < t from hp))

end Symbolic

theorem bx02 (hs : ScaleSpec) (hm : DimensionBridge)
    {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Fin q → E} {δ L B : ℝ} (hd : Alphabet d δ L B) : CodeSpec d := by
  refine ⟨code_injective hs hd, code_embedding hs hd, ?_⟩
  exact hm hd.card (div_pos (sub_pos.mpr hd.gap) (by norm_num : (0 : ℝ) < 128))
    (mul_nonneg (hs.pos 0).le hd.nonneg) (code_injective hs hd)
    (code_dist_lower hs hd) (code_dist_upper hs hd)

theorem bx02_of_scale (hs : ScaleSpec)
    {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Fin q → E} {δ L B : ℝ} (hd : Alphabet d δ L B) : CodeSpec d :=
  bx02 hs dimensionBridge hd

end FractalCandidates

end

/- FractalCandidates/Spine/Expansion.lean -/
/-! Digit expansions with a moving starting index. -/
noncomputable section
open Filter Set Topology
namespace FractalCandidates

variable {q : ℕ}

def series (d : Fin q → ℝ) (n : ℕ) (a : ℕ → Fin q) : ℝ :=
  ∑' i, w (i+n) * d (a i)

def shift {α : Type} (a : ℕ → α) : ℕ → α := fun i => a (i+1)

theorem series_summable (hs : ScaleSpec) (d : Fin q → ℝ) (n : ℕ) (a : ℕ → Fin q) :
    Summable (fun i => w (i+n) * d (a i)) := by
  let B := ∑ i, ‖d i‖
  refine Summable.of_norm_bounded ((hs.tail n).summable.mul_right B) ?_
  intro i
  rw [norm_mul, Real.norm_of_nonneg (hs.wpos _).le]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => ‖d j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (a i))) (hs.wpos _).le

theorem series_step (hs : ScaleSpec) (d : Fin q → ℝ) (n : ℕ) (a : ℕ → Fin q) :
    series d n a = w n * d (a 0) + series d (n+1) (shift a) := by
  unfold series
  rw [(series_summable hs d n a).tsum_eq_zero_add]
  rw [zero_add]
  congr 1
  apply tsum_congr
  intro i
  simp only [shift, show i+1+n = i+(n+1) by omega]

theorem series_continuous (hs : ScaleSpec) (d : Fin q → ℝ) (n : ℕ) :
    Continuous (series d n) := by
  let B := ∑ i, ‖d i‖
  unfold series
  have hd : Continuous d := continuous_of_discreteTopology
  refine continuous_tsum (f := fun i (a : ℕ → Fin q) => w (i+n) * d (a i))
    (fun i => continuous_const.mul (hd.comp (continuous_apply i)))
    ((hs.tail n).summable.mul_right B) ?_
  intro i a
  rw [norm_mul, Real.norm_of_nonneg (hs.wpos _).le]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => ‖d j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (a i))) (hs.wpos _).le

theorem series_bounds (hs : ScaleSpec) {d : Fin q → ℝ} {l r : ℝ}
    (hd : ∀ i, d i ∈ Icc l r) (n : ℕ) (a : ℕ → Fin q) :
    series d n a ∈ Icc (S n * l) (S n * r) := by
  have hh := (series_summable hs d n a).hasSum
  constructor
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (hd (a i)).1 (hs.wpos _).le)
      ((hs.tail n).mul_right l) hh
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (hd (a i)).2 (hs.wpos _).le)
      hh ((hs.tail n).mul_right r)

/-- A geometric remainder bound turns a one-step covering lemma into
an infinite digit expansion. The set of admissible residuals may shrink. -/
theorem realize (hs : ScaleSpec) {d : Fin q → ℝ} {N : ℕ} (T : ℕ → Set ℝ)
    (B : ℝ) (bound : ∀ n, N ≤ n → ∀ x ∈ T n, |x| ≤ S n * B)
    (step : ∀ n, N ≤ n → ∀ x ∈ T n, ∃ i, x - w n * d i ∈ T (n+1))
    {x : ℝ} (hx : x ∈ T N) : x ∈ range (series d N) := by
  classical
  let X (i : ℕ) := ↥(T (i+N))
  have pick (i : ℕ) (y : X i) : ∃ j, (y : ℝ) - w (i+N) * d j ∈ T (i+1+N) := by
    rw [show i+1+N = i+N+1 by omega]
    exact step (i+N) (by omega) y.val y.property
  let nextR (i : ℕ) (y : X i) : X (i+1) := ⟨_, (pick i y).choose_spec⟩
  let z : ∀ i, X i := Nat.rec (motive := X) ⟨x, by simpa using hx⟩ nextR
  let a (i : ℕ) := (pick i (z i)).choose
  have hz (i : ℕ) : (z (i+1)).val = (z i).val - w (i+N) * d (a i) := rfl
  have tel (m : ℕ) : (∑ i ∈ Finset.range m, w (i+N) * d (a i)) = x - (z m).val := by
    induction m with
    | zero => rw [Finset.range_zero, Finset.sum_empty, show (z 0).val = x from rfl, sub_self]
    | succ m ih => rw [Finset.sum_range_succ, ih, hz]; ring
  have ht : Tendsto (fun m => (z m).val) atTop (𝓝 0) := by
    have hu : Tendsto (fun m => S (m+N) * B) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (hs.vanishes.comp (tendsto_add_atTop_nat N)).mul_const B
    refine squeeze_zero_norm (fun m => ?_) hu
    rw [Real.norm_eq_abs]
    exact bound (m+N) (by omega) (z m).val (z m).property
  refine ⟨a, ?_⟩
  unfold series
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat (series_summable hs d N a)).2
  simp_rw [tel]
  simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub ht

/-- Cover a line segment by successive overlapping children. -/
theorem chain_cover {α : Type} {x : ℝ} {P : α → ℝ} {i j : α}
    {l r : ℝ} (hi : P i + l ≤ x) (hj : x ≤ P j + r)
    (c : List α) (hc : List.IsChain (fun a b => P b + l ≤ P a + r) (i :: c ++ [j])) :
    ∃ a, x - P a ∈ Icc l r := by
  induction c generalizing i with
  | nil =>
    have hh : P j + l ≤ P i + r := (List.isChain_cons_cons.mp hc).1
    by_cases h : x ≤ P i + r
    · exact ⟨i, by constructor <;> linarith⟩
    · exact ⟨j, by constructor <;> linarith⟩
  | cons a c ih =>
    obtain ⟨ha, hb⟩ := List.isChain_cons_cons.mp hc
    by_cases h : x ≤ P i + r
    · exact ⟨i, by constructor <;> linarith⟩
    · exact ih (i := a) (by change P a + l ≤ P i + r at ha; linarith) hb

end FractalCandidates

end

/- FractalCandidates/Spine/Digits.lean -/
noncomputable section
open Set
namespace FractalCandidates

def num (m : ℕ) (i : Fin (m+1)) : ℝ := i.val
def digits (m n : ℕ) := series (num m) n

theorem num_bounds (m : ℕ) (i : Fin (m+1)) : num m i ∈ Icc 0 (m : ℝ) :=
  ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)⟩

theorem digit_bound (hs : ScaleSpec) (m n : ℕ) (a : ℕ → Fin (m+1)) :
    digits m n a ∈ Icc 0 (S n * m) := by
  simpa only [mul_zero] using series_bounds hs (num_bounds m) n a

theorem digit_step (hs : ScaleSpec) (m n : ℕ) (a : ℕ → Fin (m+1)) :
    digits m n a = w n * num m (a 0) + digits m (n+1) (shift a) :=
  series_step hs _ _ _

theorem ordered_children (hs : ScaleSpec) {m : ℕ} (hm : m ≤ 3) (n : ℕ)
    {i j : Fin (m+1)} (hij : i < j) :
    w n * num m i + S (n+1) * m < w n * num m j := by
  have ha : num m i + 1 ≤ num m j := by
    unfold num
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hb : (m : ℝ) ≤ 3 := by exact_mod_cast hm
  nlinarith only [mul_le_mul_of_nonneg_left ha (hs.wpos n).le,
    mul_le_mul_of_nonneg_left hb (hs.pos (n+1)).le, hs.lower n]

theorem digits_inj (hs : ScaleSpec) {m : ℕ} (hm : m ≤ 3) (n : ℕ) :
    Function.Injective (digits m n) := by
  have head {j : ℕ} {a b : ℕ → Fin (m+1)} (he : digits m j a = digits m j b) :
      a 0 = b 0 ∧ digits m (j+1) (shift a) = digits m (j+1) (shift b) := by
    rw [digit_step hs m j a, digit_step hs m j b] at he
    have ha := digit_bound hs m (j+1) (shift a)
    have hb := digit_bound hs m (j+1) (shift b)
    rcases lt_trichotomy (a 0) (b 0) with h | h | h
    · linarith only [ordered_children hs hm j h, ha.2, hb.1, he]
    · rw [h] at he
      exact ⟨h, add_left_cancel he⟩
    · linarith only [ordered_children hs hm j h, hb.2, ha.1, he]
  intro a b he
  funext i
  induction i generalizing n a b with
  | zero => exact (head he).1
  | succ i ih => exact ih (n := n+1) (a := shift a) (b := shift b) (head he).2

theorem k_inj (hs : ScaleSpec) : Function.Injective k :=
  digits_inj hs (m := 1) (by decide) 0

theorem k_sum (hs : ScaleSpec) (a : Bits) : HasSum (fun n => w n * (a n : ℝ)) (k a) :=
  (series_summable hs (num 1) 0 a).hasSum

theorem sumset_succ (m : ℕ) (x : ℝ) :
    x ∈ sumset (m+1) ↔ ∃ y ∈ K, ∃ z ∈ sumset m, y+z = x := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a 0, (a 0).property, ∑ i : Fin m, (a i.succ : ℝ),
      ⟨fun i => a i.succ, rfl⟩, ?_⟩
    exact (Fin.sum_univ_succ (fun i => (a i : ℝ))).symm
  · rintro ⟨y,hy,_,⟨a,rfl⟩,rfl⟩
    refine ⟨Fin.cons (α := fun _ => ↥K) ⟨y,hy⟩ a, ?_⟩
    rw [Fin.sum_univ_succ]
    simp

def addBit {m : ℕ} (a : Bits) (b : ℕ → Fin (m+1)) (n : ℕ) : Fin (m+2) :=
  ⟨(a n).val + (b n).val, by have ha := (a n).isLt; have hb := (b n).isLt; omega⟩

theorem addBit_sum (hs : ScaleSpec) {m : ℕ} (a : Bits) (b : ℕ → Fin (m+1)) :
    k a + digits m 0 b = digits (m+1) 0 (addBit a b) := by
  have hh := (k_sum hs a).add (series_summable hs (num m) 0 b).hasSum
  symm
  unfold digits series
  convert hh.tsum_eq using 1
  apply tsum_congr
  intro i
  simp [num, addBit, mul_add]

theorem sumset_eq (hs : ScaleSpec) (m : ℕ) : sumset m = range (digits m 0) := by
  induction m with
  | zero =>
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨fun _ => 0, by simp [digits, series, num]⟩
    · rintro ⟨a,rfl⟩
      refine ⟨Fin.elim0, ?_⟩
      have ha (i : ℕ) : a i = 0 := Subsingleton.elim _ _
      simp [digits, series, num, ha]
  | succ m ih =>
    ext x
    rw [sumset_succ, ih]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
      exact ⟨addBit a b, (addBit_sum hs a b).symm⟩
    · rintro ⟨d,rfl⟩
      let a : Bits := fun i => ⟨min 1 (d i).val, by omega⟩
      let b : ℕ → Fin (m+1) := fun i => ⟨(d i).val - 1, by have := (d i).isLt; omega⟩
      have he : addBit a b = d := by
        ext i
        simp only [addBit, a, b]
        omega
      exact ⟨k a, ⟨a,rfl⟩, digits m 0 b, ⟨b,rfl⟩, (addBit_sum hs a b).trans (by rw [he])⟩

def passes (x y z : ℝ) : Prop := ∃ v ∈ K, x+y+z = S 0 + v

theorem triple_test (hs : ScaleSpec) (a b c : Bits) :
    passes (k a) (k b) (k c) ↔ ∀ n,
      (a n).val + (b n).val + (c n).val = 1 ∨
      (a n).val + (b n).val + (c n).val = 2 := by
  let d : ℕ → Fin 4 := addBit c (addBit a b)
  let e (z : Bits) (n : ℕ) : Fin 4 := ⟨1 + (z n).val, by have := (z n).isLt; omega⟩
  have ht : k a + k b + k c = digits 3 0 d := by
    rw [add_comm _ (k c)]
    change k c + (k a + digits 1 0 b) = _
    rw [addBit_sum hs, addBit_sum hs]
  have hz (z : Bits) : S 0 + k z = digits 3 0 (e z) := by
    symm
    unfold digits series
    convert (hs.total.add (k_sum hs z)).tsum_eq using 1
    apply tsum_congr
    intro i
    simp [num, e, mul_add]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,he⟩ n
    rw [ht, hz] at he
    have hn := congrArg Fin.val (congrFun (digits_inj hs (m := 3) le_rfl 0 he) n)
    simp only [d, e, addBit] at hn
    have := (z n).isLt
    omega
  · intro hn
    let z : Bits := fun n => ⟨(d n).val - 1, by
      have := hn n
      simp only [d, addBit]
      omega⟩
    have he : d = e z := by
      ext n
      have := hn n
      simp only [e, z, d, addBit]
      omega
    exact ⟨k z, ⟨z,rfl⟩, ht.trans ((congrArg (digits 3 0) he).trans (hz z).symm)⟩

/-- BX05, including all larger sumsets. -/
theorem sumset_interval (hs : ScaleSpec) (m : ℕ) (hm : 4 ≤ m) :
    sumset m = Icc 0 (S 0 * m) := by
  rw [sumset_eq hs]
  refine Set.Subset.antisymm (range_subset_iff.mpr (digit_bound hs m 0)) ?_
  intro x hx
  refine realize hs (d := num m) (N := 0) (fun n => Icc 0 (S n * m)) m ?_ ?_ hx
  · intro n _ y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2
  · intro n _ y hy
    have hc : w n ≤ S (n+1) * m := by
      have hh : (4 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [hs.upper n, mul_le_mul_of_nonneg_left hh (hs.pos (n+1)).le]
    have aux (i : ℕ) (hi : i ≤ m) (hu : y ≤ w n * i + S (n+1) * m) :
        ∃ j : Fin (m+1), y - w n * num m j ∈ Icc 0 (S (n+1) * m) := by
      induction i with
      | zero => exact ⟨0, by simpa [num, Set.mem_Icc] using And.intro hy.1 hu⟩
      | succ i ih =>
        by_cases hl : y < w n * (i+1 : ℕ)
        · apply ih (by omega)
          push_cast at hl
          linarith
        · exact ⟨⟨i+1, by omega⟩, sub_nonneg.mpr (le_of_not_gt hl),
            sub_le_iff_le_add'.mpr hu⟩
    apply aux m le_rfl
    unfold w
    linarith only [hy.2]

end FractalCandidates

end

/- FractalCandidates/Spine/Plane.lean -/
/-!
BX06. The six passing columns give exactly the sixth roots of unity.
The coding is a bijection on the actual arithmetic subset of K³.
-/

noncomputable section

open Set

namespace FractalCandidates

def root3 : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem root3_sq : root3 ^ 2 = -1 - root3 := by
  apply Complex.ext
  · simp [root3, pow_two] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [root3, pow_two] <;> ring

def dir : Fin 6 → ℂ := ![1, root3, root3^2, -1, -root3, -(root3^2)]
def plane : (ℕ → Fin 6) → ℂ := code (fun _ => dir)
def R : Set ℂ := Set.range plane

private theorem cubic_factor (z : ℂ) :
    (z-1) * (z-root3) * (z-root3^2) = z^3 - 1 := by
  rw [root3_sq]
  linear_combination (1-z) * root3_sq

private theorem cubic_iff (z : ℂ) :
    z^3 = 1 ↔ z = 1 ∨ z = root3 ∨ z = root3^2 := by
  rw [← sub_eq_zero, ← cubic_factor]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

theorem dir_iff (z : ℂ) : z ∈ Set.range dir ↔ z ^ 6 = 1 := by
  have split : z ^ 6 = 1 ↔ z ^ 3 = 1 ∨ (-z) ^ 3 = 1 := by
    rw [← sub_eq_zero, show z ^ 6 - 1 = (z^3-1)*(z^3+1) by ring, mul_eq_zero,
      sub_eq_zero]
    have hn : z ^ 3 + 1 = 0 ↔ (-z) ^ 3 = 1 := by
      rw [show (-z)^3 = -(z^3) by ring, neg_eq_iff_eq_neg, ← eq_neg_iff_add_eq_zero]
    rw [hn]
  simp only [split, cubic_iff, neg_eq_iff_eq_neg]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [dir]
  · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩

theorem dir_pow (i : Fin 6) : dir i ^ 6 = 1 := (dir_iff _).mp ⟨i,rfl⟩

theorem dir_norm (i : Fin 6) : ‖dir i‖ = 1 := by
  have hn : ‖root3‖ = 1 := by
    rw [Complex.norm_def, show Complex.normSq root3 = 1 by
      rw [Complex.normSq_apply]
      dsimp [root3]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)], Real.sqrt_one]
  fin_cases i <;> simp [dir, norm_pow, hn]

set_option maxHeartbeats 1500000 in
theorem dir_dist (i j : Fin 6) (h : i ≠ j) : 1 ≤ dist (dir i) (dir j) := by
  rw [dist_eq_norm, Complex.norm_def, Real.one_le_sqrt, Complex.normSq_apply]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | simp [dir, root3_sq] <;> norm_num [root3] <;> nlinarith only [hs]

theorem dirAlphabet : Alphabet (fun _ => dir) 1 2 1 where
  card := by norm_num
  pos := by norm_num
  nonneg := by norm_num
  gap := by norm_num
  bounded _ i := (dir_norm i).le
  separated _ i j := dir_dist i j
  diam _ i j := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [dir_norm, dir_norm]; norm_num)

def passing : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧ passes p.1 p.2.1 p.2.2}

def tripleMap (p : ℝ × ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + root3 * (p.2.1 : ℂ) + root3 ^ 2 * (p.2.2 : ℂ)

def column : Fin 6 → Fin 2 × Fin 2 × Fin 2 :=
  ![(1,0,0), (0,1,0), (0,0,1), (0,1,1), (1,0,1), (1,1,0)]

theorem column_iff (a b c : Fin 2) :
    (∃ i : Fin 6, column i = (a,b,c)) ↔
      a.val + b.val + c.val = 1 ∨ a.val + b.val + c.val = 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem column_dir (i : Fin 6) :
    dir i = (((column i).1.val : ℝ) : ℂ) +
      root3 * (((column i).2.1.val : ℝ) : ℂ) +
      root3 ^ 2 * (((column i).2.2.val : ℝ) : ℂ) := by
  fin_cases i <;> norm_num [dir, column, root3_sq] <;> ring

def readTriple (x : ℕ → Fin 6) : ℝ × ℝ × ℝ :=
  (k (fun n => (column (x n)).1), k (fun n => (column (x n)).2.1),
    k (fun n => (column (x n)).2.2))

theorem passing_range (hs : ScaleSpec) : passing = Set.range readTriple := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨x,y,z⟩ hp
    change x ∈ K ∧ y ∈ K ∧ z ∈ K ∧ passes x y z at hp
    rcases hp with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,hp⟩
    have hc (n : ℕ) : ∃ i : Fin 6, column i = (a n, b n, c n) :=
      (column_iff _ _ _).mpr ((triple_test hs a b c).mp hp n)
    choose d hd using hc
    exact ⟨d, by simp only [readTriple, hd]⟩
  · rintro _ ⟨d,rfl⟩
    refine ⟨⟨_,rfl⟩, ⟨_,rfl⟩, ⟨_,rfl⟩, (triple_test hs _ _ _).mpr ?_⟩
    intro n
    exact (column_iff _ _ _).mp ⟨d n, rfl⟩

theorem map_readTriple (hs : ScaleSpec) (x : ℕ → Fin 6) :
    tripleMap (readTriple x) = plane x := by
  let a : Bits := fun n => (column (x n)).1
  let b : Bits := fun n => (column (x n)).2.1
  let c : Bits := fun n => (column (x n)).2.2
  have hm (r : Bits) : HasSum
      (fun n => ((w n * ((r n).val : ℝ) : ℝ) : ℂ)) (k r : ℂ) :=
    Complex.hasSum_ofReal.mpr (k_sum hs r)
  have ht := ((hm a).add ((hm b).mul_left root3)).add ((hm c).mul_left (root3^2))
  change (k a : ℂ) + root3 * (k b : ℂ) + root3^2 * (k c : ℂ) =
    ∑' n, w n • dir (x n)
  rw [← ht.tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp only [a,b,c]
  rw [Complex.real_smul, column_dir]
  simp only [Complex.ofReal_mul]
  ring

theorem plane_bij (hs : ScaleSpec) : Set.BijOn tripleMap passing R := by
  rw [passing_range hs]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x, (map_readTriple hs x).symm⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    rw [map_readTriple hs, map_readTriple hs] at he
    exact congrArg readTriple (code_injective hs dirAlphabet he)
  · rintro _ ⟨x,rfl⟩
    exact ⟨readTriple x, ⟨x,rfl⟩, map_readTriple hs x⟩

theorem mem_plane (z : ℂ) : z ∈ R ↔
    ∃ d : ℕ → ℂ, (∀ n, d n ^ 6 = 1) ∧ (∑' n, w n • d n) = z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun n => dir (x n), fun n => dir_pow _, rfl⟩
  · rintro ⟨d,hd,rfl⟩
    have hc (n : ℕ) : ∃ i, dir i = d n := (dir_iff _).mpr (hd n)
    choose x hx using hc
    refine ⟨x, ?_⟩
    simp only [plane, code, hx]

private theorem rotate_into (hs : ScaleSpec) {u : ℂ} (hu : u^6 = 1) :
    ∀ z ∈ R, u*z ∈ R := by
  rintro _ ⟨x,rfl⟩
  refine (mem_plane _).mpr ⟨fun n => u * dir (x n), ?_, ?_⟩
  · intro n
    rw [mul_pow, hu, dir_pow, one_mul]
  · have hh := ((summable_code hs dirAlphabet x).hasSum.mul_left u).tsum_eq
    refine Eq.trans ?_ hh
    refine tsum_congr fun n => ?_
    simp only [Complex.real_smul]
    ring

theorem rotation (hs : ScaleSpec) {u : ℂ} (hu : u^6 = 1) :
    (fun z => u*z) '' R = R := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact rotate_into hs hu z hz
  · intro z hz
    have hinv : (u⁻¹)^6 = 1 := by rw [inv_pow, hu, inv_one]
    have hne : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
    exact ⟨u⁻¹*z, rotate_into hs hinv z hz, mul_inv_cancel_left₀ hne z⟩

private theorem reflect_into (hs : ScaleSpec) : ∀ z ∈ R, star z ∈ R := by
  rintro _ ⟨x,rfl⟩
  refine (mem_plane _).mpr ⟨fun n => star (dir (x n)), ?_, ?_⟩
  · intro n
    rw [← star_pow, dir_pow, star_one]
  · have hh := (Complex.hasSum_conj'.mpr (summable_code hs dirAlphabet x).hasSum).tsum_eq
    refine Eq.trans ?_ hh
    refine tsum_congr fun n => ?_
    simp [Complex.real_smul, Complex.star_def]

theorem reflection (hs : ScaleSpec) : (fun z => star z) '' R = R := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact reflect_into hs z hz
  · intro z hz
    exact ⟨star z, reflect_into hs z hz, star_star z⟩

end FractalCandidates

end

/- FractalCandidates/Spine/Fibers.lean -/
/-!
BX08. Orthogonal projection at π/6 and all its nonempty fibers.
The alphabet at a fixed projected digit consists of exactly two of
the original six vertices. Which two occur can change at every level.
-/

noncomputable section

open Set
namespace FractalCandidates

def proj (θ : ℝ) (z : ℂ) : ℝ :=
  Real.cos θ * z.re + Real.sin θ * z.im

/-- Orthogonal projection commutes with the expansion. -/
theorem proj_code (hs : ScaleSpec) (θ : ℝ) (a : ℕ → Fin 6) :
    proj θ (plane a) = ∑' i, w i * proj θ (dir (a i)) := by
  let F : ℂ →L[ℝ] ℝ := Real.cos θ • Complex.reCLM + Real.sin θ • Complex.imCLM
  change F (∑' i, w i • dir (a i)) = ∑' i, w i * F (dir (a i))
  rw [F.map_tsum (summable_code hs dirAlphabet a)]
  exact tsum_congr fun i => by rw [map_smul, smul_eq_mul]

def shadow : Set ℝ := proj (Real.pi / 6) '' R

def fiber (y : ℝ) : Set ℂ := {z ∈ R | proj (Real.pi / 6) z = y}

def shadowDigit (i : Fin 3) : ℝ := Real.sqrt 3 / 2 * ((i.val : ℝ) - 1)

/-- The three projected digits, in ascending order, are -√3/2, 0, √3/2. -/
def shadowIndex : Fin 6 → Fin 3 := ![2, 1, 0, 0, 1, 2]

/-- Each row lists exactly the two vertices above a projected digit. -/
def vertexAt : Fin 3 → Fin 2 → Fin 6 := ![![2,3], ![1,4], ![0,5]]

private theorem shadowIndex_vertexAt (i : Fin 3) (b : Fin 2) :
    shadowIndex (vertexAt i b) = i := by
  fin_cases i <;> fin_cases b <;> rfl

private theorem vertexAt_inj (i : Fin 3) : Function.Injective (vertexAt i) := by
  intro b c h
  have h' : ∀ i : Fin 3, ∀ b c : Fin 2, vertexAt i b = vertexAt i c → b = c := by decide
  exact h' i b c h

private theorem vertexAt_exists (j : Fin 6) :
    ∃ b, vertexAt (shadowIndex j) b = j := by
  fin_cases j <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

theorem proj_vertex (j : Fin 6) :
    proj (Real.pi / 6) (dir j) = shadowDigit (shadowIndex j) := by
  fin_cases j <;>
    norm_num [proj, Real.cos_pi_div_six, Real.sin_pi_div_six, dir, shadowDigit,
      shadowIndex, root3_sq] <;> norm_num [root3] <;> ring

theorem shadowAlphabet :
    Alphabet (fun _ => shadowDigit) (Real.sqrt 3 / 2) (2 * (Real.sqrt 3 / 2))
      (Real.sqrt 3 / 2) := by
  have hp : 0 < Real.sqrt 3 / 2 := by positivity
  refine ⟨by decide, hp, by positivity, by linarith, ?_, ?_, ?_⟩
  · intro _ i
    rw [shadowDigit, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (by fin_cases i <;> norm_num)
  · intro _ i j h
    rw [Real.dist_eq, shadowDigit, shadowDigit, ← mul_sub, abs_mul, abs_of_pos hp]
    apply le_mul_of_one_le_right hp.le
    fin_cases i <;> fin_cases j <;> norm_num at h ⊢
  · intro _ i j
    rw [Real.dist_eq, shadowDigit, shadowDigit, ← mul_sub, abs_mul, abs_of_pos hp,
      mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by fin_cases i <;> fin_cases j <;> norm_num) hp.le

theorem shadow_code (hs : ScaleSpec) (a : ℕ → Fin 6) :
    proj (Real.pi / 6) (plane a) =
      code (fun _ => shadowDigit) (fun n => shadowIndex (a n)) := by
  rw [proj_code hs]
  unfold code
  exact tsum_congr fun i => by rw [proj_vertex, smul_eq_mul]

theorem shadow_image (hs : ScaleSpec) :
    shadow = range (code (fun _ => shadowDigit)) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (shadow_code hs a).symm⟩
  · rintro ⟨a,rfl⟩
    let x := fun n => vertexAt (a n) 0
    refine ⟨plane x, ⟨x,rfl⟩, ?_⟩
    rw [shadow_code hs]
    simp only [x, shadowIndex_vertexAt]

theorem shadow_code_eq_digits (hs : ScaleSpec) (a : ℕ → Fin 3) :
    code (fun _ => shadowDigit) a = Real.sqrt 3 / 2 * (digits 2 0 a - S 0) := by
  have h : HasSum (fun i => w i * ((a i).val : ℝ)) (digits 2 0 a) :=
    (series_summable hs (num 2) 0 a).hasSum
  have h' := (h.sub hs.total).mul_left (Real.sqrt 3 / 2)
  rw [← h'.tsum_eq]
  unfold code
  refine tsum_congr fun i => ?_
  rw [shadowDigit, smul_eq_mul]
  ring

theorem shadow_translation (hs : ScaleSpec) :
    shadow = {y | ∃ t ∈ sumset 2, y = Real.sqrt 3 / 2 * (t - S 0)} := by
  rw [shadow_image hs, sumset_eq hs 2]
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨digits 2 0 a, ⟨a,rfl⟩, shadow_code_eq_digits hs a⟩
  · rintro ⟨_, ⟨a,rfl⟩, rfl⟩
    exact ⟨a, shadow_code_eq_digits hs a⟩

def fiberDigit (a : ℕ → Fin 3) (n : ℕ) (b : Fin 2) : ℂ := dir (vertexAt (a n) b)

theorem fiberAlphabet (a : ℕ → Fin 3) : Alphabet (fiberDigit a) 1 2 1 := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact fun n b => dirAlphabet.bounded n (vertexAt (a n) b)
  · intro n b c h
    exact dirAlphabet.separated n _ _ ((vertexAt_inj (a n)).ne h)
  · exact fun n b c => dirAlphabet.diam n (vertexAt (a n) b) (vertexAt (a n) c)

/-- A fiber is the full image of a sequence of two-symbol alphabets. -/
theorem fiber_image (hs : ScaleSpec) (a : ℕ → Fin 3) :
    fiber (code (fun _ => shadowDigit) a) = range (code (fiberDigit a)) := by
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩, he⟩
    rw [shadow_code hs] at he
    have hx := code_injective hs shadowAlphabet he
    have hp (n : ℕ) : ∃ b, vertexAt (a n) b = x n := by
      rw [← hx]
      exact vertexAt_exists _
    choose b hb using hp
    refine ⟨b, ?_⟩
    unfold plane code fiberDigit
    exact tsum_congr fun n => by rw [hb]
  · rintro ⟨b,rfl⟩
    let x := fun n => vertexAt (a n) (b n)
    change plane x ∈ R ∧ proj (Real.pi / 6) (plane x) = _
    refine ⟨⟨x,rfl⟩, ?_⟩
    rw [shadow_code hs]
    simp only [x, shadowIndex_vertexAt]

theorem binary_log_ratio : Real.log 2 / Real.log 4 = 1 / 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    have h' := Real.log_pow 2 2
    norm_num at h'
    exact h'
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [h, div_eq_iff (by positivity : 2 * Real.log 2 ≠ 0)]
  ring

theorem fiber_dimension (hs : ScaleSpec) (y : ℝ) (hy : y ∈ shadow) :
    dimH (fiber y) = ENNReal.ofReal (1 / 2) := by
  rw [shadow_image hs] at hy
  obtain ⟨a,rfl⟩ := hy
  rw [fiber_image hs]
  simpa only [Nat.cast_ofNat, binary_log_ratio] using (bx02_of_scale hs (fiberAlphabet a)).dimension

structure FiberSpec : Prop where
  translation : shadow = {y | ∃ t ∈ sumset 2, y = Real.sqrt 3 / 2 * (t - S 0)}
  coding : CodeSpec (fun _ => shadowDigit)
  image : shadow = range (code (fun _ => shadowDigit))
  dimension : dimH shadow = ENNReal.ofReal (Real.log 3 / Real.log 4)
  fibers : ∀ y ∈ shadow, dimH (fiber y) = ENNReal.ofReal (1 / 2)

theorem bx08_fibers (hs : ScaleSpec) : FiberSpec := by
  refine ⟨shadow_translation hs, bx02_of_scale hs shadowAlphabet,
    shadow_image hs, ?_, fiber_dimension hs⟩
  rw [shadow_image hs]
  simpa only [Nat.cast_ofNat] using (bx02_of_scale hs shadowAlphabet).dimension

end FractalCandidates

end

/- FractalCandidates/Spine/Projection.lean -/
/-! BX07 and BX08. Exact interval shadows and eventual overlap. -/
noncomputable section
open Filter Set Topology
namespace FractalCandidates

def pd (u : ℝ) : Fin 6 → ℝ :=
  ![1, (u-1)/2, -(1+u)/2, -1, (1-u)/2, (1+u)/2]

def normalized (u : ℝ) (n : ℕ) := Set.range (series (pd u) n)
def threshold (n : ℕ) := 2 * S (n+1) / w n
def slope (θ : ℝ) := Real.sqrt 3 * Real.tan θ

theorem normalized_step (hs : ScaleSpec) (u : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ normalized u n ↔ ∃ i, x - w n * pd u i ∈ normalized u (n+1) := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a 0, shift a, ?_⟩
    rw [series_step hs (pd u) n a]
    ring
  · rintro ⟨i,a,ha⟩
    let b : ℕ → Fin 6 := fun j => Nat.casesOn (motive := fun _ => Fin 6) j i a
    refine ⟨b, ?_⟩
    rw [series_step hs]
    change w n * pd u i + series (pd u) (n+1) a = x
    linarith

theorem threshold_mono (hs : ScaleSpec) : Monotone threshold := by
  intro i j hij
  have hh : w j / S (j+1) ≤ w i / S (i+1) := hs.decreasing.antitone hij
  rw [div_le_div_iff₀ (hs.pos _) (hs.pos _)] at hh
  unfold threshold
  rw [div_le_div_iff₀ (hs.wpos _) (hs.wpos _)]
  linarith

theorem threshold_limit (hs : ScaleSpec) :
    Tendsto threshold atTop (𝓝 (2/3 : ℝ)) := by
  have he (n : ℕ) : threshold n = 2 / (w n / S (n+1)) := by
    unfold threshold
    rw [div_div_eq_mul_div]
  rw [funext he]
  exact (tendsto_const_nhds (x := (2 : ℝ))).div hs.ratio_limit (by norm_num)

theorem normalized_bound (hs : ScaleSpec) {u : ℝ} (hu : u ∈ Icc 0 1) (n : ℕ) :
    normalized u n ⊆ Icc (-S n) (S n) := by
  have hd (i : Fin 6) : pd u i ∈ Icc (-1) 1 := by
    fin_cases i <;> norm_num [pd, mem_Icc] <;> constructor <;> linarith [hu.1, hu.2]
  rintro _ ⟨a,rfl⟩
  simpa only [mul_neg, mul_one] using series_bounds hs hd n a

theorem filled (hs : ScaleSpec) {u : ℝ} (hu : u ∈ Icc 0 1) (n : ℕ)
    (hg : max u (1-u) ≤ threshold n) : normalized u n = Icc (-S n) (S n) := by
  apply Set.Subset.antisymm (normalized_bound hs hu n)
  intro x hx
  refine realize hs (d := pd u) (N := n) (fun j => Icc (-S j) (S j)) 1
    (fun j _ y hy => by rw [mul_one]; exact abs_le.mpr hy) ?_ hx
  intro j hj y hy
  have hb := hg.trans (threshold_mono hs hj)
  have h1 := (le_div_iff₀ (hs.wpos j)).mp ((le_max_left u (1-u)).trans hb)
  have h2 := (le_div_iff₀ (hs.wpos j)).mp ((le_max_right u (1-u)).trans hb)
  have h3 := hs.pos (j+1)
  have hw : w j = S j - S (j+1) := rfl
  refine chain_cover (P := fun i => w j * pd u i) (i := 3) (j := 0)
    (l := -S (j+1)) (r := S (j+1)) ?_ ?_ [2,1,4,5] ?_
  · norm_num [pd]; linarith [hy.1]
  · norm_num [pd]; linarith [hy.2]
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.IsChain.singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [pd] <;> linarith only [h1,h2,h3]

/-- The gap about zero and the gap about w₀/2 detect the two spacings. -/
theorem fill_iff (hs : ScaleSpec) {u : ℝ} (hu : u ∈ Icc 0 1) :
    normalized u 0 = Icc (-S 0) (S 0) ↔ 1 - threshold 0 ≤ u ∧ u ≤ threshold 0 := by
  constructor
  · intro he
    have hp := hs.pos 0
    have hw := hs.wpos 0
    have hw' : w 0 = S 0 - S 1 := rfl
    have hu0 := mul_nonneg hu.1 hw.le
    have hu1 := mul_le_mul_of_nonneg_right hu.2 hw.le
    have inside (x : ℝ) (hx : x ∈ Icc (-S 0) (S 0)) :
        ∃ i, x - w 0 * pd u i ∈ Icc (-S 1) (S 1) := by
      rw [← he, normalized_step hs] at hx
      obtain ⟨i,hi⟩ := hx
      exact ⟨i, normalized_bound hs hu 1 hi⟩
    constructor
    · have h : 1 - u ≤ threshold 0 := by
        apply (le_div_iff₀ hw).mpr
        obtain ⟨i,hi⟩ := inside 0 (by constructor <;> linarith)
        rw [mem_Icc] at hi
        fin_cases i <;> norm_num [pd] at hi <;> linarith [hi.1,hi.2]
      linarith
    · apply (le_div_iff₀ hw).mpr
      obtain ⟨i,hi⟩ := inside (w 0 / 2) (by constructor <;> linarith [hs.pos 1])
      rw [mem_Icc] at hi
      fin_cases i <;> norm_num [pd] at hi <;> linarith [hi.1,hi.2]
  · rintro ⟨hl,hr⟩
    exact filled hs hu 0 (max_le hr (by linarith))

theorem sector {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) :
    0 < Real.cos θ ∧ slope θ ∈ Icc 0 1 := by
  have hp := Real.pi_pos
  have hθ' : θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨Real.cos_pos_of_mem_Ioo hθ', ?_, ?_⟩
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.tan_nonneg_of_nonneg_of_le_pi_div_two
      hθ.1 hθ'.2.le)
  · have hh := Real.strictMonoOn_tan.monotoneOn hθ'
      (show Real.pi/6 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith, by linarith⟩) hθ.2
    rw [Real.tan_pi_div_six] at hh
    unfold slope
    exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq (by field_simp)

theorem projection_scale (hs : ScaleSpec) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) :
    proj θ '' R = (fun x => Real.cos θ * x) '' normalized (slope θ) 0 := by
  have hc := (sector hθ).1
  have hv (i : Fin 6) : proj θ (dir i) = Real.cos θ * pd (slope θ) i := by
    fin_cases i <;> norm_num [dir, proj, pd, root3_sq, slope, Real.tan_eq_sin_div_cos] <;>
      norm_num [root3] <;> field_simp <;> ring
  have he (a : ℕ → Fin 6) : proj θ (plane a) =
      Real.cos θ * series (pd (slope θ)) 0 a := by
    rw [proj_code hs, series, ← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [hv, Nat.add_zero]
    ring
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨_,⟨a,rfl⟩,(he a).symm⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨_,⟨a,rfl⟩,he a⟩

theorem scale_interval {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (fun x => c * x) '' Icc a b = Icc (a*c) (b*c) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mul_comm c]
    exact ⟨mul_le_mul_of_nonneg_right hy.1 hc.le, mul_le_mul_of_nonneg_right hy.2 hc.le⟩
  · intro hx
    exact ⟨x / c, ⟨(le_div_iff₀ hc).mpr hx.1, (div_le_iff₀ hc).mpr hx.2⟩,
      by field_simp⟩

theorem full_shadow (hs : ScaleSpec) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) :
    proj θ '' R = Icc (-S 0 * Real.cos θ) (S 0 * Real.cos θ) ↔
      1 - threshold 0 ≤ slope θ ∧ slope θ ≤ threshold 0 := by
  obtain ⟨hc,hu⟩ := sector hθ
  rw [projection_scale hs hθ, ← scale_interval hc, ← fill_iff hs hu]
  constructor
  · intro he
    apply Set.Subset.antisymm (normalized_bound hs hu 0)
    intro x hx
    have hh := Set.mem_image_of_mem (fun y => Real.cos θ * y) hx
    rw [← he] at hh
    obtain ⟨y,hy,hyx⟩ := hh
    exact (mul_left_cancel₀ hc.ne' hyx : y = x) ▸ hy
  · intro h
    rw [h]

def angle (u : ℝ) : ℝ := Real.arctan (u / Real.sqrt 3)

theorem angle_le {a b : ℝ} : angle a ≤ angle b ↔ a ≤ b := by
  unfold angle
  rw [Real.arctan_le_arctan_iff, div_le_div_iff_of_pos_right (by positivity)]

theorem angle_slope {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) : angle (slope θ) = θ := by
  have hp := Real.pi_pos
  have he : Real.sqrt 3 * Real.tan θ / Real.sqrt 3 = Real.tan θ := by field_simp
  rw [angle, slope, he]
  exact Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])

theorem angle_criterion (hs : ScaleSpec) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) :
    proj θ '' R = Icc (-S 0 * Real.cos θ) (S 0 * Real.cos θ) ↔
      θ ∈ Icc (angle (1 - threshold 0)) (angle (threshold 0)) := by
  rw [full_shadow hs hθ, mem_Icc, ← angle_le (a := 1 - threshold 0) (b := slope θ),
    ← angle_le (a := slope θ) (b := threshold 0), angle_slope hθ]

/-- At most 6^N closed intervals, one per length-N prefix. -/
def PrefixCover (T : Set ℝ) (N : ℕ) : Prop :=
  ∃ a b : (Fin N → Fin 6) → ℝ, ∀ x, x ∈ T ↔ ∃ p, x ∈ Icc (a p) (b p)

theorem normalized_cover (hs : ScaleSpec) {u : ℝ} (hu : u ∈ Icc 0 1)
    (N n : ℕ) (hg : max u (1-u) ≤ threshold (n+N)) :
    PrefixCover (normalized u n) N := by
  induction N generalizing n with
  | zero =>
    rw [filled hs hu n hg]
    exact ⟨fun _ => -S n, fun _ => S n, fun x =>
      ⟨fun hx => ⟨Fin.elim0, hx⟩, fun ⟨_,hx⟩ => hx⟩⟩
  | succ N ih =>
    obtain ⟨a,b,he⟩ := ih (n+1) (by rwa [show n+1+N = n+(N+1) by omega])
    let tail (p : Fin (N+1) → Fin 6) : Fin N → Fin 6 := fun i => p i.succ
    refine ⟨fun p => a (tail p) + w n * pd u (p 0),
      fun p => b (tail p) + w n * pd u (p 0), ?_⟩
    intro x
    rw [normalized_step hs]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨p,hp⟩ := (he _).mp hi
      let z : Fin (N+1) → Fin 6 := Fin.cons i p
      have htail : tail z = p := by funext j; simp [tail,z]
      refine ⟨z, ?_⟩
      rw [htail, show z 0 = i by simp [z]]
      exact ⟨le_sub_iff_add_le.mp hp.1, sub_le_iff_le_add.mp hp.2⟩
    · rintro ⟨p,hp⟩
      exact ⟨p 0, (he _).mpr ⟨tail p, le_sub_iff_add_le.mpr hp.1,
        sub_le_iff_le_add.mpr hp.2⟩⟩

theorem finite_shadows (hs : ScaleSpec) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6))
    (hu : slope θ ∈ Ioo (1/3) (2/3)) : ∃ N, PrefixCover (proj θ '' R) N := by
  have hl : max (slope θ) (1-slope θ) < 2/3 := max_lt hu.2 (by linarith [hu.1])
  obtain ⟨N,hN⟩ := ((threshold_limit hs).eventually (lt_mem_nhds hl)).exists
  obtain ⟨hc,hslope⟩ := sector hθ
  obtain ⟨a,b,he⟩ := normalized_cover hs hslope N 0 (by rw [zero_add]; exact hN.le)
  rw [projection_scale hs hθ]
  refine ⟨N, fun p => a p * Real.cos θ, fun p => b p * Real.cos θ, ?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp⟩ := (he y).mp hy
    refine ⟨p, ?_⟩
    rw [← scale_interval hc]
    exact ⟨y,hp,rfl⟩
  · rintro ⟨p,hp⟩
    rw [← scale_interval hc] at hp
    obtain ⟨y,hy,hyx⟩ := hp
    exact ⟨y,(he y).mpr ⟨p,hy⟩,hyx⟩

end FractalCandidates

end

/- FractalCandidates/Spine/Scale.lean -/
/-!
BX01.  The zero-based scale is the real Dirichlet series beginning at 2.
A weighted square proves strict log convexity. A telescoping estimate at
exponent 5 then suffices for the uniform upper bound.
-/

noncomputable section

open Filter Topology Set

namespace FractalCandidates
namespace ZetaScale

/-- The term with denominator k + 2 in S n. -/
def term (n k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹ ^ (2*n+5)

def ratio (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹ ^ 2

lemma term_pos (n k : ℕ) : 0 < term n k := by
  unfold term
  positivity

lemma summable_term (n : ℕ) : Summable (term n) := by
  have h : Summable (fun k : ℕ => ((k : ℝ) ^ (2*n+5))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  change Summable (fun k : ℕ => ((k : ℝ) + 2)⁻¹ ^ (2*n+5))
  simpa only [Nat.cast_add, Nat.cast_ofNat, inv_pow] using
    (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ (2*n+5))⁻¹) 2).2 h

lemma sum_term (n : ℕ) : HasSum (term n) (S n) :=
  (summable_term n).hasSum

/-- The scale agrees with Mathlib's zeta function on the stated odd integers. -/
lemma S_zeta (n : ℕ) :
    (S n : ℂ) = riemannZeta ((2*n+5 : ℕ) : ℂ) - 1 := by
  let f : ℕ → ℂ := fun k => 1 / (k : ℂ) ^ (2*n+5)
  have h : HasSum (fun k : ℕ => f (k+2)) (S n : ℂ) := by
    simpa only [term, f, one_div, inv_pow, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Nat.cast_add,
      Nat.cast_ofNat] using Complex.hasSum_ofReal.mpr (sum_term n)
  have hf : Summable f := (summable_nat_add_iff (f := f) 2).mp h.summable
  have init : (∑ i ∈ Finset.range 2, f i) = 1 := by
    have hn : 2*n+5 ≠ 0 := by omega
    simp [Finset.sum_range_succ, f, zero_pow hn]
  rw [zeta_nat_eq_tsum_of_gt_one (k := 2*n+5) (by omega)]
  change (S n : ℂ) = (∑' k, f k) - 1
  rw [← hf.sum_add_tsum_nat_add 2, init, h.tsum_eq]
  ring

lemma w_zeta (n : ℕ) :
    (w n : ℂ) = riemannZeta ((2*n+5 : ℕ) : ℂ) - riemannZeta ((2*n+7 : ℕ) : ℂ) := by
  rw [w, Complex.ofReal_sub, S_zeta, S_zeta, show 2*(n+1)+5 = 2*n+7 by omega]
  ring

lemma S_pos (n : ℕ) : 0 < S n :=
  (term_pos n 0).trans_le (le_hasSum (sum_term n) 0 (fun k _ => (term_pos n k).le))

lemma term_step (n k : ℕ) : term (n+1) k = ratio k * term n k := by
  unfold term ratio
  rw [← pow_add, show 2*(n+1)+5 = 2+(2*n+5) by omega]

lemma ratio_bound (k : ℕ) : 4 * ratio k ≤ 1 := by
  unfold ratio
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma ratio_strict {k : ℕ} (hk : k ≠ 0) : 4 * ratio k < 1 := by
  have hp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  unfold ratio
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  nlinarith

lemma lower_raw (n : ℕ) : 4 * S (n+1) < S n := by
  refine hasSum_lt (i := 1) ?_ ?_ ((sum_term (n+1)).mul_left 4) (sum_term n)
  · intro k
    change 4 * term (n+1) k ≤ term n k
    rw [term_step, ← mul_assoc]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (ratio_bound k) (term_pos n k).le
  · change 4 * term (n+1) 1 < term n 1
    rw [term_step, ← mul_assoc]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (ratio_strict (k := 1) (by decide)) (term_pos n 1)

/-- The weighted variance is positive already at the first term. -/
lemma log_convex (n : ℕ) : S (n+1) ^ 2 < S n * S (n+2) := by
  have hp := S_pos n
  let f : ℕ → ℝ := fun k =>
    S n ^ 2 * term (n+2) k + S (n+1) ^ 2 * term n k -
      (2 * S n * S (n+1)) * term (n+1) k
  have hf : HasSum f
      (S n ^ 2 * S (n+2) + S (n+1) ^ 2 * S n -
        (2 * S n * S (n+1)) * S (n+1)) :=
    (((sum_term (n+2)).mul_left (S n ^ 2)).add
      ((sum_term n).mul_left (S (n+1) ^ 2))).sub
        ((sum_term (n+1)).mul_left (2 * S n * S (n+1)))
  have factor (k : ℕ) : f k = (S n * ratio k - S (n+1)) ^ 2 * term n k := by
    dsimp only [f]
    rw [show term (n+2) k = ratio k * term (n+1) k from term_step (n+1) k,
      term_step n]
    ring
  have hp0 : 0 < f 0 := by
    rw [factor]
    have h : 0 < S n * ratio 0 - S (n+1) := by
      norm_num [ratio]
      linarith only [lower_raw n]
    exact mul_pos (pow_pos h 2) (term_pos n 0)
  have hl := le_hasSum hf 0 (fun k _ => by
    rw [factor]
    exact mul_nonneg (sq_nonneg _) (term_pos n k).le)
  apply (mul_lt_mul_iff_right₀ hp).mp
  linear_combination hp0.trans_le hl

lemma decreasing : StrictAnti (fun n => w n / S (n+1)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  change w (n+1) / S (n+2) < w n / S (n+1)
  rw [div_lt_div_iff₀ (S_pos (n+2)) (S_pos (n+1))]
  change (S (n+1) - S (n+2)) * S (n+1) < (S n - S (n+1)) * S (n+2)
  linear_combination log_convex n

private def major (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ)+3)^4)

private lemma fifth_bound (k : ℕ) : term 0 (k+2) ≤ major k - major (k+1) := by
  have aux (x : ℝ) (hx : 0 < x) :
      (x+1)⁻¹ ^ 5 ≤ 1 / (4*x^4) - 1 / (4*(x+1)^4) := by
    rw [inv_pow]
    field_simp
    linarith only [show 0 ≤ 10*x^3 + 10*x^2 + 5*x + 1 by positivity]
  have h := aux ((k : ℝ)+3) (by positivity)
  unfold term major
  push_cast
  convert h using 1 <;> ring_nf

private lemma fifth_tail : (∑' k : ℕ, term 0 (k+2)) ≤ 1/324 := by
  apply Real.tsum_le_of_sum_range_le (fun k => (term_pos 0 (k+2)).le)
  intro N
  calc
    _ ≤ ∑ k ∈ Finset.range N, (major k - major (k+1)) :=
      Finset.sum_le_sum (fun k _ => fifth_bound k)
    _ = major 0 - major N := Finset.sum_range_sub' major N
    _ ≤ major 0 := sub_le_self _ (by unfold major; positivity)
    _ = 1/324 := by norm_num [major]

lemma upper_initial : S 0 < 5 * S 1 := by
  have split : (∑ k ∈ Finset.range 2, term 0 k) +
      (∑' k : ℕ, term 0 (k+2)) = S 0 :=
    (summable_term 0).sum_add_tsum_nat_add 2
  have base : term 1 0 ≤ S 1 :=
    le_hasSum (sum_term 1) 0 (fun k _ => (term_pos 1 k).le)
  have init : (∑ k ∈ Finset.range 2, term 0 k) = 1/32 + 1/243 := by
    norm_num [Finset.sum_range_succ, term]
  rw [init] at split
  norm_num [term] at base
  linarith only [base, split, fifth_tail]

lemma upper (n : ℕ) : w n < 4 * S (n+1) := by
  have h0 : w 0 / S (0+1) < 4 := by
    rw [div_lt_iff₀ (S_pos (0+1))]
    unfold w
    linarith only [upper_initial]
  exact (div_lt_iff₀ (S_pos (n+1))).mp
    (lt_of_le_of_lt (decreasing.antitone (Nat.zero_le n)) h0)

lemma normal_term (n k : ℕ) : (4 : ℝ)^n * term n k =
    (4 * ratio k)^n * term 0 k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, term_step, pow_succ (4 * ratio k)]
    calc
      _ = (4 * ratio k) * (4^n * term n k) := by ring
      _ = _ := by rw [ih]; ring

/-- Tannery's theorem with the exponent-5 series as summable majorant. -/
lemma asymp : Tendsto (fun n : ℕ => (4 : ℝ)^n * S n) atTop (𝓝 (1/32 : ℝ)) := by
  let f (n k : ℕ) : ℝ := 4^n * term n k
  let g (k : ℕ) : ℝ := if k = 0 then 1/32 else 0
  have point (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (g k)) := by
    by_cases hk : k = 0
    · subst k
      have h : ∀ n : ℕ, f n 0 = 1/32 := by
        intro n
        dsimp only [f]
        rw [normal_term, show 4 * ratio 0 = 1 by norm_num [ratio], one_pow, one_mul]
        norm_num [term]
      simp only [h, g, if_pos rfl]
      exact tendsto_const_nhds
    · have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ 4 * ratio k by unfold ratio; positivity) (ratio_strict hk)
      simpa only [f, normal_term, g, if_neg hk, zero_mul] using
        hlim.mul_const (term 0 k)
  have bound : ∀ᶠ n in (atTop : Filter ℕ), ∀ k, ‖f n k‖ ≤ term 0 k := by
    refine Eventually.of_forall fun n k => ?_
    have hp : 0 ≤ 4 * ratio k := by unfold ratio; positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, normal_term, abs_of_nonneg
      (mul_nonneg (pow_nonneg hp _) (term_pos 0 k).le)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hp (ratio_bound k)) (term_pos 0 k).le
  have h : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (∑' k, g k)) :=
    tendsto_tsum_of_dominated_convergence (f := f) (g := g)
      (summable_term 0) point bound
  have hf (n : ℕ) : (∑' k, f n k) = 4^n * S n :=
    ((sum_term n).mul_left ((4 : ℝ)^n)).tsum_eq
  have hg : (∑' k, g k) = 1/32 := by
    rw [tsum_eq_single 0 (fun k hk => by simp [g, hk])]
    simp [g]
  simpa only [hf, hg] using h

/-! The two exact comparisons used for the finite unions in BX08. -/

/-- At the first level the three denominators 2, 3, 4 suffice. -/
lemma first_ratio : 3 * S 0 > 13 * S 1 := by
  let d (k : ℕ) : ℝ := 3 * term 0 k - 13 * term 1 k
  have hd : HasSum d (3 * S 0 - 13 * S 1) :=
    ((sum_term 0).mul_left 3).sub ((sum_term 1).mul_left 13)
  have outside : ∀ k, k ∉ Finset.range 3 → 0 ≤ d k := by
    intro k hk
    have hk' : (3 : ℝ) ≤ k := by
      have h : 3 ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
      exact_mod_cast h
    have h : 13 * ratio k ≤ 3 := by
      unfold ratio
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    change 0 ≤ 3 * term 0 k - 13 * term (0+1) k
    rw [sub_nonneg, term_step, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (term_pos 0 k).le
  have hp : 0 < ∑ k ∈ Finset.range 3, d k := by
    norm_num [Finset.sum_range_succ, d, term]
  exact sub_pos.mp (hp.trans_le (sum_le_hasSum _ outside hd))

/-- Beyond denominators 2 and 3, compare exponent 7 to exponent 5
with factor 1/16 and reuse the telescoping bound. -/
lemma second_ratio : 3 * S 1 < 13 * S 2 := by
  have tail (n : ℕ) : Summable (fun k => term n (k+2)) :=
    (summable_nat_add_iff (f := term n) 2).2 (summable_term n)
  have h : (∑' k : ℕ, term 1 (k+2)) ≤ (1/16) * ∑' k : ℕ, term 0 (k+2) := by
    refine hasSum_le ?_ (tail 1).hasSum ((tail 0).hasSum.mul_left (1/16))
    intro k
    have hq : ratio (k+2) ≤ 1/16 := by
      unfold ratio
      rw [inv_pow]
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    change term (0+1) (k+2) ≤ (1/16) * term 0 (k+2)
    rw [term_step]
    exact mul_le_mul_of_nonneg_right hq (term_pos 0 (k+2)).le
  have split : (∑ k ∈ Finset.range 2, term 1 k) +
      (∑' k : ℕ, term 1 (k+2)) = S 1 :=
    (summable_term 1).sum_add_tsum_nat_add 2
  have init : (∑ k ∈ Finset.range 2, term 1 k) = 1/128 + 1/2187 := by
    norm_num [Finset.sum_range_succ, term]
  have base : term 2 0 ≤ S 2 :=
    le_hasSum (sum_term 2) 0 (fun k _ => (term_pos 2 k).le)
  rw [init] at split
  norm_num [term] at base
  linarith only [base, split, h, fifth_tail]

end ZetaScale

/-- BX01 in the zero-based normalization of Basic. -/
theorem scale : ScaleSpec where
  pos := ZetaScale.S_pos
  lower := by
    intro n
    unfold w
    linarith only [ZetaScale.lower_raw n]
  upper := ZetaScale.upper
  decreasing := ZetaScale.decreasing
  asymp := ZetaScale.asymp

end FractalCandidates

end

/- FractalCandidates/Spine/Cases.lean -/
/-!
BX08. Exact interval components in two directions. After one digit the
tail is a full interval. Sorting the six translates leaves either one
central gap or a symmetric pair of gaps.
-/

noncomputable section
open Set
namespace FractalCandidates

/-- Inner endpoint of the positive component at u = 2/5. -/
def twoEdge : ℝ := (3/10) * w 0 - S 1

/-- Right endpoint of the central component at u = 3/5. -/
def threeMid : ℝ := (1/5) * w 0 + S 1

/-- Inner endpoint of the positive outer component at u = 3/5. -/
def threeEdge : ℝ := (4/5) * w 0 - S 1

theorem threshold_bracket : threshold 0 < 3/5 ∧ 3/5 < threshold 1 := by
  constructor
  · rw [threshold, div_lt_iff₀ (scale.wpos 0)]
    change 2 * S 1 < 3 / 5 * (S 0 - S 1)
    linarith only [ZetaScale.first_ratio]
  · rw [threshold, lt_div_iff₀ (scale.wpos 1)]
    change 3 / 5 * (S 1 - S 2) < 2 * S 2
    linarith only [ZetaScale.second_ratio]

theorem two_order : 0 < twoEdge ∧ twoEdge < S 0 := by
  unfold twoEdge w
  constructor <;> linarith only [ZetaScale.first_ratio, scale.pos 1]

theorem three_order : 0 < threeMid ∧ threeMid < threeEdge ∧ threeEdge < S 0 := by
  unfold threeMid threeEdge w
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ZetaScale.first_ratio, scale.pos 1]

private theorem six_intervals {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hg : max u (1-u) = 3/5) (x : ℝ) :
    x ∈ normalized u 0 ↔ ∃ i, x - w 0 * pd u i ∈ Icc (-S 1) (S 1) := by
  have ht := filled scale hu 1 (hg.le.trans threshold_bracket.2.le)
  rw [normalized_step scale u 0 x]
  simp only [zero_add, ht]

set_option maxHeartbeats 800000 in
/-- At u = 2/5 the digit indices in increasing order are 3, 2, 1, 4, 5, 0.
The middle spacing, between indices 1 and 4, is the only one above
the first threshold. -/
theorem two_components :
    normalized (2/5) 0 = Icc (-S 0) (-twoEdge) ∪ Icc twoEdge (S 0) := by
  have hw := scale.wpos 0
  have ht : w 0 < 4 * S 1 := scale.upper 0
  have hs : S 0 = w 0 + S 1 := by unfold w; ring
  ext x
  rw [six_intervals (by norm_num [Set.mem_Icc] : (2/5 : ℝ) ∈ Icc 0 1)
      (by norm_num [max_def]), Set.mem_union]
  unfold twoEdge
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    all_goals
      norm_num [pd, Set.mem_Icc] at hi
      obtain ⟨hl,hr⟩ := hi
      first
        | left; constructor <;> linarith
        | right; constructor <;> linarith
  · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩)
    · by_cases h₁ : x ≤ -w 0 + S 1
      · refine ⟨3, ?_⟩
        norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
      by_cases h₂ : x ≤ -(7/10) * w 0 + S 1
      · refine ⟨2, ?_⟩
        norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨1, ?_⟩
      norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
    · by_cases h₁ : x ≤ (3/10) * w 0 + S 1
      · refine ⟨4, ?_⟩
        norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
      by_cases h₂ : x ≤ (7/10) * w 0 + S 1
      · refine ⟨5, ?_⟩
        norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨0, ?_⟩
      norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- At u = 3/5 the three pairs (3,2), (1,4), (5,0) form the
components in increasing order. -/
theorem three_components :
    normalized (3/5) 0 = Icc (-S 0) (-threeEdge) ∪
      (Icc (-threeMid) threeMid ∪ Icc threeEdge (S 0)) := by
  have hw := scale.wpos 0
  have ht : w 0 < 4 * S 1 := scale.upper 0
  have hs : S 0 = w 0 + S 1 := by unfold w; ring
  ext x
  rw [six_intervals (by norm_num [Set.mem_Icc] : (3/5 : ℝ) ∈ Icc 0 1)
      (by norm_num [max_def]), Set.mem_union, Set.mem_union]
  unfold threeEdge threeMid
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    all_goals
      norm_num [pd, Set.mem_Icc] at hi
      obtain ⟨hl,hr⟩ := hi
      first
        | left; constructor <;> linarith
        | right; left; constructor <;> linarith
        | right; right; constructor <;> linarith
  · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩ | ⟨hl,hr⟩)
    · by_cases h : x ≤ -w 0 + S 1
      · refine ⟨3, ?_⟩
        norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨2, ?_⟩
      norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
    · by_cases h : x ≤ -(1/5) * w 0 + S 1
      · refine ⟨1, ?_⟩
        norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨4, ?_⟩
      norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
    · by_cases h : x ≤ (4/5) * w 0 + S 1
      · refine ⟨5, ?_⟩
        norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith
      refine ⟨0, ?_⟩
      norm_num [pd, Set.mem_Icc] <;> constructor <;> linarith

structure CasesSpec : Prop where
  bracket : threshold 0 < 3/5 ∧ 3/5 < threshold 1
  orderTwo : 0 < twoEdge ∧ twoEdge < S 0
  orderThree : 0 < threeMid ∧ threeMid < threeEdge ∧ threeEdge < S 0
  two : normalized (2/5) 0 = Icc (-S 0) (-twoEdge) ∪ Icc twoEdge (S 0)
  three : normalized (3/5) 0 = Icc (-S 0) (-threeEdge) ∪
    (Icc (-threeMid) threeMid ∪ Icc threeEdge (S 0))

theorem bx08_cases : CasesSpec :=
  ⟨threshold_bracket, two_order, three_order, two_components, three_components⟩

end FractalCandidates

end

/- FractalCandidates/Spine/Fat.lean -/
/-!
BX04. Keep the start index n separate from the depth d of a finite
approximation. At each split the four children are separated because
the next tail has length strictly less than the weight of the split.
-/
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FractalCandidates

structure FatSpec : Prop where
  compact : IsCompact (sumset 3)
  perfect : Perfect (sumset 3)
  interior_empty : interior (sumset 3) = ∅
  volume_eq : volume (sumset 3) = (3 : ℝ≥0∞) / 32
  dimension : dimH (sumset 3) = 1

namespace Fat

/-- The preimage form of translation is convenient for Lebesgue measure. -/
def child (n : ℕ) (i : Fin 4) (T : Set ℝ) : Set ℝ :=
  (fun x => -(w n * num 3 i) + x) ⁻¹' T

def level : ℕ → ℕ → Set ℝ
  | 0, n => Icc 0 (S n * 3)
  | d+1, n => ⋃ i : Fin 4, child n i (level d (n+1))

private lemma inside (hs : ScaleSpec) (d n : ℕ) :
    level d n ⊆ Icc 0 (S n * 3) := by
  induction d generalizing n with
  | zero => exact fun _ hx => hx
  | succ d ih =>
    intro x hx
    rw [level] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hh : -(w n * num 3 i) + x ∈ Icc 0 (S (n+1) * 3) := ih (n+1) hi
    have hnum : num 3 i ≤ 3 := by simpa using (num_bounds 3 i).2
    have hn0 : 0 ≤ num 3 i := (num_bounds 3 i).1
    have hw := (hs.wpos n).le
    have hl := mul_nonneg hw hn0
    have hr := mul_le_mul_of_nonneg_left hnum hw
    have he : w n = S n - S (n+1) := rfl
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

private lemma nested (hs : ScaleSpec) (d n : ℕ) :
    level (d+1) n ⊆ level d n := by
  induction d generalizing n with
  | zero => exact inside hs 1 n
  | succ d ih =>
    intro x hx
    rw [level] at hx ⊢
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, ih (n+1) hi⟩

private lemma measurable (d n : ℕ) : MeasurableSet (level d n) := by
  induction d generalizing n with
  | zero => exact measurableSet_Icc
  | succ d ih =>
    rw [level]
    refine MeasurableSet.iUnion fun i => ?_
    unfold child
    exact (measurable_const.add measurable_id) (ih (n+1))

private lemma unique_child (hs : ScaleSpec) {n d e : ℕ} {i j : Fin 4} {x : ℝ}
    (hi : x ∈ child n i (level d (n+1)))
    (hj : x ∈ child n j (level e (n+1))) : i = j := by
  have li : -(w n * num 3 i) + x ∈ Icc 0 (S (n+1) * 3) := inside hs d (n+1) hi
  have lj : -(w n * num 3 j) + x ∈ Icc 0 (S (n+1) * 3) := inside hs e (n+1) hj
  have prior {a b : Fin 4} (hab : a < b) :
      w n * num 3 a + S (n+1) * 3 < w n * num 3 b := by
    simpa using ordered_children hs (m := 3) (by decide) n hab
  rcases lt_trichotomy i j with hij | hij | hij
  · linarith [prior hij, li.2, lj.1]
  · exact hij
  · linarith [prior hij, lj.2, li.1]

private lemma level_contains (hs : ScaleSpec) (d n : ℕ) (a : ℕ → Fin 4) :
    digits 3 n a ∈ level d n := by
  induction d generalizing n a with
  | zero => simpa [level] using digit_bound hs 3 n a
  | succ d ih =>
    rw [level, digit_step hs 3 n a]
    apply mem_iUnion.mpr
    refine ⟨a 0, ?_⟩
    change -(w n * num 3 (a 0)) +
      (w n * num 3 (a 0) + digits 3 (n+1) (shift a)) ∈ level d (n+1)
    rw [show -(w n * num 3 (a 0)) +
      (w n * num 3 (a 0) + digits 3 (n+1) (shift a)) =
      digits 3 (n+1) (shift a) by ring]
    exact ih (n+1) (shift a)

/-- The first digit at depth one is forced at every depth. -/
theorem intersection (hs : ScaleSpec) (N : ℕ) :
    (⋂ d, level d N) = range (digits 3 N) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    refine realize hs (d := num 3) (N := N) (fun n => ⋂ d, level d n) 3 ?_ ?_ hx
    · intro n _ y hy
      have hy0 : y ∈ Icc 0 (S n * 3) := mem_iInter.mp hy 0
      rw [abs_of_nonneg hy0.1]
      exact hy0.2
    · intro n _ y hy
      have hy1 : y ∈ ⋃ i : Fin 4, child n i (level 0 (n+1)) := mem_iInter.mp hy 1
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy1
      refine ⟨i, mem_iInter.mpr ?_⟩
      intro d
      have hyd : y ∈ ⋃ j : Fin 4, child n j (level d (n+1)) := mem_iInter.mp hy (d+1)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hyd
      have hij := unique_child hs hi hj
      subst j
      change -(w n * num 3 i) + y ∈ level d (n+1) at hj
      rwa [sub_eq_add_neg, add_comm]
  · rintro _ ⟨a, rfl⟩
    exact mem_iInter.mpr fun d => level_contains hs d N a

/-- The length of the disjoint approximation at finite depth. -/
theorem level_volume (hs : ScaleSpec) (d n : ℕ) :
    volume (level d n) = ENNReal.ofReal ((4 : ℝ)^d * S (d+n) * 3) := by
  induction d generalizing n with
  | zero => simp [level, Real.volume_Icc]
  | succ d ih =>
    let C : Fin 4 → Set ℝ := fun i => child n i (level d (n+1))
    have hm (i : Fin 4) : MeasurableSet (C i) := by
      unfold C child
      exact (measurable_const.add measurable_id) (measurable d (n+1))
    have hd : Pairwise (fun i j => Disjoint (C i) (C j)) :=
      fun _ _ hne => Set.disjoint_left.mpr fun _ hi hj => hne (unique_child hs hi hj)
    have hv (i : Fin 4) : volume (C i) = volume (level d (n+1)) :=
      measure_preimage_add volume (-(w n * num 3 i)) (level d (n+1))
    change volume (⋃ i, C i) = _
    rw [measure_iUnion hd hm, tsum_fintype]
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ih (n+1)]
    have he : (4 : ℝ)^(d+1) * S (d+1+n) * 3 =
        4 * (4^d * S (d+(n+1)) * 3) := by
      rw [show d+1+n = d+(n+1) by omega, pow_succ]
      ring
    rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num

theorem length (hs : ScaleSpec) : volume (sumset 3) = (3 : ℝ≥0∞) / 32 := by
  have hm : Antitone (fun d => level d 0) :=
    antitone_nat_of_succ_le fun d => nested hs d 0
  have hf : volume (level 0 0) ≠ ∞ := by
    rw [level_volume hs]
    exact ENNReal.ofReal_ne_top
  have hm' := tendsto_measure_iInter_atTop
    (μ := (volume : Measure ℝ)) (s := fun d => level d 0)
    (fun d => (measurable d 0).nullMeasurableSet) hm ⟨0,hf⟩
  have hl := ENNReal.tendsto_ofReal (hs.asymp.mul_const 3)
  rw [sumset_eq hs 3, ← intersection hs 0]
  have he : Tendsto (volume ∘ (fun d => level d 0)) atTop
      (𝓝 (ENNReal.ofReal ((1 / 32 : ℝ) * 3))) := by
    simpa only [Function.comp_def, level_volume hs, Nat.add_zero] using hl
  have hlim := tendsto_nhds_unique hm' he
  rw [hlim, show (1 / 32 : ℝ) * 3 = 3 / 32 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]
  norm_num

private theorem perfect_range (hf : Continuous (digits 3 0))
    (hi : Function.Injective (digits 3 0)) : Perfect (range (digits 3 0)) := by
  refine ⟨(isCompact_range hf).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ U hU
  have ht : digits 3 0 ⁻¹' U ∈ 𝓝 a := hf.continuousAt hU
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨I, t, ht, hsub⟩ := ht
  obtain ⟨i, _, hiI⟩ := (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).exists_notMem_finset I
  obtain ⟨b, hb⟩ := exists_ne (a i)
  let a' := Function.update a i b
  have ha' : a' ∈ (I : Set ℕ).pi t := by
    intro j hj
    have hji : j ≠ i := fun e => hiI (e ▸ hj)
    simpa [a', hji] using mem_of_mem_nhds (ht j)
  refine ⟨digits 3 0 a', ⟨hsub ha', Set.mem_range_self a'⟩, ?_⟩
  intro he
  exact hb (by simpa [a'] using congrFun (hi he) i)

private theorem empty_interior (hf : Continuous (digits 3 0))
    (hi : Function.Injective (digits 3 0)) : interior (range (digits 3 0)) = ∅ := by
  have hd : IsTotallyDisconnected (range (digits 3 0)) :=
    (hf.isClosedEmbedding hi).isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have he := hd _ hsub (convex_ball x r).isPreconnected
  have hy : x + r/2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, show x+r/2-x = r/2 by ring,
      abs_of_pos (by positivity : 0 < r/2)]
    linarith
  have := he (Metric.mem_ball_self hr) hy
  linarith

end Fat

theorem fat (hs : ScaleSpec) : FatSpec := by
  have hf : Continuous (digits 3 0) := series_continuous hs (num 3) 0
  have hi := digits_inj hs (m := 3) (by decide) 0
  have hv := Fat.length hs
  refine ⟨?_, ?_, ?_, hv, ?_⟩
  · rw [sumset_eq hs 3]
    exact isCompact_range hf
  · rw [sumset_eq hs 3]
    exact Fat.perfect_range hf hi
  · rw [sumset_eq hs 3]
    exact Fat.empty_interior hf hi
  · have hh : (Measure.hausdorffMeasure (1 : ℝ)) (sumset 3) = (3 : ℝ≥0∞) / 32 := by
      rw [hausdorffMeasure_real, hv]
    have hn : (Measure.hausdorffMeasure ((1 : ℝ≥0) : ℝ)) (sumset 3) ≠ 0 := by
      rw [NNReal.coe_one, hh]
      positivity
    have ht : (Measure.hausdorffMeasure ((1 : ℝ≥0) : ℝ)) (sumset 3) ≠ ∞ := by
      rw [NNReal.coe_one, hh]
      finiteness
    simpa using dimH_of_hausdorffMeasure_ne_zero_ne_top (d := (1 : ℝ≥0)) hn ht

end FractalCandidates

end

/- FractalCandidates/Spine/Laws.lean -/
/-!
BX09. Each draw is a uniform column of three independent bits. The two
real random variables below use the very same infinite product measure.
We first prove singularity on digit space and then transport it to ℝ.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace FractalCandidates

def lawCode (a : ℕ → Fin 4) : ℝ := ∑' n, w n * (a n : ℝ)

namespace Laws

abbrev Col := Fin 2 × Fin 2 × Fin 2
abbrev Words := ℕ → Fin 4

def pairD (b : Col) : Fin 4 := ⟨b.1.val + 2 * b.2.1.val, by omega⟩
def tripleD (b : Col) : Fin 4 := ⟨b.1.val + b.2.1.val + b.2.2.val, by omega⟩

def colLaw : Measure Col := (PMF.uniformOfFintype Col).toMeasure
instance : IsProbabilityMeasure colLaw := by unfold colLaw; infer_instance

def draw : Measure (ℕ → Col) := Measure.infinitePi (fun _ : ℕ => colLaw)

def pairValue (b : ℕ → Col) : ℝ :=
  k (fun n => (b n).1) + 2 * k (fun n => (b n).2.1)

def tripleValue (b : ℕ → Col) : ℝ :=
  k (fun n => (b n).1) + k (fun n => (b n).2.1) + k (fun n => (b n).2.2)

def digitLaw (f : Col → Fin 4) : Measure (Fin 4) := colLaw.map f
instance (f : Col → Fin 4) : IsProbabilityMeasure (digitLaw f) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite f).aemeasurable

def wordLaw (f : Col → Fin 4) : Measure Words :=
  Measure.infinitePi (fun _ : ℕ => digitLaw f)

instance (f : Col → Fin 4) : IsProbabilityMeasure (wordLaw f) := by
  unfold wordLaw
  infer_instance

def readWord (f : Col → Fin 4) (b : ℕ → Col) : Words := fun n => f (b n)

theorem readWord_law (f : Col → Fin 4) : draw.map (readWord f) = wordLaw f :=
  Measure.infinitePi_map_pi (fun _ : ℕ => colLaw)
    (f := fun _ => f) (fun _ => measurable_of_finite f)

theorem readWord_meas (f : Col → Fin 4) : Measurable (readWord f) :=
  measurable_pi_iff.mpr fun i => (measurable_of_finite f).comp (measurable_pi_apply i)

private lemma sum_bit (h : ScaleSpec) (a : Bits) :
    HasSum (fun n => w n * (a n : ℝ)) (k a) := by
  have hw : Summable w := by simpa using (h.tail 0).summable
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h.wpos n).le (by positivity)) ?_ hw
  intro n
  exact mul_le_of_le_one_right (h.wpos n).le (by
    have hbit : (a n).val ≤ 1 := by omega
    exact_mod_cast hbit)

theorem pair_formula (h : ScaleSpec) :
    pairValue = lawCode ∘ readWord pairD := by
  funext b
  have hs := (sum_bit h (fun n => (b n).1)).add
    ((sum_bit h (fun n => (b n).2.1)).mul_left 2)
  change pairValue b = ∑' n, w n * ((pairD (b n)).val : ℝ)
  refine Eq.trans hs.tsum_eq.symm (tsum_congr ?_)
  intro n
  simp only [pairD, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem triple_formula (h : ScaleSpec) :
    tripleValue = lawCode ∘ readWord tripleD := by
  funext b
  have hs := ((sum_bit h (fun n => (b n).1)).add
    (sum_bit h (fun n => (b n).2.1))).add (sum_bit h (fun n => (b n).2.2))
  change tripleValue b = ∑' n, w n * ((tripleD (b n)).val : ℝ)
  refine Eq.trans hs.tsum_eq.symm (tsum_congr ?_)
  intro n
  simp only [tripleD, Nat.cast_add]
  ring

private def count (f : Col → Fin 4) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fun b : Col => f b = i)).card

private theorem mass (f : Col → Fin 4) (i : Fin 4) :
    digitLaw f {i} = (count f i : ℝ≥0∞) / 8 := by
  unfold digitLaw colLaw
  rw [Measure.map_apply (measurable_of_finite f) (measurableSet_singleton i)]
  change (PMF.uniformOfFintype Col).toMeasure {b | f b = i} = _
  rw [PMF.toMeasure_uniformOfFintype_apply {b : Col | f b = i}
    (Set.toFinite {b : Col | f b = i}).measurableSet]
  simp [Col, Fintype.card_subtype, count]
  <;> norm_num

theorem pair_mass (i : Fin 4) : digitLaw pairD {i} = 2 / 8 := by
  have h : ∀ j, count pairD j = 2 := by decide
  rw [mass, h]
  norm_num

theorem triple_mass (i : Fin 4) :
    digitLaw tripleD {i} = (if i = 0 ∨ i = 3 then 1 else 3) / 8 := by
  have h : ∀ j, count tripleD j = if j = 0 ∨ j = 3 then 1 else 3 := by decide
  rw [mass, h]
  split <;> norm_num

/- Every nonempty neighborhood of a code contains a positive cylinder. -/
private theorem full_support (f : Col → Fin 4)
    (hp : ∀ i, 0 < digitLaw f {i}) (hc : Continuous lawCode) :
    ((wordLaw f).map lawCode).support = range lawCode := by
  apply Set.Subset.antisymm
  · have hcl := (isCompact_range hc).isClosed
    apply Measure.support_subset_of_isClosed hcl
    rw [mem_ae_iff, Measure.map_apply hc.measurable hcl.measurableSet.compl]
    have he : lawCode ⁻¹' (range lawCode)ᶜ = ∅ := by
      ext a
      simp [Set.mem_range_self]
    rw [he, measure_empty]
  · rintro _ ⟨a, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro V hV
    have hm : lawCode ⁻¹' V ∈ 𝓝 a := hc.continuousAt hV
    rw [nhds_pi, Filter.mem_pi'] at hm
    obtain ⟨I, t, ht, hsub⟩ := hm
    refine lt_of_lt_of_le ?_ (Measure.le_map_apply hc.measurable.aemeasurable V)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    unfold wordLaw
    rw [Measure.infinitePi_pi _ (fun i _ => (Set.toFinite (t i)).measurableSet)]
    apply pos_of_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (lt_of_lt_of_le (hp (a i))
      (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds (ht i))))).ne'

private def zeroBit : Fin 4 → ℝ := ({0} : Set (Fin 4)).indicator 1

def zeroFrequency (a : Words) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, zeroBit (a i)) / n

theorem frequency (f : Col → Fin 4) :
    ∀ᵐ a ∂wordLaw f, Tendsto (zeroFrequency a) atTop (𝓝 ((digitLaw f {0}).toReal)) := by
  let X : ℕ → Words → ℝ := fun i a => zeroBit (a i)
  have hm : Measurable zeroBit := measurable_of_finite _
  have hev (i : ℕ) : (wordLaw f).map (fun a => a i) = digitLaw f :=
    Measure.infinitePi_map_eval (fun _ : ℕ => digitLaw f) i
  have hmap (i : ℕ) : (wordLaw f).map (X i) = (digitLaw f).map zeroBit := by
    exact (Measure.map_map (μ := wordLaw f) hm
      (measurable_pi_apply (X := fun _ : ℕ => Fin 4) i)).symm.trans
      (congrArg (fun μ : Measure (Fin 4) => μ.map zeroBit) (hev i))
  have hind : iIndepFun X (wordLaw f) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => digitLaw f)
      (X := fun _ => zeroBit) (fun _ => hm)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) (wordLaw f) (wordLaw f) :=
    ⟨(hm.comp (measurable_pi_apply i)).aemeasurable,
     (hm.comp (measurable_pi_apply 0)).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  let B : Set Words := (fun a : Words => a 0) ⁻¹' {0}
  have hB : MeasurableSet B := measurable_pi_apply 0 (measurableSet_singleton _)
  have hX : X 0 = B.indicator 1 := by
    funext a
    simp [X, B, zeroBit, Set.indicator]
  have hi : Integrable (X 0) (wordLaw f) := by
    rw [hX]
    exact (integrable_const (1 : ℝ)).indicator hB
  have he : (∫ a, X 0 a ∂wordLaw f) = (digitLaw f {0}).toReal := by
    rw [hX, integral_indicator_one hB, measureReal_def]
    have h := congrArg (fun μ : Measure (Fin 4) => μ {0}) (hev 0)
    change ((wordLaw f).map (fun a => a 0)) {0} = digitLaw f {0} at h
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _)] at h
    exact congrArg ENNReal.toReal h
  have hs := strong_law_ae_real X hi (fun _ _ hij => hind.indepFun hij) hid
  rw [he] at hs
  exact hs

private theorem singular :
    wordLaw tripleD ⟂ₘ wordLaw pairD := by
  have hne : (digitLaw tripleD {0}).toReal ≠ (digitLaw pairD {0}).toReal := by
    rw [triple_mass, pair_mass]
    norm_num [ENNReal.toReal_div]
  rw [Measure.mutuallySingular_iff_disjoint_ae, Filter.disjoint_iff]
  refine ⟨{a | Tendsto (zeroFrequency a) atTop (𝓝 ((digitLaw tripleD {0}).toReal))},
    frequency tripleD, {a | Tendsto (zeroFrequency a) atTop (𝓝 ((digitLaw pairD {0}).toReal))},
    frequency pairD, Set.disjoint_left.mpr ?_⟩
  intro a ha hb
  exact hne (tendsto_nhds_unique ha hb)

/- Equal volumes for cylinder images. A finite set of coordinates
   need not be an initial segment. -/
private def fill (I : Finset ℕ) (x : I → Fin 4) (a : Words) : Words :=
  fun i => if hi : i ∈ I then x ⟨i,hi⟩ else a i

private lemma sum_word (h : ScaleSpec) (a : Words) :
    HasSum (fun n => w n * (a n : ℝ)) (lawCode a) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h.wpos n).le (by positivity))
    ?_ (h.total.summable.mul_right 3)
  intro n
  apply mul_le_mul_of_nonneg_left _ (h.wpos n).le
  have hn : (a n).val ≤ 3 := by omega
  exact_mod_cast hn

private lemma split_fill (h : ScaleSpec) (I : Finset ℕ) (x : I → Fin 4) (a : Words) :
    lawCode (fill I x a) = lawCode (fill I x 0) + lawCode (fill I 0 a) := by
  have hs := (sum_word h (fill I x 0)).add (sum_word h (fill I 0 a))
  refine Eq.trans (tsum_congr ?_) hs.tsum_eq
  intro i
  by_cases hi : i ∈ I <;> simp [fill, hi]

private def fiber (I : Finset ℕ) (x : I → Fin 4) : Set Words :=
  (fun a : Words => I.restrict a) ⁻¹' {x}

private lemma image_fiber (h : ScaleSpec) (I : Finset ℕ) (x : I → Fin 4) :
    lawCode '' fiber I x =
      (fun z => -lawCode (fill I x 0) + z) ⁻¹' range (fun a => lawCode (fill I 0 a)) := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    change I.restrict a = x at ha
    have same : fill I x a = a := by
      subst x
      funext i
      by_cases hi : i ∈ I <;> simp [fill, hi]
    refine ⟨a, ?_⟩
    have e := split_fill h I x a
    rw [same] at e
    change lawCode (fill I 0 a) = -lawCode (fill I x 0) + lawCode a
    linarith
  · rintro ⟨a, ha⟩
    change lawCode (fill I 0 a) = -lawCode (fill I x 0) + z at ha
    refine ⟨fill I x a, ?_, ?_⟩
    · change I.restrict (fill I x a) = x
      funext i
      change fill I x a i.val = x i
      simp [fill, i.property]
    · rw [split_fill h I x a, ha]
      ring

private lemma uniform_mass {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (he : ∀ a b, μ {a} = μ {b}) (a : α) : μ {a} = 1 / (Fintype.card α : ℝ≥0∞) := by
  have hn : Fintype.card α ≠ 0 := (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  apply (ENNReal.eq_div_iff (by exact_mod_cast hn) (by simp)).mpr
  calc
    (Fintype.card α : ℝ≥0∞) * μ {a} = ∑ _b : α, μ {a} := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ b : α, μ {b} := Finset.sum_congr rfl fun b _ => he a b
    _ = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

/-- Pulling length back to words makes every finite marginal uniform.
The proof uses translations of the cylinders and uniqueness of the
projective limit, with no regularity assumption on a decoder. -/
private theorem flat (h : ScaleSpec) (he : MeasurableEmbedding lawCode)
    (hr : range lawCode = sumset 3) (hv : volume (sumset 3) = (3 : ℝ≥0∞) / 32) :
    (wordLaw pairD).map lawCode =
      ((3 : ℝ≥0∞) / 32)⁻¹ • (volume.restrict (sumset 3)) := by
  let c := (3 : ℝ≥0∞) / 32
  let μ : Measure Words := c⁻¹ • (volume.comap lawCode)
  have hc : c ≠ 0 := by unfold c; positivity
  have hf : c ≠ ∞ := by unfold c; finiteness
  haveI : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.comap_apply _ he.injective he.measurableSet_image' _ MeasurableSet.univ,
      image_univ, hr, hv]
    exact ENNReal.inv_mul_cancel hc hf
  have hμ : wordLaw pairD = μ := by
    apply (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ => digitLaw pairD)).unique
    intro I
    let r : Words → (I → Fin 4) := fun a => I.restrict a
    have hm : Measurable r := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
    haveI : IsProbabilityMeasure (μ.map r) := Measure.isProbabilityMeasure_map hm.aemeasurable
    have equal (x y : I → Fin 4) : μ.map r {x} = μ.map r {y} := by
      have mass_fiber (z : I → Fin 4) : μ.map r {z} =
          c⁻¹ * volume (range (fun a => lawCode (fill I 0 a))) := by
        rw [Measure.map_apply hm (measurableSet_singleton _)]
        have hfib : MeasurableSet (fiber I z) := hm (measurableSet_singleton z)
        change (c⁻¹ • (volume.comap lawCode) : Measure Words) (fiber I z) = _
        rw [Measure.smul_apply, smul_eq_mul,
          Measure.comap_apply _ he.injective he.measurableSet_image' _ hfib,
          image_fiber h, measure_preimage_add]
      exact (mass_fiber x).trans (mass_fiber y).symm
    let ν : Measure (I → Fin 4) := Measure.pi (fun _ : I => digitLaw pairD)
    have equal' (x y : I → Fin 4) : ν {x} = ν {y} := by
      unfold ν
      rw [Measure.pi_singleton, Measure.pi_singleton]
      exact Finset.prod_congr rfl fun i _ => (pair_mass _).trans (pair_mass _).symm
    change μ.map r = ν
    exact Measure.ext_of_singleton fun x =>
      (uniform_mass _ equal x).trans (uniform_mass _ equal' x).symm
  rw [hμ]
  unfold μ
  rw [Measure.map_smul, he.map_comap, hr]

end Laws

open Laws

/-- BX09 on the canonical space of three fair bits per column. -/
structure LawSpec : Prop where
  pairDigits : ∀ i, digitLaw pairD {i} = 2 / 8
  tripleDigits : ∀ i, digitLaw tripleD {i} = (if i = 0 ∨ i = 3 then 1 else 3) / 8
  pairSupport : (draw.map pairValue).support = sumset 3
  tripleSupport : (draw.map tripleValue).support = sumset 3
  uniform : draw.map pairValue = ((3 : ℝ≥0∞) / 32)⁻¹ • volume.restrict (sumset 3)
  singular : draw.map tripleValue ⟂ₘ draw.map pairValue

theorem laws (h : ScaleSpec) (hc : Continuous lawCode) (hi : Function.Injective lawCode)
    (hr : range lawCode = sumset 3) (hv : volume (sumset 3) = (3 : ℝ≥0∞) / 32) :
    LawSpec := by
  have he := (hc.isClosedEmbedding hi).measurableEmbedding
  have hp : draw.map pairValue = (wordLaw pairD).map lawCode := by
    rw [pair_formula h, ← Measure.map_map hc.measurable (readWord_meas pairD), readWord_law]
  have ht : draw.map tripleValue = (wordLaw tripleD).map lawCode := by
    rw [triple_formula h, ← Measure.map_map hc.measurable (readWord_meas tripleD), readWord_law]
  refine ⟨pair_mass, triple_mass, ?_, ?_, hp.trans (Laws.flat h he hr hv), ?_⟩
  · rw [hp]
    exact (Laws.full_support pairD (fun i => by rw [pair_mass]; positivity) hc).trans hr
  · rw [ht]
    exact (Laws.full_support tripleD
      (fun i => by rw [triple_mass]; split <;> positivity) hc).trans hr
  · rw [ht, hp]
    exact he.mutuallySingular_map Laws.singular

/-- The singular law is singular even with respect to unrestricted
Lebesgue measure on the line. -/
theorem LawSpec.singular_volume (h : LawSpec) : draw.map tripleValue ⟂ₘ volume := by
  have hr : volume.restrict (sumset 3) ⟂ₘ draw.map tripleValue := by
    have hs := h.singular.symm.smul ((3 : ℝ≥0∞) / 32)
    have hn : (3 : ℝ≥0∞) / 32 ≠ 0 := by positivity
    have hf : (3 : ℝ≥0∞) / 32 ≠ ∞ := by finiteness
    rwa [h.uniform, smul_smul, ENNReal.mul_inv_cancel hn hf, one_smul] at hs
  have hv : volume (hr.nullSet ∩ sumset 3) = 0 := by
    rw [← Measure.restrict_apply hr.measurableSet_nullSet]
    exact hr.measure_nullSet
  have hc : draw.map tripleValue (sumset 3)ᶜ = 0 := by
    rw [← h.tripleSupport]
    exact Measure.measure_compl_support
  have hn : draw.map tripleValue (hr.nullSetᶜ ∪ (sumset 3)ᶜ) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply le_trans (measure_union_le _ _)
    rw [hr.measure_compl_nullSet, hc, zero_add]
  apply Measure.MutuallySingular.symm
  apply Measure.MutuallySingular.mk hv hn
  intro x _
  by_cases hx : x ∈ hr.nullSet
  · by_cases hy : x ∈ sumset 3
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (Or.inr hy)
  · exact Or.inr (Or.inl hx)

end FractalCandidates

end

/- FractalCandidates/Spine/Endpoints.lean -/
/-! Public statements and proofs for the nine indexed endpoints. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FractalCandidates

structure ScaleResult : Prop where
  estimates : ScaleSpec
  zeta : ∀ n : ℕ, (w n : ℂ) =
    riemannZeta ((2*n+5 : ℕ) : ℂ) - riemannZeta ((2*n+7 : ℕ) : ℂ)
  tails : ∀ n, HasSum (fun i => w (i+n)) (S n)
  ratio : Tendsto (fun n => w n / S (n+1)) atTop (𝓝 3)
  tailLimit : Tendsto (fun n => (4 : ℝ)^n * S (n+1)) atTop (𝓝 (1/128 : ℝ))
  weightLimit : Tendsto (fun n => (4 : ℝ)^n * w n) atTop (𝓝 (3/128 : ℝ))

theorem BX01 : ScaleResult :=
  ⟨scale, ZetaScale.w_zeta, scale.tail, scale.ratio_limit,
    scale.shifted_asymp, scale.weight_asymp⟩

def AlphabetResult : Prop :=
  ∀ {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Fin q → E} {δ L B : ℝ}, Alphabet d δ L B → CodeSpec d

theorem BX02 : AlphabetResult := by
  intro q E _ _ _ d δ L B hd
  exact bx02_of_scale BX01.estimates hd

private theorem smallAlphabet (m : ℕ) (hl : 1 ≤ m) (hr : m ≤ 2) :
    Alphabet (fun _ => num m) 1 m m := by
  refine ⟨by omega, by norm_num, by positivity, ?_, ?_, ?_, ?_⟩
  · have hh : (m : ℝ) ≤ 2 := by exact_mod_cast hr
    linarith
  · intro _ i
    rw [Real.norm_of_nonneg (num_bounds m i).1]
    exact (num_bounds m i).2
  · intro _ i j hij
    rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : num m i + 1 ≤ num m j := by
        unfold num
        exact_mod_cast (show i.val + 1 ≤ j.val from h)
      linarith [neg_le_abs (num m i - num m j)]
    · have h' : num m j + 1 ≤ num m i := by
        unfold num
        exact_mod_cast (show j.val + 1 ≤ i.val from h)
      linarith [le_abs_self (num m i - num m j)]
  · intro _ i j
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(num_bounds m i).1, (num_bounds m i).2,
      (num_bounds m j).1, (num_bounds m j).2]

theorem small_dimension (m : ℕ) (hl : 1 ≤ m) (hr : m ≤ 2) :
    dimH (range (digits m 0)) = ENNReal.ofReal (Real.log (m+1 : ℕ) / Real.log 4) := by
  have hh := (BX02 (smallAlphabet m hl hr)).dimension
  simpa only [digits, series, code, smul_eq_mul, Nat.add_zero] using hh

structure SumResult : Prop where
  representation : ∀ m, sumset m = range (digits m 0)
  unique : ∀ m, m ≤ 3 → Function.Injective (digits m 0)
  binary : dimH K = ENNReal.ofReal (1 / 2)
  ternary : dimH (sumset 2) = ENNReal.ofReal (Real.log 3 / Real.log 4)
  test : ∀ a b c : Bits, passes (k a) (k b) (k c) ↔ ∀ n,
    (a n).val + (b n).val + (c n).val = 1 ∨ (a n).val + (b n).val + (c n).val = 2

theorem BX03 : SumResult := by
  refine ⟨sumset_eq scale, fun m hm => digits_inj scale hm 0, ?_, ?_, triple_test scale⟩
  · change dimH (range (digits 1 0)) = _
    rw [small_dimension 1 (by decide) (by decide)]
    rw [show ((1+1 : ℕ) : ℝ) = 2 by norm_num, binary_log_ratio]
  · rw [sumset_eq scale]
    rw [small_dimension 2 (by decide) (by decide), show ((2+1 : ℕ) : ℝ) = 3 by norm_num]

theorem BX04 : FatSpec := fat scale

def IntervalResult : Prop := ∀ m : ℕ, 4 ≤ m → sumset m = Icc 0 (S 0 * m)

theorem BX05 : IntervalResult := sumset_interval scale

structure PlaneResult : Prop where
  roots : ∀ z : ℂ, z ∈ R ↔
    ∃ d : ℕ → ℂ, (∀ n, d n ^ 6 = 1) ∧ (∑' n, w n • d n) = z
  bijection : BijOn tripleMap passing R
  dimension : dimH R = ENNReal.ofReal (Real.log 6 / Real.log 4)
  rotations : ∀ u : ℂ, u ^ 6 = 1 → (fun z => u*z) '' R = R
  conjugation : (fun z => star z) '' R = R

theorem BX06 : PlaneResult := by
  refine ⟨mem_plane, plane_bij scale, ?_, fun _ hu => rotation scale hu, reflection scale⟩
  simpa only [R, plane, Nat.cast_ofNat] using (BX02 dirAlphabet).dimension

structure ProjectionResult : Prop where
  parameter : threshold 0 = 2 * A 7 / (A 5 - A 7)
  limit : Tendsto threshold atTop (𝓝 (2/3 : ℝ))
  normalization : ∀ θ ∈ Icc 0 (Real.pi/6),
    proj θ '' R = (fun x => Real.cos θ * x) '' normalized (slope θ) 0
  exactInterval : ∀ θ ∈ Icc 0 (Real.pi/6),
    proj θ '' R = Icc (-S 0 * Real.cos θ) (S 0 * Real.cos θ) ↔
      1 - threshold 0 ≤ slope θ ∧ slope θ ≤ threshold 0
  angles : ∀ θ ∈ Icc 0 (Real.pi/6),
    proj θ '' R = Icc (-S 0 * Real.cos θ) (S 0 * Real.cos θ) ↔
      θ ∈ Icc (angle (1 - threshold 0)) (angle (threshold 0))

theorem BX07 : ProjectionResult :=
  ⟨rfl, threshold_limit scale, fun _ h => projection_scale scale h,
    fun _ h => full_shadow scale h, fun _ h => angle_criterion scale h⟩

structure ShadowResult : Prop where
  finite : ∀ θ ∈ Icc 0 (Real.pi/6), slope θ ∈ Ioo (1/3) (2/3) →
    ∃ N, PrefixCover (proj θ '' R) N
  examples : CasesSpec
  atThirty : FiberSpec

theorem BX08 : ShadowResult :=
  ⟨fun _ h => finite_shadows scale h, bx08_cases, bx08_fibers scale⟩

theorem BX09 : LawSpec :=
  laws scale (series_continuous scale (num 3) 0) (digits_inj scale (m := 3) le_rfl 0)
    (BX03.representation 3).symm BX04.volume_eq

end FractalCandidates

end

/- FractalCandidates/main.lean -/
/-! Fraktalien · FRACTAL_CANDIDATES_B-TIER.txt · BX01 through BX09 -/
namespace FractalCandidates

/-- All nine results concern the same Dirichlet series, digit maps and sets. -/
theorem FRACTAL_CANDIDATES :
    ScaleResult ∧ AlphabetResult ∧ SumResult ∧ FatSpec ∧ IntervalResult ∧
    PlaneResult ∧ ProjectionResult ∧ ShadowResult ∧ LawSpec :=
  ⟨BX01, BX02, BX03, BX04, BX05, BX06, BX07, BX08, BX09⟩

end FractalCandidates
