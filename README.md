# Fractal candidates · BX01–BX09

The entry module is `FractalCandidates.main`. Its theorem
`FractalCandidates.FRACTAL_CANDIDATES` conjoins the results indexed
BX01 through BX09. Each indexed theorem is also available individually
in the `FractalCandidates` namespace.

[Mathematical source at revision 1](https://github.com/randogelist/Fraktalien/blob/aaeb27893cc70ab4694e48f67eff3fe4aae4ea97/FRACTAL_CANDIDATES_B-TIER.txt)

## Native build

[Leaner 1 run 52232256553](https://github.com/randogelist/test/actions/runs/52232256553/job/161522613593)
built `+FractalCandidates.main:leanArts` with exit code 0 on 28 December 2026.
The aggregate theorem has no additional conjecture parameters.
Final certification and database admission are separate steps.

The [project revision](https://github.com/randogelist/Fraktalien/commit/7cab4d9fe73296199fed9a7cc43eebee5ace5661) and
[CI copy](https://github.com/randogelist/attack-on-stokes/tree/fae01b4f49b660329cfec749da3a42d4851bf957/Fraktalien)
match across all 13 Lean modules and three build files. The
[request](https://github.com/randogelist/test/blob/80973e075bcfe8044071fd36c3a7cbe3dbbfd021/requests/fraktalien-bx01-bx09-fae01b4-e01-r7.json)
pins the worker, source, package and target.

The package uses Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. The standalone r1 file
predates the CI fixes. Use the modular source for this revision.

## Reading the definitions

Lean indices start at zero. The first weight is ζ(5) − ζ(7), so paper
index j equals Lean n + 1. S n includes the current digit and S (n+1)
is the remaining tail. The normalization is 4^n S n → 1/32.
The complex zeta identity is proved separately in ZetaScale.w_zeta.

The expression sumset m denotes the set of actual sums of m points of K.
BX03 identifies it with the range of a digit expansion. In BX09 the
factor 2 in X + 2Y is ordinary scalar multiplication. Both random
variables are defined on one product of uniform three-bit columns.

The projection angle is in radians. The two example slopes 2/5 and 3/5
refer to u = √3 tan θ. Their interval formulas use the projection
divided by cos θ. BX07 supplies the positive scaling back to the plane.

## Proof map

| Result | Main source in Spine | Content |
| --- | --- | --- |
| BX01 | Basic, Scale | Zeta identity, tails, strict separation, monotonicity and limits |
| BX02 | Dimension | Variable alphabets, embedding and exact Hausdorff dimension |
| BX03 | Digits, Endpoints | Sumsets, uniqueness, two dimensions and the triple test |
| BX04 | Fat | Perfect set with empty interior, measure 3/32 and dimension one |
| BX05 | Expansion, Digits | Every sumset with at least four summands fills its interval |
| BX06 | Plane | Sixth roots, triple bijection, symmetries and dimension |
| BX07 | Projection | Exact interval criterion in slope and angle coordinates |
| BX08 | Projection, Cases, Fibers | Finite unions, two and three components, shadow and fibers at π/6 |
| BX09 | Laws | Digit distributions, supports, normalized length and mutual singularity |

The dimension proof uses finite prefix covers for the upper bound.
For the lower bound it decodes a base-q expansion through a Hölder map
onto the unit interval. The covering arguments for BX04, BX05 and BX07
share the residual construction in the Expansion module. In Lean this
lemma is named FractalCandidates.realize.

The scope of the statements is fixed by the linked mathematical source.
The finite-union condition in BX08 is sufficient. No converse or claim
of historical novelty is included.
