/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
/- The adapted Tau Ceti definitions are copyright (c) 2026 The Tau Ceti contributors,
released under the Apache License, Version 2.0. -/
module

public import Mathlib

/-!
# Definitions for the Formal Conjectures BSD statements

Adapted from `FormalConjectures/Millennium/BSD.lean`. Keeping the continuation
and the arithmetic factors together preserves the shared numeral proofs that
Lean generates for the standalone strong BSD statement.
-/

@[expose] public noncomputable section

namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K]

/-- The $L$-series of `E` has the meromorphic continuation `L` if `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end HasseWeil

namespace WeierstrassCurve

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- The valuation of the discriminant of a minimal model at `v`. -/
def minimalDiscriminantExponent (W : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
    (v.adicCompletion K) ((W⁄(v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat

/-- Product of the finite prime powers in the minimal discriminant. -/
def minimalDiscriminant (W : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ W.minimalDiscriminantExponent v

section Real

variable (W : WeierstrassCurve ℝ)

/-- Reciprocal square root of the cubic, with value zero wherever the cubic is nonpositive. -/
def realPeriodIntegrand (x : ℝ) : ℝ := (√(W.Ψ₂Sq.eval x))⁻¹

/-- Integral of the absolute invariant differential on the whole real curve. -/
def realPeriod : ℝ := 2 * ∫ x, W.realPeriodIntegrand x

end Real

section Complex

variable (W : WeierstrassCurve ℂ)

/-- The density of $\Omega_{\mathbb{C}}$ on the $x$-line: $1 / |\Psi_2^2(x)|$. -/
def complexPeriodIntegrand (x : ℂ) : ℝ := ‖W.Ψ₂Sq.eval x‖⁻¹

/-- The local period at a complex place. -/
def complexPeriod : ℝ := 4 * ∫ x : ℂ, W.complexPeriodIntegrand x

end Complex

section NumberField

open scoped Classical in
/-- Product of archimedean periods corrected by the minimal discriminant. -/
def period {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) : ℝ :=
  (|(Algebra.norm ℚ E.Δ : ℝ)| / E.minimalDiscriminant.absNorm) ^ (1 / 12 : ℝ) *
    ∏ v : NumberField.InfinitePlace K,
      if hv : v.IsReal then (E.map <| NumberField.InfinitePlace.embedding_of_isReal hv).realPeriod
        else (E.map v.embedding).complexPeriod

end NumberField

end WeierstrassCurve

namespace WeierstrassCurve.Affine.Point

variable {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K] {W : Affine K}
  (P Q : W.Point)

/-- The canonical height `lim_n 4⁻ⁿhₓ(2ⁿP)` in terms of the logarithmic height `hₓ`. -/
def canonicalHeight : ℝ := Filter.atTop.limUnder fun n : ℕ ↦ (2 ^ n • P).naiveHeight / 4 ^ n

/-- The Néron--Tate height pairing, defined by polarisation of the canonical height. -/
def neronTatePairing : ℝ := ((P + Q).canonicalHeight - P.canonicalHeight - Q.canonicalHeight) / 2

/-- The Gram matrix of the Néron--Tate height pairing on any family of `K`-rational points. -/
def neronTateMatrix {ι : Type*} (P : ι → W.Point) : Matrix ι ι ℝ :=
  @Matrix.gram _ _ ℝ ⟨neronTatePairing⟩ P

variable (W) in
/-- The absolute determinant of the height pairing on a finite basis of `E(K)` modulo torsion.
For number fields with their standard height instance, this is the non-normalised regulator. -/
def regulator [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)] : ℝ :=
  |(neronTateMatrix (Quotient.out ∘ Module.finBasis ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point))).det|

end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Projective

open IsDedekindDomain NumberField

/-- The points with an integral projective representative whose reduction is non-singular. -/
def nonsingularReduction {R : Type*} [CommRing R] [IsLocalRing R] (K : Type*) [CommRing K]
    [Algebra R K] (W : Projective R) : Set (W⁄K).Point :=
  {P : (W⁄K).Point | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
    (W.map <| IsLocalRing.residue R).Nonsingular (IsLocalRing.residue R <| q ·)}

/-- The local Tamagawa number attached to an integral model. For a minimal model this is the
usual Tamagawa number. This is 0 if there are infinitely many distinct translates. -/
def tamagawaNumber {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (W : Projective R) : ℕ :=
  Nat.card <| Set.range fun P : (W⁄K).Point ↦ (P + ·) '' W.nonsingularReduction K

/-- The product of local Tamagawa numbers for minimal integral models at all the non-archimedean
completions. This is 1 if infinitely many local factors differ from 1. -/
def tamagawaProduct {K : Type*} [Field K] [NumberField K] (W : Projective K) : ℕ :=
  ∏ᶠ v : HeightOneSpectrum <| RingOfIntegers K, tamagawaNumber (v.adicCompletion K)
    (W⁄(v.adicCompletion K) |>.minimal (v.adicCompletionIntegers K) |>.integralModel <|
      v.adicCompletionIntegers K)

end WeierstrassCurve.Projective

end
