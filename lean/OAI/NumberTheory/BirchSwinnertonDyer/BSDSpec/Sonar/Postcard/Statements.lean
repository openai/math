module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq

/-!
# Interface: field families, prime estimates, reduction of H¹
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

open Filter
open scoped ContDiff

variable {K : Type} [Field K] [NumberField K] [Places K]

@[expose] def classSeq (L : Ext K) (C : Set Gal(L/K)) (n : ℕ) : ℂ :=
  ({v : FPlace K | v.q = n ∧ v.p.val = n ∧ geo (standard K) L v ∈ C}.ncard : ℕ)

variable (K)

structure ClassEstimates : Prop where
  /-- Uniform in fields L of given max degree and ramified characteristic ≤ log X. -/
  class_uniform (d : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ c > (0 : ℝ), ∀ᶠ X in atTop,
      ∀ (S : Finset (FPlace K)), (∀ v ∈ S, (v.p.val : ℝ) ≤ Real.log X) →
      ∀ L, Family (standard K) S d L →
      ∀ C : Set Gal(L/K), (∀ x ∈ C, ∀ y, IsConj x y → y ∈ C) →
      ∀ ξ : ℝ, ‖Sums.F (classSeq L C) 0 ((C.ncard : ℂ) / Nat.card Gal(L/K)) X f ξ‖ ≤
        c / Real.sqrt X * (Real.log X + Real.log (4 + |ξ|))

  class_rate (S) (L) (h : Clear (standard K) S L) (C : Set Gal(L/K))
      (hc : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C) :
    Sums.Rate (classSeq L C) 0 0 ((C.ncard : ℂ) / Nat.card Gal(L/K)) 0

structure AVTools : Prop where
  counted {A : Points K} (ha : A.IsAV) : A.Counted
  eulerOk {A : Points K} (ha : A.IsAV) : EulerOk A
  rightPoly_exists {A : Points K} (ha : A.IsAV) {g} (hd : A.dim = g) (v : FPlace K) :
    ∃ P, Box (2*g) v.q P ∧ P.coeff 0 ≠ 0 ∧ RightPoly (standard K) A v P

  det_point {A : Points K} (ha : A.IsAV)
      (v : FPlace K) (hv : A.Good v.toPrime) (j : ℕ) (hj : 0 < j) :
    ((A.euler v.toPrime).reverse.roots.map (fun z ↦ 1 - z^j)).prod = (A.count v.toPrime j : ℂ)

  unram {A : Points K} (ha : A.IsAV)
      (v : FPlace K) (hv : A.Good v.toPrime)
      {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] (hne : ℓ ≠ v.p) (H : H1 A ℓ) :
    (∀ σ ∈ v.inertia, H.ρ σ = 1) ∧
    (H.ρ ((v.arithFrob)⁻¹)).charpoly = (A.euler v.toPrime).reverse

  exists_good_mod {A : Points K} (ha : A.IsAV) {g} (hd : A.dim = g) (S : Finset (FPlace K))
      (hs : Safe (standard K) S A) (ℓ : Nat.Primes) (hℓ : Above (standard K) S ℓ)
      (h : ℕ) (hh : 0 < h) (L) (hc : Cover (standard K) S (matrixBound g (ℓ.val ^ h)) L) :
    ∃ ρ : Gal(L/K) →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod (ℓ.val ^ h)),
      ∀ v ∉ S, ∀ j : ℕ, 0 < j →
        Matrix.det (1 - ρ (geo (standard K) L v)^j) = (A.count v.toPrime j : ZMod (ℓ.val ^ h))

  exists_mod {A : Points K} (ha : A.IsAV) {g} (hd : A.dim = g) (S : Finset (FPlace K))
      (hs : Safe (standard K) S A) (ℓ : Nat.Primes) (hℓ : Above (standard K) S ℓ)
      (L) (hc : Cover (standard K) S (matrixBound g ℓ.val) L)
      [Algebra ℚ_[ℓ] ℂ] (H : H1 A ℓ) :
    ∃ ρ : Gal(L/K) →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ.val),
      ∀ σ : Galois K,
        (∃ P : Polynomial ℤ_[ℓ],
          P.map ((algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])) = (H.ρ σ).charpoly ∧
          P.map (PadicInt.toZMod) = (ρ (restr L σ)).charpoly) ∧
        ∀ Q : Polynomial ℤ, toC Q = (H.ρ σ).charpoly →
          Q.map (Int.castRingHom _) = (ρ (restr L σ)).charpoly

structure TownBase : Prop extends TownResult (standard K), AVTools K, ClassEstimates K

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
