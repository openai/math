module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiRoot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Betti pairing and Tate pairing

Compare using the standard roots in the chosen complex embedding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

open GS

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
variable (η : AlgebraicClosure K →ₐ[K] ℂ)

lemma qbar_link : ∃ i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K,
    ∀ x, η (i x) = qbarComplex x := by
  let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨σ,h⟩ := exists_gal_precomp ((η.restrictScalars ℚ).comp i) qbarComplex
  exact ⟨i.comp σ.toAlgHom, h⟩

variable (p : Nat.Primes)

lemma GS.bettiT_end (G : GS K) [G.IsSmooth] [G.FiniteType] (x : G.betti) (n : ℕ) :
    G.mapPts η (G.bettiT η p x n) = G.bettiEnd (p.val^n) x := by
  rw [G.bettiT_apply]
  simp [bettiEnd]

lemma AV.weilT_betti (A : AV K) (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (hi : ∀ x, η (i x) = qbarComplex x) (x : A.betti) (y : A.dual.betti) :
    A.weilT p (A.dual.bettiT η p y) (A.bettiT η p x) =
      Gm.bettiGenOverT p i (A.poincare.betti x y) := by
  refine Tate.ext fun n => Gm.unit.injective (Units.ext (η.injective ?_))
  change ∀ x, η.toRingHom (i x) = _ at hi
  rw [A.unit_weilT, Gm.bettiGenOverT_val, map_intCast, bettiRootIsoOver_int,
    map_zpow₀, hi, bettiRoot_complex, A.poincare.exp_betti,
    ← A.bettiT_end η p x n, ← A.dual.bettiT_end η p y n]
  exact congrArg Units.val (A.poincare.weil_map η.toRingHom η.comp_algebraMap
    ((A.bettiT η p x).pow_smul n) ((A.dual.bettiT η p y).pow_smul n)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
