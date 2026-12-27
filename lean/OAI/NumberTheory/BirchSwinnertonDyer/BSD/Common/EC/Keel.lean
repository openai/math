module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Luff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CupOver

/-!
# The local Kummer pairing

For an elliptic curve and the oriented Betti pairing.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Matrix Matrix P4

variable (E : EC ℚ) (p : Nat.Primes)
  {K : Type} [NontriviallyNormedField K] [LocalFld K]
  (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)

lemma luff_crossZ :
    Coeff.CrossZ p E.cof E.cof (E.luff.castInt ℤ_[p]) :=
  E.luff_act p

lemma luff_cast_transpose (R : Type) [Ring R] :
    (E.luff.castInt R)ᵀ = -E.luff.castInt R := by
  change (E.luff.map (Int.castRingHom R))ᵀ = -(E.luff.map (Int.castRingHom R))
  rw [← transpose_map, E.luff_transpose]
  ext; simp


def keelZ : (E.cof.over p i).toCRep.H1 →ₗ[ℤ_[p]] (E.pts K →+ ℤ_[p]) where
  toFun y :=
    { toFun := fun x ↦ tateZ.inv p i
        (((E.luff_crossZ p).pairAt i).cup (E.kummerCofZ p i x) y)
      map_zero' := by simp
      map_add' := by simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma keelZ_apply (y x) :
    E.keelZ p i y x = tateZ.inv p i
      (((E.luff_crossZ p).pairAt i).cup (E.kummerCofZ p i x) y) := by rfl

lemma keelZ_apply_swap (y x) :
    E.keelZ p i y x = tateZ.inv p i
      (((E.luff_crossZ p).pairAt i).cup y (E.kummerCofZ p i x)) := by
  rw [keelZ_apply, Coeff.CrossZ.cup_pairAt_comm i _ (E.luff_cast_transpose _)]

def keelQ : (E.cof.over p i).V.H1 →ₗ[ℚ_[p]] (E.pts K →+ ℚ_[p]) where
  toFun y :=
    { toFun := fun x ↦ tateQ.inv p i
        (((E.luff_crossZ p).pairQAt i).cup (E.kummerCofQ p i x) y)
      map_zero' := by simp
      map_add' := by simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma keelQ_apply (y x) :
    E.keelQ p i y x = tateQ.inv p i
      (((E.luff_crossZ p).pairQAt i).cup (E.kummerCofQ p i x) y) := by rfl

lemma keelQ_apply_swap (y x) :
    E.keelQ p i y x = tateQ.inv p i
      (((E.luff_crossZ p).pairQAt i).cup y (E.kummerCofQ p i x)) := by
  rw [keelQ_apply, Coeff.CrossZ.cup_pairQAt_comm i _ (E.luff_cast_transpose _)]


lemma keelQ_inc (y x) :
    E.keelQ p i ((E.cof.over p i).inc.H1 y) x =
      (E.keelZ p i y x : ℚ_[p]) := by
  rw [keelZ_apply, keelQ_apply, GS.kummerCofQ_apply, Coeff.CrossZ.cup_pairQAt_inc,
    tateQ.inv_inc]

variable {L : Type} [NontriviallyNormedField L] [LocalFld L]
  [NormedAlgebra K L] [FiniteDimensional K L]
  {i} {j : AlgebraicClosure ℚ →+* AlgebraicClosure L}
  (f : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (e : ∀ x, f (i x) = j x)

lemma keelZ_res (y x) :
    E.keelZ p j (E.cof.overResZ p f e y) (E.extend K L x) =
      Module.finrank K L • E.keelZ p i y x := by
  rw [keelZ_apply, keelZ_apply, ← GS.overResZ_kummerCofZ _ _ f e,
    Coeff.CrossZ.inv_cup_pairAt_res]

lemma keelQ_res (y x) :
    E.keelQ p j (E.cof.overResQ p f e y) (E.extend K L x) =
      Module.finrank K L • E.keelQ p i y x := by
  rw [keelQ_apply, keelQ_apply, ← GS.overResQ_kummerCofQ _ _ f e,
    Coeff.CrossZ.inv_cup_pairQAt_res]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
