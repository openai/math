module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Tensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HS

/-!
# Geometric rings as Hochschild–Serre setups
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

variable (p : ℕ) [Fact p.Prime]

lemma pullback_G :
    IsPullback (Sp.map (cG p)) (Sp.map LaurentPolynomial.C)
      (Sp.map LaurentPolynomial.C) (Sp.map (ck p)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (pushout_G p)

lemma pullback_L :
    IsPullback (Sp.map (cL p)) (Sp.map (CLg p))
      (Sp.map HahnSeries.C) (Sp.map (ck p)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (pushout_L p)

lemma isFrob : HS.IsFrob (ZMod p) (φk p).toRingHom := by
  right
  intro x
  rw [Nat.card_eq_fintype_card, ZMod.card]
  exact (ak p).apply_symm_apply x

lemma setupG : HS.Setup (Sp.map (cG p)) (Sp.map (φG p).toRingHom) := by
  refine .mk (pullback_G p) ?_ (isFrob p) ?_
  · rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (φG_cG p))
  · rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (φG_C p))

lemma setupL : HS.Setup (Sp.map (cL p)) (Sp.map (φL p).toRingHom) := by
  refine .mk (pullback_L p) ?_ (isFrob p) ?_
  · rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (φL_cL p))
  · rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (φL_CLg p))

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
