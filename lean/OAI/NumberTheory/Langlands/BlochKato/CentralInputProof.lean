module

import OAI.NumberTheory.Langlands.FRep.ScalarBasic
public import OAI.NumberTheory.Langlands.BlochKato.CentralInput
public import OAI.NumberTheory.Langlands.BlochKato.CentralParamBasic
public import OAI.NumberTheory.Langlands.BlochKato.CentralMultiplicity
public import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.Unitary

/-!
# Artin-twisted multiplicities
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato
open GlobalLanglandsGroup GaloisReciprocity

variable [PeriodRings] [LocalWDData] [GeoAPI]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [Weak K] [LiftAPI K] [SatakeAPI K]
    (H : HilbRep (TimeGroup K)) [CentralMultiplicity H]

theorem centralInput : CentralInput H := by
  constructor
  intro F _ _ e p _ ι X h w τ a
  let R := (centralParam K e ι X).rep.tensor
    ((τ.map ι.toRingHom).comp (ZF.gal K e).toMonoidHom)
  have u : R.UNITARY :=
    (centralParam.unitary K e h w).rep.tensor
      ((a.map _).isContinuous.unitary.comp _ (ZF.gal K e).continuous)
  have wt : τ.dual.HasWeight ι 0 := FRep.hasWeight_of_finite
    (by simpa using a.dual.finite_image isCompact_univ)
  have e' : R.char = (centralParam K e ι (X.tensor τ.dual)).char := by
    ext g
    rw [centralParam.artin K e h a.dual,FRep.char_dual,inv_inv]
    unfold R
    rw [FRep.char_tensor,Pi.mul_apply,FRep.char_comp,FRep.char_map,Param.char_rep]
    rfl
  have w' := w.tensor wt
  rw [add_zero] at w'
  exact CentralMultiplicity.mult (H:=H) e (h.tensor a.dual.geometric) w' R u (.inl e')

end OAI.NumberTheory.Langlands.BlochKato
