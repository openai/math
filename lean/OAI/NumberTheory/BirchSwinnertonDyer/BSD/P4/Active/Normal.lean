module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit

/-!
# Normalization at the scalar reference
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active
open P2 P3 Log Probe SharedCat
open _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} {A : Finset ℝ} {U : C.R.sat.C}
  {t : Mask.Test C.R A U} {W : WX C} {i : W.α}

variable (t W i) in
lemma paired_one : Paired t W i 1 1 := WW.Matched.one

def unitCap (W : WX C) (U : C.R.sat.C) (i : W.α) :
    (reps _).obj ((C.R.Wmod 0).over U) ≅
      (Filter W U i).obj ((Γ (W.station.X 1)).obj (LegTwist.base W.ref)) :=
  (reps _).mapIso (C.R.gaugeUnit U 0).symm ≪≫
    (Filter W U i).mapIso (W.unitRep (.clear _)).iso.symm

abbrev Flow.Normal (m : Flow t W i) : Prop :=
  (unitCap W U i).hom ≫ (m.move (paired_one t W i)).Γ.app _ _ (match_base t W i) =
    (reps _).map t.nom ≫ (unitCap W U i).hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active
