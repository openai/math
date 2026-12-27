module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI

/-!
# Smooth derived sections as Theory
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

namespace Stage
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (M : Stage X) (N : Stage Y) {f : X → Y}

/-- Canonical comparison to derived global sections. -/
@[instance_reducible]
def dRToRΓ : M.dR.Hom M.deRham.RΓ :=
  M.deRham.η.Γ.comp M.dRToΓ

lemma dRToRΓ_eq (a) : M.dRToRΓ a = M.deRham.η.Γ (M.dRToΓ a) := rfl

lemma dRToRΓ_linear : M.dRToRΓ.Linear ℂ :=
  (M.deRham.η_linear ℂ).Γ.comp M.dRToΓ_linear

lemma dRToRΓ_pull (hf : M.Smooth N f) (a) :
    M.dRToRΓ (M.dRPull N hf a) = (M.deRhamPull N hf).RΓ (N.dRToRΓ a) := by
  rw [dRToRΓ_eq,dRToRΓ_eq,Sheaf.Map.RΓ_η,dRToΓ_pull]

lemma dRToRΓ_bar (a) :
    M.dRToRΓ (M.dRBar a) = M.deRhamBar.RΓ (M.dRToRΓ a) := by
  rw [dRToRΓ_eq,dRToRΓ_eq,Sheaf.Map.RΓ_η,dRToΓ_bar]

lemma dRToRΓ_cup (a b) :
    M.dRToRΓ (a*b) = M.deRhamCup.RΓ (M.dRToRΓ a) (M.dRToRΓ b) := by
  rw [dRToRΓ_eq,dRToRΓ_eq,dRToRΓ_eq,Sheaf.Pair.RΓ_η,dRToΓ_cup]

lemma dRToRΓ_one :
    M.dRToRΓ 1 = M.deRhamUnit.RΓ ((Sheaf.constant X ℂ).η.Γ (Sheaf.unit X ℂ)) := by
  rw [dRToRΓ_eq,Sheaf.Map.RΓ_η,deRhamUnit_Γ_unit]

lemma dRToRΓ_evR (a x) : M.deRham.evR x (M.dRToRΓ a) = M.germ x a.val :=
  M.deRham.evR_η x (M.dRToΓ a)

lemma dRToRΓ_qi : M.dRToRΓ.QI := by
  have := M.paracompactSpace
  have := M.t2
  exact (M.deRham.qi_η.Γ_soft M.deRham_soft M.deRham.flabby_R.soft).comp
    (DG.Hom.qi_of_bijective _ M.dRToΓ_bijective)

lemma deRhamUnit_RΓ_qi : M.deRhamUnit.RΓ.QI := M.deRhamUnit_qi.RΓ

end Stage

/-- Derived sections of smooth de Rham sheaf. -/
abbrev Sm : Theory StageCat := SmF.rTh

namespace Sm

variable {X Y : StageCat}

lemma obj_eq (X) : Sm.obj X = X.stage.deRham.RΓ := rfl

lemma pull_eq (f : X ⟶ Y) :
    Sm.pull f = (X.stage.deRhamPull Y.stage f.smooth).RΓ := rfl

lemma ge (X) : (Sm.obj X).GE 0 := X.stage.deRham_ge.RΓ

abbrev bar : Sm.Hom Sm := SmF.bar.rTh

lemma bar_app (X) : Sm.bar.app X = X.stage.deRhamBar.RΓ := rfl

lemma bar_semilinear : Sm.bar.Semilinear (starRingEnd ℂ) :=
  SmF.bar_semilinear.rTh

lemma bar_involutive : Sm.bar.comp Sm.bar = Sm.id :=
  (SmF.bar.comp_rTh SmF.bar).symm.trans
    ((congrArg (fun u => u.rTh) SmF.bar_involutive).trans SmF.id_rTh)

/-- Constant sheaf to smooth. -/
abbrev unit : ((CS ℂ).pre StageCat.space).Hom Sm :=
  SmF.unit.rTh

lemma unit_app (X) : Sm.unit.app X = X.stage.deRhamUnit.RΓ := rfl

lemma unit_linear : Sm.unit.Linear ℂ :=
  SmF.unit_linear.rTh

lemma unit_bar :
    Sm.bar.comp Sm.unit =
    Sm.unit.comp ((CS.coeff (starRingEnd ℂ).toAddMonoidHom).pre StageCat.space) :=
  without_expected_type SheafFamily.Map.rTh_sq SmF.unit_bar

/-- Global forms to derived sections. -/
abbrev fromGlob : Glob.Hom Sm :=
  SmF.unitToTh.comp SmF.fromGlob

lemma fromGlob_app (X) : Sm.fromGlob.app X = X.stage.dRToRΓ := rfl

lemma fromGlob_linear : Sm.fromGlob.Linear ℂ :=
  fun X => X.stage.dRToRΓ_linear

lemma fromGlob_bar :
    Sm.fromGlob.comp Glob.bar = Sm.bar.comp Sm.fromGlob :=
  Theory.Hom.ext fun X => X.stage.dRToRΓ_bar

lemma fromGlob_one (X) :
    Sm.fromGlob.app X (1 : X.stage.dR) =
      Sm.unit.app X (CS.cnst ℂ (StageCat.space.obj X) (1 : ℂ)) :=
  X.stage.dRToRΓ_one


lemma unit_qi (X) : (Sm.unit.app X).QI :=
  X.stage.deRhamUnit_RΓ_qi

lemma fromGlob_qi (X) : (Sm.fromGlob.app X).QI :=
  X.stage.dRToRΓ_qi

abbrev cup : Sm.Pair Sm Sm := SmF.cup.rTh

lemma cup_app (X) : Sm.cup.app X = X.stage.deRhamCup.RΓ := rfl

lemma cup_bilinear : Sm.cup.Bilinear ℂ := SmF.cup_bilinear.rTh

lemma cup_bar : Sm.cup.CommSq Sm.cup Sm.bar Sm.bar Sm.bar :=
  SmF.cup_bar.rTh

lemma unit_cup :
    ((CS.cup ℂ).pre StageCat.space).CommSq Sm.cup Sm.unit Sm.unit Sm.unit :=
  SmF.unit_cup.rTh

lemma fromGlob_cup :
    Glob.cup.CommSq Sm.cup Sm.fromGlob Sm.fromGlob Sm.fromGlob :=
  fun X => X.stage.dRToRΓ_cup

end Sm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
