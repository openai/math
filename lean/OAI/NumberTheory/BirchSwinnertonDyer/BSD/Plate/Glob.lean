module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Categories
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTheory

/-! # Global smooth forms as a Theory -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

/-- Global smooth de Rham complex theory on manifolds. -/
@[instance_reducible]
def Glob : Theory StageCat where
  obj X := X.stage.dR
  pull f := Stage.dRPull _ _ f.smooth
  pull_id X a := X.stage.dRPull_id a
  pull_comp f g a := (Stage.dRPull_dRPull _ _ _ f.smooth g.smooth a).symm

namespace Glob

variable {X Y : StageCat}

instance : Module ℂ (Glob.obj X) := (inferInstance : Module ℂ X.stage.dR)

instance : Glob.Linear ℂ where
  obj X := (inferInstance : X.stage.dR.Linear ℂ)
  pull f := Stage.dRPull_linear _ _ f.smooth

lemma obj_eq (X) : Glob.obj X = X.stage.dR := rfl

lemma pull_eq (f : X ⟶ Y) :
    Glob.pull f = X.stage.dRPull Y.stage f.smooth := rfl

lemma ge (X) : (Glob.obj X).GE 0 := X.stage.dR_ge

lemma bddAbove (X) : (Glob.obj X).BddAbove := X.stage.dR_bddAbove

def cup : Glob.Pair Glob Glob where
  app X := X.stage.dRCup
  natural f := Stage.dRPull_mul _ _ f.smooth

lemma cup_app (X) : Glob.cup.app X = X.stage.dRCup := rfl

lemma cup_bilinear : Glob.cup.Bilinear ℂ := fun X => X.stage.dRCup_bilinear

def bar : Glob.Hom Glob where
  app X := X.stage.dRBar
  natural f a := (Stage.dRPull_bar _ _ f.smooth a).symm

lemma bar_app (X) : Glob.bar.app X = X.stage.dRBar := rfl

lemma bar_involutive : Glob.bar.comp Glob.bar = Glob.id :=
  Theory.Hom.ext fun X a => X.stage.dRBar_dRBar a

lemma bar_semilinear : Glob.bar.Semilinear (starRingEnd ℂ) :=
  fun X => X.stage.dRBar_semilinear

lemma cup_bar : Glob.cup.CommSq Glob.cup Glob.bar Glob.bar Glob.bar :=
  fun X a b => X.stage.dRBar_mul a b

end Glob
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
