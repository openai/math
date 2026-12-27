module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Glob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamilyConst
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Path

/-!
# Family of de Rham sheaves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function CategoryTheory

namespace Stage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (M : Stage X) (N : Stage Y) {f : X → Y}

lemma deRham_germEval_boundary (x : X) {a} (ha : (M.deRham.stalk x).Cycle a) :
    (M.deRham.stalk x).Boundary (a - M.deRhamUnit x (M.germEval x a)) := by
  obtain ⟨α,hα,rfl⟩ := M.exists_germ a
  obtain ⟨β,hβ,e⟩ := hα.poincare ((M.cycle_germ hα).mp ha)
  rw [M.germEval_germ hα,M.deRhamUnit_germ]
  refine ⟨M.germ x β, ?_⟩
  rw [M.d_germ hβ,e.germ]
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
    (M.pre.germ_add (M.good_one.smul _) hβ.d).symm))

/-- Smooth de Rham complex computes the constant sheaf. -/
lemma deRhamUnit_qi : M.deRhamUnit.QI := by
  intro x
  rw [DG.Hom.qi_iff,DG.Hom.H_injective_iff,DG.Hom.H_surjective_iff]
  constructor
  · intro c _ h
    rw [← M.germEval_unit x c]
    exact (M.germEval x).boundary h
  · intro a ha
    exact ⟨_,(M.germEval x).cycle ha,M.deRham_germEval_boundary x ha⟩

lemma germEval_qi (x : X) : (M.germEval x).QI := by
  have e : (M.germEval x).comp (M.deRhamUnit x) = (DG.single ℂ).id :=
    DG.Hom.ext (M.germEval_unit x)
  apply (M.deRhamUnit_qi x).comp_right_iff.mp
  rw [e]
  exact DG.Hom.qi_id _

lemma deRhamPull_qi (hf : M.Smooth N f) : (M.deRhamPull N hf).QI := by
  intro x
  apply (M.germEval_qi x).comp_left_iff.mp
  convert N.germEval_qi (f x) using 1
  exact DG.Hom.ext (M.germEval_pull N hf x)

end Stage

/-- Sheaf family of smooth de Rham complexes. -/
@[instance_reducible] def SmF : SheafFamily StageCat.space where
  obj X := X.stage.deRham
  pull f := Stage.deRhamPull _ _ f.smooth
  pull_id X x s := by
    change X.stage.deRhamPull X.stage X.stage.smooth_id x (s x) = s x
    rw [Stage.deRhamPull_id]
    rfl
  pull_comp {X Y Z} f g x s := by
    let h := f.smooth.trans g.smooth
    change X.stage.deRhamPull Z.stage h x _ = _
    rw [Stage.deRhamPull_comp]
    rfl

namespace SmF

variable {X Y : StageCat}

instance (X : StageCat) (x : StageCat.space.obj X) : Module ℂ ((SmF.obj X).stalk x) :=
  (inferInstance : Module ℂ (X.stage.deRham.stalk x))

instance : SmF.Linear ℂ where
  obj X := (inferInstance : X.stage.deRham.Linear ℂ)
  pull f := Stage.deRhamPull_linear _ _ f.smooth

lemma obj_eq (X) : SmF.obj X = X.stage.deRham := rfl

lemma pull_eq (f : X ⟶ Y) :
    SmF.pull f = X.stage.deRhamPull Y.stage f.smooth := rfl

lemma ge (X) : (SmF.obj X).GE 0 := X.stage.deRham_ge

lemma pull_qi (f : X ⟶ Y) : (SmF.pull f).QI :=
  X.stage.deRhamPull_qi Y.stage f.smooth

@[instance_reducible] def cup : SmF.Pair SmF SmF where
  app X := X.stage.deRhamCup
  natural f := Stage.deRhamPull_cup _ _ f.smooth

lemma cup_app (X) : SmF.cup.app X = X.stage.deRhamCup := rfl

lemma cup_bilinear : SmF.cup.Bilinear ℂ :=
  fun X => X.stage.deRhamCup_bilinear

@[instance_reducible] def bar : SmF.Hom SmF where
  app X := X.stage.deRhamBar
  natural f x _ := (Stage.deRhamPull_bar _ _ f.smooth x _).symm

lemma bar_app (X) : SmF.bar.app X = X.stage.deRhamBar := rfl

lemma bar_semilinear : SmF.bar.Semilinear (starRingEnd ℂ) :=
  fun X => X.stage.deRhamBar_semilinear

lemma bar_involutive : SmF.bar.comp SmF.bar = SmF.id :=
  SheafFamily.Map.ext fun X => X.stage.deRhamBar_involutive

lemma cup_bar : SmF.cup.CommSq SmF.cup SmF.bar SmF.bar SmF.bar :=
  fun X => X.stage.deRhamBar_cup

@[instance_reducible] def unit : (SheafFamily.constant StageCat.space ℂ).Hom SmF where
  app X := X.stage.deRhamUnit
  natural {X Y} f x s := by
    change X.stage.deRhamUnit x _ = _
    exact congrArg (fun u => u x (s _)) (X.stage.deRhamUnit_pull Y.stage f.smooth).symm

lemma unit_app (X) : SmF.unit.app X = X.stage.deRhamUnit := rfl

lemma unit_linear : SmF.unit.Linear ℂ :=
  fun X => X.stage.deRhamUnit_linear

lemma unit_qi (X) : (SmF.unit.app X).QI :=
  X.stage.deRhamUnit_qi

lemma unit_cup :
    (SheafFamily.mulPair StageCat.space ℂ).CommSq SmF.cup SmF.unit SmF.unit SmF.unit :=
  fun X => X.stage.deRhamUnit_cup

lemma unit_bar :
    SmF.bar.comp SmF.unit = SmF.unit.comp
      (SheafFamily.constantMap (.id StageCat.space) (starRingEnd ℂ).toAddMonoidHom) :=
  SheafFamily.Map.ext fun X => X.stage.deRhamUnit_bar

@[instance_reducible] def fromGlob : Glob.Hom SmF.ΓTh where
  app X := X.stage.dRToΓ
  natural f := Stage.dRToΓ_pull _ _ f.smooth

lemma fromGlob_app (X) : SmF.fromGlob.app X = X.stage.dRToΓ := rfl

lemma fromGlob_linear : SmF.fromGlob.Linear ℂ :=
  fun X => X.stage.dRToΓ_linear

lemma fromGlob_bijective (X) : Bijective (SmF.fromGlob.app X) :=
  X.stage.dRToΓ_bijective

lemma fromGlob_cup :
    Glob.cup.CommSq SmF.cup.ΓTh SmF.fromGlob SmF.fromGlob SmF.fromGlob :=
  fun X => X.stage.dRToΓ_cup

lemma fromGlob_bar :
    SmF.fromGlob.comp Glob.bar = SmF.bar.ΓTh.comp SmF.fromGlob :=
  Theory.Hom.ext fun X => X.stage.dRToΓ_bar

lemma fromGlob_unit (X) :
    SmF.fromGlob.app X (1 : X.stage.dR) =
    SmF.unit.ΓTh.app X (Sheaf.unit _ ℂ) :=
  X.stage.deRhamUnit_Γ_unit.symm

end SmF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
