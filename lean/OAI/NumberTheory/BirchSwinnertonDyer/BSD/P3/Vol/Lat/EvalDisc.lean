module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Eval

/-!
# The discrete part of evaluation

For integral actions, evaluation restricts to a functor on
the discrete components. We exhibit the corresponding
`Raw.Frame`, compatible with the coordinate maps on lattices.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

variable {P : Probe.{u}}

section Functor

variable {C : Type*} [Category* C]

/-- An integral-valued functor. -/
def IntegralFunctor (F : C ⥤ Lat P) : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), (F.map f).Integral

variable (F : C ⥤ Lat P) (h : IntegralFunctor F)

/-- Discrete part of an integral-valued functor. -/
@[instance_reducible]
def discFunctor (h : IntegralFunctor F) : C ⥤ P.RAb where
  obj A := (F.obj A).disc
  map f := (F.map f).disc (h f)
  map_id _ := Hom.disc_eq _ (by simp)
  map_comp _ _ := Hom.disc_eq _ (by simp)

instance [Preadditive C] [F.Additive] : (discFunctor F h).Additive where
  map_add := Hom.disc_eq _ (by simp [discFunctor])

theorem discFunctor_map {A B : C} (f : A ⟶ B) :
    (discFunctor F h).map f = (F.map f).disc (h f) := rfl

/-- Inclusion into the archimedean part. -/
def inclNatTrans (h : IntegralFunctor F) :
    discFunctor F h ⟶ (F ⋙ archFunctor P) ⋙ Ban.forget ℝ P where
  app A := (F.obj A).incl
  naturality _ _ _ := Hom.disc_incl _

end Functor

open Log

attribute [-simp] End.one_def End.mul_def

variable [P.Saturated] {R : Type*} [Ring R] {W : Lat P}
    (ρ : R →+* End W) (h : ∀ a, (ρ a).coeHom.Integral)
include h

theorem integral_evalRaw : IntegralFunctor (evalRaw ρ) :=
  fun _ _ _ => integral_evalRaw_map _ _ fun _ _ => h _

theorem integral_evalIncl_of_integral (X : Raw R) (i : X.shape) :
    (evalIncl ρ X i).Integral :=
  (integral_evalIncl ..).mpr fun _ => h _

/-- Discrete part of evaluation. -/
abbrev evalDisc := discFunctor (evalRaw ρ) (integral_evalRaw ρ h)

theorem evalDisc_map {X Y : Raw R} (f : X ⟶ Y) :
    (evalDisc ρ h).map f = ((evalRaw ρ).map f).disc (integral_evalRaw ρ h f) := rfl

/-- The discrete frame. -/
@[instance_reducible]
def discFrame (X : Raw R) : Raw.Frame (discAct ρ h) X where
  obj := ((evalRaw ρ).obj X).disc
  incl i := (evalIncl ρ X i).disc (integral_evalIncl_of_integral ρ h X i)
  proj i := (evalProj ρ X i).disc (integral_evalProj ..)
  incl_proj _ _ := disc_comp_of_eq _ _ (h _) (evalIncl_proj ..)
  total := by
    rw [← cancel_mono ((evalRaw ρ).obj X).incl]
    simp only [Preadditive.sum_comp, Category.assoc, Hom.disc_incl,
      Hom.disc_incl_assoc, ← Preadditive.comp_sum, ← Ban.comp_hom,
      ← Ban.sum_hom, ← comp_arch, ← sum_arch, eval_total]
    simp

theorem discFrame_map {X Y : Raw R} (f : X ⟶ Y) :
    (discFrame ρ h X).map (discFrame ρ h Y) f = (evalDisc ρ h).map f := by
  apply Raw.Frame.entry_ext
  intro i j
  rw [Raw.Frame.incl_map_proj, evalDisc_map]
  change _ = _ ≫ _ ≫ (evalProj ρ Y j).disc _
  rw [← comp_disc]
  exact (disc_comp_of_eq _ _ (h _) (evalIncl_map_proj ..)).symm

theorem discFrame_functor : Raw.Frame.functor (discFrame ρ h) = evalDisc ρ h := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro _ _ f
  simp
  exact discFrame_map ..

/-- Base change compatibility. -/
theorem baseChange_evalDisc {R' : Type*} [Ring R'] (g : R' →+* R) :
    Raw.baseChange g ⋙ evalDisc ρ h = evalDisc (ρ.comp g) (fun _ => h _) := rfl

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
