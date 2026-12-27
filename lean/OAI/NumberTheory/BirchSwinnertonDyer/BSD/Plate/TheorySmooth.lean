module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AlgebraicGlass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI

/-!
# Smooth comparison and conjugation

For the reason explained at `Glass`, the strict conjugation law includes
a ghost action on the algebraic theory, from an invisible permutation of
points. We provide a certificate that this action is trivial up to theory
equivalence: resolve again to a theory where it extends, but where it
also acts trivially on an equivalent theory.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter _root_.Topology Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

namespace SheafFamily

variable {C : Type*} [Category* C] {F : C ⥤ TopCat.{0}}
  (A : SheafFamily F) (f : Base F F) (h : ∀ X x, x ⤳ f.app X x)

/-- Action by generization. -/
@[instance_reducible]
def cloak : A.Map f A where
  app X := (A.obj X).cloak _ (h X)
  natural {X Y} u x s := by
    have e := Sheaf.cloak_naturality _ (h Y) _ (h X) (A.pull u) (f.natural_eq u)
    exact ((Sheaf.Map.rebase_eq_iff ..).mp e x s).symm

lemma cloak_ΓTh : (A.cloak f h).ΓTh = A.ΓTh.id :=
  Theory.Hom.app_ext fun X => (A.obj X).cloak_Γ _ _

lemma cloak_comp {B : SheafFamily F} (u : A.Hom B) :
    u.comp (A.cloak f h) = (B.cloak f h).comp u :=
  Map.ext fun X => Sheaf.Map.apply_eq (Sheaf.cloak_comp _ (h X) (u.app X))

lemma cloak_square :
    A.unitTo.rTh.comp (A.cloak f h).rTh =
      (A.derived.cloak f h).rTh.comp A.unitTo.rTh :=
  Map.rTh_sq (A.cloak_comp f h A.unitTo)

lemma cloak_unit :
    (A.cloak f h).rTh.comp A.unitToTh = A.unitToTh :=
  Theory.Hom.ext fun X x => by
    have e := (A.cloak f h).rTh_unitToTh X x
    rw [cloak_ΓTh] at e
    exact e

lemma cloak_witness :
    ∃ (T : Theory C) (i k : A.rTh.Hom T) (j : T.Hom T),
      (∀ X, (i.app X).QI) ∧ (∀ X, (k.app X).QI) ∧
      i.comp (A.cloak f h).rTh = j.comp i ∧ j.comp k = k :=
  ⟨A.derived.rTh, A.unitTo.rTh, A.derived.unitToTh, (A.derived.cloak f h).rTh,
   fun X => (A.obj X).qi_η.RΓ, fun X => (A.obj X).flabby_R.η,
   A.cloak_square f h, A.derived.cloak_unit f h⟩

end SheafFamily

variable {R S : Type} [CommRing R] [CommRing S]

namespace Alg

variable (R)

@[instance_reducible]
def ghost : SheafFamily.Base (View.alg (R := R)).top View.alg.top where
  app X := X.ghost
  natural u x := (QP.ghost_naturality u x).symm

/-- Ghost action, invisible on sections but permuting Godement slots. -/
@[instance_reducible]
def J : (Alg R).Hom (Alg R) :=
  (View.alg.ordinary.cloak (ghost R) (fun X => X.ghost_spec)).rTh

lemma J_app (X) :
    (J R).app X = (X.glass ((Boundary.none X).forms .alg)).RΓ := rfl

/-- Hence after descent into any category inverting objectwise
quasi-isomorphisms, the ghost acts by identity. -/
lemma J_witness :
    ∃ (T : Theory (QP R)) (i k : (Alg R).Hom T) (j : T.Hom T),
      (∀ X, (i.app X).QI) ∧ (∀ X, (k.app X).QI) ∧
      i.comp (J R) = j.comp i ∧ j.comp k = k :=
  View.alg.ordinary.cloak_witness (ghost R) (fun X => X.ghost_spec)

end Alg

namespace HolDR

abbrev stage := QP.toScene (.id ℂ) ⋙ SceneCat.forget

abbrev smoothBase : SheafFamily.Base (SheafFamily.thenF stage StageCat.space)
    View.analytic.top :=
  SheafFamily.Base.id View.analytic.top

/-- Passage to smooth forms. -/
@[instance_reducible]
def smooth : View.analytic.ordinary.Map smoothBase (SmF.pre stage) where
  app X := X.holSmooth (.id ℂ)
  natural f x s := Sheaf.Map.apply_eq (QP.holSmooth_naturality (.id ℂ) f) x (s _)

lemma smooth_app (X) : smooth.app X = X.holSmooth (.id ℂ) := rfl

lemma smooth_linear : smooth.Linear ℂ :=
  fun X => X.holSmooth_linear (.id ℂ)

lemma cup_smooth :
    View.analytic.ordinaryCup.CommSq (SmF.cup.pre stage) smooth smooth smooth :=
  fun X => X.holSmooth_mul (.id ℂ)

/-- Comparison to smooth forms, derived. -/
@[instance_reducible]
def toSmooth : HolDR.Hom (Sm.pre stage) :=
  smooth.rTh

lemma toSmooth_app (X) :
    toSmooth.app X = (X.holSmooth (.id ℂ)).RΓ := rfl

lemma toSmooth_linear : toSmooth.Linear ℂ :=
  smooth_linear.rTh

lemma cup_toSmooth :
    cup.CommSq (Sm.cup.pre stage) toSmooth toSmooth toSmooth :=
  cup_smooth.rTh

lemma toSmooth_one (X) :
    toSmooth.app X (one X) =
      Sm.fromGlob.app (stage.obj X) (1 : (X.scene (.id ℂ)).dR) :=
  ((X.holSmooth (.id ℂ)).RΓ_η _).trans (congrArg _ (Sheaf.Γ.ext (X.holSmooth_one (.id ℂ))))

end HolDR

namespace Alg

variable (r : R →+* ℂ)

/-- Target functor, via base change for strict compatibility. -/
abbrev stage := QP.toSceneBase r ⋙ SceneCat.forget

/-- Comparison from algebraic to smooth. -/
@[instance_reducible]
def toSmooth : (Alg R).Hom (Sm.pre (stage r)) :=
  ((HolDR.toSmooth.comp toHol).pre (QP.baseChange r)).comp (bc r)

lemma toSmooth_semilinear : (toSmooth r).Semilinear r :=
  ((HolDR.toSmooth_linear.comp toHol_linear).pre (QP.baseChange r)).comp (bc_semilinear r)

lemma cup_toSmooth :
    (cup R).CommSq (Sm.cup.pre (stage r)) (toSmooth r) (toSmooth r) (toSmooth r) :=
  (cup_bc r).trans ((cup_toHol.trans HolDR.cup_toSmooth).pre (QP.baseChange r))

lemma toSmooth_one (X) :
    (toSmooth r).app X (one X) = Sm.fromGlob.app ((stage r).obj X)
      (1 : ((stage r).obj X).stage.dR) :=
  (congrArg ((HolDR.toSmooth.comp toHol).app (X.bc r)) (bc_one r X)).trans
    ((congrArg (HolDR.toSmooth.app _) (toHol_one (X.bc r))).trans (HolDR.toSmooth_one _))

lemma toSmooth_comp (a : R →+* S) (s : S →+* ℂ) :
    toSmooth (s.comp a) = ((toSmooth s).pre (QP.baseChange a)).comp (bc a) :=
  Theory.Hom.ext fun X x => congrArg
    ((HolDR.toSmooth.comp toHol).app (X.bc (s.comp a)))
    (congrArg (fun f => f.app X x) (bc_comp a s))

lemma toSmooth_id :
    toSmooth (.id ℂ) = HolDR.toSmooth.comp toHol :=
  Theory.Hom.ext fun X x =>
    congrArg ((HolDR.toSmooth.comp toHol).app (X.bc (.id ℂ)))
      (congrArg (fun f => f.app X x) bc_id)

lemma toSmooth_id_app (X) :
    (toSmooth (.id ℂ)).app X = (X.algSmooth (.id ℂ)).RΓ := by
  rw [toSmooth_id]
  exact (Sheaf.Map.RΓ_comp ..).symm

lemma toSmooth_sec (X : QP ℂ) (α) (h) :
    (toSmooth (.id ℂ)).app X
      (((Boundary.none X).forms .alg).η.Γ ((Boundary.none X).sec .alg α h)) =
      Sm.fromGlob.app ((stage (.id ℂ)).obj X)
        ⟨X.slice (.id ℂ) α, fun x => (h ⟨_,x⟩).good_slice_alg⟩ := by
  rw [toSmooth_id_app]
  exact ((X.algSmooth (.id ℂ)).RΓ_η _).trans (congrArg _ (X.algSmooth_sec (.id ℂ) α h))

open scoped ComplexConjugate

variable {r} {s : R →+* ℂ}

lemma stage_obj_stage (r : R →+* ℂ) (X) :
    ((stage r).obj X).stage = (X.scene r).toStage :=
  congrArg Scene.toStage (@Sch.scene_bc _ _ X.space _ _ _ _ _ r (.id ℂ)
    (X.bc r).smooth (X.bc r).separated (X.bc r).qc)

/-- Geometric conjugation on stages as a natural transformation. -/
@[instance_reducible]
def stageConj (h : (conj).comp r = s) : stage r ⟶ stage s where
  app X := ⟨X.space.map conj h, by
    rw [stage_obj_stage,stage_obj_stage]
    exact (X.space.hol_map_conj h).smooth⟩
  naturality X Y u := StageCat.ext fun x => (u.hom.naturality conj h x).symm

lemma stageConj_pt (h : (conj).comp r = s) (X) (x) :
    (stageConj h).app X x = (QP.ptConj h).hom.app X x := rfl

private lemma square
    {X : QP R} {W V : Type} [TopologicalSpace W] [TopologicalSpace V]
    {M : Stage W} {N : Stage V}
    {p : CMap W X.space.All} {q : CMap V X.space.All}
    {g : ((Boundary.none X).forms .alg).Map p M.deRham}
    {u : ((Boundary.none X).forms .alg).Map q N.deRham}
    (hg : Boundary.Fits g) (hu : Boundary.Fits u)
    {i : W → V} (hi : M.Smooth N i) (e : X.ghost.comp p = q.comp hi.cmap) :
    (M.deRhamPull N hi).RΓ.comp u.RΓ =
      (M.deRhamBar.RΓ.comp g.RΓ).comp (X.glass _).RΓ := by
  have t := congrArg Sheaf.Map.RΓ (hg.conj_eq hu hi e)
  rw [Sheaf.Map.RΓ_rebase, Sheaf.Map.RΓ_comp, Sheaf.Map.RΓ_comp, Sheaf.Map.RΓ_comp] at t
  exact t.symm

lemma toSmooth_app (r : R →+* ℂ) (X) :
    (toSmooth r).app X =
      (((X.bc r).algSmooth (.id ℂ)).comp ((Boundary.none X).formsBC r)).RΓ :=
  (congrArg (fun g => DG.Hom.comp g ((bc r).app X))
    (Sheaf.Map.RΓ_comp ((X.bc r).holSmooth (.id ℂ))
      ((Boundary.none (X.bc r)).formsHol (.id ℂ))).symm).trans
    (Sheaf.Map.RΓ_comp ((X.bc r).algSmooth (.id ℂ)) ((Boundary.none X).formsBC r)).symm

lemma toSmooth_conj (h : (conj).comp r = s) :
    (Sm.nat (stageConj h)).comp (toSmooth s) =
      ((Sm.bar.pre (stage r)).comp (toSmooth r)).comp (J R) := by
  apply Theory.Hom.app_ext
  intro X
  rw [Theory.Hom.comp_app, Theory.Hom.comp_app, Theory.Hom.comp_app,
    toSmooth_app, toSmooth_app]
  exact square
    (((X.bc r).fits_algSmooth (.id ℂ)).bc r)
    (((X.bc s).fits_algSmooth (.id ℂ)).bc s)
    ((stageConj h).app X).smooth
    (CMap.ext (X.ghost_fiber h))

end Alg
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
