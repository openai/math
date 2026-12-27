module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Hyper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LocallyProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Existence

/-! # Projectivization in families -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory

universe v u v' u'

namespace BSD.Plate.QP
open AlgebraicGeometry Sch

variable {X Y Z : QP ℚ} {π : Y ⟶ X}

/-- Product chart. -/
def Patch (π : Y ⟶ X) (x : X.space.All) (Z : QP ℚ) : Prop :=
  ∃ (T : QP ℚ) (u : T ⟶ X) (v : T.prod Z ⟶ Y),
    IsOpenImmersion u.hom.scheme.left ∧ x ∈ Set.range u.hom.allApp ∧
    PB v (prodFst T Z) π u

open scoped BSD.P6.PathMark.VB

theorem locallyProd_test (h : ∀ x, Patch π x Z) : LocallyProd π Z where
  chart y := by
    obtain ⟨x,hx⟩ := All.surjective_support (X.space.support y)
    obtain ⟨T,u,v,hu,⟨t,rfl⟩,sq⟩ := h x
    exact ⟨_,_,_,hu,(u.hom.range_app_local y).mpr
      ⟨_,(u.hom.support_allApp t).symm.trans hx⟩,sq⟩

theorem smooth_patch (h : ∀ x, ∃ Z, Patch π x Z) : Smooth π.hom.scheme.left := by
  apply GeoOps.target_local _ @Smooth
  intro _ _ _ y
  obtain ⟨x,hx⟩ := All.surjective_support (X.space.support y)
  obtain ⟨Z,T,u,v,hu,⟨t,rfl⟩,sq⟩ := h x
  exact ⟨_,_,_,_,_,hu,(u.hom.range_app_local y).mpr
    ⟨_,(u.hom.support_allApp t).symm.trans hx⟩,sq,inferInstance⟩

end BSD.Plate.QP

namespace BSD.P6.PathMark
open QP

namespace VB
variable {X Y Z T : QP ℚ} {E : VB X} {π : Y ⟶ X} {H : VB Y} {p : E.pull π ⟶ H}

namespace Classifies
variable (P : Classifies E π p)
include P

theorem patch (x : X.space.All) {r} (hr : E.rank x = r) :
    Patch π x (ps ℚ (Fin r)) := by
  obtain ⟨c,hc,⟨e⟩⟩ := E.local_free x hr
  let T := X.chart c
  let u := X.chartι c
  let Z := ps ℚ (Fin r)
  have Q := classifies_prod T (Fin r)
  obtain ⟨v,hv⟩ := P.via Q.line Q.surj (prodFst T Z ≫ u) (e.inv.pull _)
  exact ⟨T,u,v,inferInstance,chart_hit hc,pb_of_pullback
    (fiberSmooth' _ _ (by infer_instance)) (Q.cartesian P e.inv hv).flip⟩

theorem smooth : AlgebraicGeometry.Smooth π.hom.scheme.left :=
  smooth_patch fun x => ⟨_,P.patch x rfl⟩

theorem locallyProd {r} (h : E.Rank r) : LocallyProd π (ps ℚ (Fin r)) :=
  locallyProd_test fun x => P.patch x (h x)

/-- Recognize any trivialized model. -/
theorem product {I : Type} [Finite I] (e : E ≅ free X I) :
    ∃ v : Y ⟶ ps ℚ I, IsIso (QP.prodLift π v) ∧ PsShows (e.inv.pull π ≫ p) v := by
  let Q := ps_classifies I
  obtain ⟨v,w,h⟩ := Q.via P.line P.surj (π ≫ X.toTrivial) (e.hom.pull _)
  have sq := P.cartesian Q (u := X.toTrivial) e.hom (v := v) ⟨w,h⟩
  have sq' := prod_square X (ps ℚ I)
  refine ⟨v,?_,?_⟩
  · convert (inferInstance : IsIso (sq.isoIsPullback _ _ sq').hom) using 1
    exact QP.prod_ext (sq.isoIsPullback_hom_fst _ _ sq').symm
      (sq.isoIsPullback_hom_snd _ _ sq').symm
  · refine (Carries.pre _ _ _).mpr (h.symm ?_)
    exact (pullIso e π).inv_hom_id

end Classifies

theorem exists_proj (E : VB X) : Nonempty (Proj E) := by
  exact proj_exists_impl E

@[instance_reducible]
def proj (E : VB X) : Proj E := Classical.choice (exists_proj E)

end VB

namespace VRep
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {X Y Z W : C ⥤ QP ℚ}
  {E : VRep X} {π : Y ⟶ X} {H : VRep Y} {p : E.pull π ⟶ H}
  {F : VRep Z} {ρ : W ⟶ Z} {L : VRep W} {q : F.pull ρ ⟶ L}

namespace Classifies
variable (P : Classifies E π p)
include P

theorem smooth (i) : AlgebraicGeometry.Smooth (π.app i).hom.scheme.left :=
  (P i).smooth

theorem locallyProd {r} (h : E.Rank r) (i) :
    LocallyProd (π.app i) (ps ℚ (Fin r)) :=
  (P i).locallyProd (h i)

theorem arrow_pb {i j} (f : i ⟶ j) :
    PB (π.app i) (Y.map f) (X.map f) (π.app j) := by
  apply (P i).pb (P j) (E.arrow f) _ (P.smooth j)
  refine ⟨(π.naturality f).symm, ?_⟩
  erw [E.pull_arrow,E.map_move_right]
  exact p.carries f (𝟙 _) _ rfl

theorem pb (Q : Classifies F ρ q) (u : X ⟶ Z) (e : E ≅ F.pull u) {v}
    (hv : Shows F ρ q (π ≫ u) (e.inv.pull π ≫ p) v) (i) :
    PB (π.app i) (v.app i) (u.app i) (ρ.app i) :=
  VB.pb_of_pullback (fiberSmooth' _ _ (Q.smooth _)) (P.cartesian Q u e hv i)

/-- Weaker base change, forgetting compatibility with quotient map. -/
theorem compare (Q : Classifies F ρ q) (u : X ⟶ Z) (e : E ≅ F.pull u) :
    ∃ v : Y ⟶ W, v ≫ ρ = π ≫ u ∧ Nonempty (H ≅ L.pull v) ∧
      ∀ i, PB (π.app i) (v.app i) (u.app i) (ρ.app i) := by
  obtain ⟨v,h⟩ := P.baseChange Q u e
  exact ⟨v,h.base,⟨h.iso (((VRep.surj _).pull _).comp P.surj)⟩,P.pb Q u e h⟩

theorem product {I : Type} [Finite I] (e : E ≅ free X I) :
    ∃ v : Y ⟶ psBase C I,
      (∀ i, IsIso (QP.prodLift (π.app i) (v.app i))) ∧
      PsShows (e.inv.pull π ≫ p) v := by
  obtain ⟨v,h⟩ := ps_lift P.line (((VRep.surj e.inv).pull π).comp P.surj)
  refine ⟨v,fun i => ?_,h⟩
  obtain ⟨w,iso,t⟩ := (P i).product (appIso e i)
  exact t.unique (h i) ▸ iso

theorem section_exists {M : VRep X} (l : M.Rank 1) {a : E ⟶ M} (s : Surj a) :
    ∃ u : X ⟶ Y, u ≫ π = 𝟙 _ ∧ Nonempty (M ≅ H.pull u) := by
  obtain ⟨u,h⟩ := P.lift (𝟙 _) a l s
  exact ⟨u,h.base,⟨h.iso s⟩⟩

end Classifies

end VRep

namespace VRep
open Functor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {X : C ⥤ QP ℚ} (E : VRep X)

/-- The projective bundle. -/
@[instance_reducible]
def P : C ⥤ QP ℚ :=
  Proj.space (fun i => (E.obj i).proj)

def π : E.P ⟶ X :=
  Proj.proj _

@[instance_reducible]
def hyper : VRep E.P :=
  Proj.hyper _

def quot : E.pull E.π ⟶ E.hyper :=
  Proj.tautQuotient _

theorem classifies : Classifies E E.π E.quot :=
  Proj.classifies _

theorem hyper_rank : E.hyper.Rank 1 := E.classifies.line

theorem pre_P (K : D ⥤ C) : (E.pre K).P = K ⋙ E.P := rfl

theorem pre_π (K : D ⥤ C) : (E.pre K).π = whiskerLeft K E.π := rfl

theorem pre_hyper (K : D ⥤ C) : (E.pre K).hyper = E.hyper.pre K := rfl

theorem pre_quot (K : D ⥤ C) : (E.pre K).quot = E.quot.pre K := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep
