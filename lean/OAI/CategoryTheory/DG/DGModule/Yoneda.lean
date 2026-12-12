import OAI.CategoryTheory.DG.Chains.Cofibrations
import OAI.CategoryTheory.DG.DGModule.Restriction

/-!
Tensoring a corepresentable module with a complex gives a left adjoint to evaluation.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace DGModule
variable {A B : DG.DGCat} {M N P : DGModule A}

/-- Representable left module. -/
@[implicit_reducible]
def corep (x : A.Obj) : DGModule A where
  C a := A.homComplex x a
  act a b := A.comp x a b
  assoc' := A.assoc'
  unit := fun _ _ => A.comp_id _

variable {x : A.Obj}

def yonedaEval (f : corep x ⟶ M) : M.C x := f.app x (A.unit x)

lemma cycle_yonedaEval (f : corep x ⟶ M) :
    yonedaEval f ∈ (M.C x).cx.cycles 0 :=
  (f.app x).maps_cycles ⟨A.unit_deg, A.unit_closed _⟩

lemma yonedaEval_app (f : corep x ⟶ M) (a) (p : A.homComplex x a) :
    f.app a p = (M.act _ _).e p (yonedaEval f) :=
  (congrArg (f.app a) (A.id_comp p).symm).trans (f.linear p _)

lemma yonedaEval_injective :
    Function.Injective (yonedaEval (M := M) (x := x)) := by
  intro f g h
  exact hom_ext fun a p =>
    (yonedaEval_app f ..).trans ((congrArg _ h).trans (yonedaEval_app g a p).symm)

lemma yonedaEval_comp (f : corep x ⟶ M) (g : M ⟶ N) :
    yonedaEval (f ≫ g) = g.app x (yonedaEval f) := rfl

def fromCorep (m : M.C x) (h : m ∈ (M.C x).cx.cycles 0) : corep x ⟶ M where
  app a := {
    map := (M.act x a).e.flip m
    preservesDegree i _ hp := add_zero i ▸ (M.act x a).deg hp h.1
    comm p := by
      change (M.act x a).e _ m = (M.C a).d ((M.act x a).e p m)
      rw [(M.act x a).deriv, show (M.C x).d m = 0 from h.2, map_zero, add_zero]
      rfl
    }
  linear _ _ := (M.assoc' ..).symm

lemma yonedaEval_fromCorep (m : M.C x) h :
    yonedaEval (fromCorep m h) = m := M.unit _ m

lemma trivialFib_ev {f : M ⟶ N} :
    TrivialFibration f ↔ ∀ a, trivialFib Cochain ((ev a).map f) := by
  unfold TrivialFibration
  exact forall_congr' fun a =>
    (Chains.trivialFib_iff ((ev a).map f)).trans
      (and_congr (Chains.epi_iff _) Iff.rfl) |>.symm

lemma projCof_corep (x : A.Obj) : ProjectivelyCofibrant (corep x) := by
  intro M N p h f
  let q : M.C x ⟶ N.C x := p.app x
  have hq : trivialFib Cochain q := trivialFib_ev.mp h x
  have liftH := (show cof Cochain (initial.to (N.C x)) from Chains.cofibrant _) q hq
  have sq : CommSq (initial.to _) (initial.to _) q (𝟙 _) :=
    ⟨initial.hom_ext ..⟩
  refine ⟨fromCorep (sq.lift (yonedaEval f)) (sq.lift.maps_cycles (cycle_yonedaEval f)), ?_⟩
  apply yonedaEval_injective
  rw [yonedaEval_comp, yonedaEval_fromCorep]
  exact Chains.app_eq (yonedaEval f) sq.fac_right

end DGModule

end

end OAI.CategoryTheory.DG

/-! Tensor by a complex, and free module adjunction. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

namespace DGModule

variable {A : DG.DGCat} {M N P : DGModule A} {X Y Z : Cochain}

private def actLast (M : DGModule A) (X : Cochain) (a b : A.Obj) :
    Pairing (A.homComplex a b) (tensor (M.C a) X) (tensor (M.C b) X) :=
  (product _ _).post ((Tensor.map (Tensor.lift (M.act a b)) (X.id)).comp
    (Tensor.assocIso _ _ _).inv)

private theorem actLast_prod (a b : A.Obj) (f : A.homComplex a b) (m : M.C a) (x : X) :
    (actLast M X a b).e f ((product _ _).e m x) =
      (product _ _).e ((M.act a b).e f m) x := by
  rw [actLast, Pairing.e_post, CochainMap.comp_apply, Tensor.assocIso_symm_prod,
    Tensor.map_prod, Tensor.lift_prod]
  rfl

abbrev tensorChain (M : DGModule A) (X : Cochain) : DGModule A where
  C a := tensor (M.C a) X
  act := actLast M X
  assoc' f g z := by
    induction z using Tensor.ind with
    | ha => simp [*]
    | hp => simp only [actLast_prod, M.assoc']
  unit a z := by
    induction z using Tensor.ind with
    | ha => simp [*]
    | hp => rw [actLast_prod, M.unit a _]

theorem tensorChain_act (a b : A.Obj) (f : A.homComplex a b) (m : M.C a) (x : X) :
    ((M.tensorChain X).act a b).e f ((product _ _).e m x) =
      (product _ _).e ((M.act a b).e f m) x :=
  actLast_prod a b f m x

def tensorChainMap (f : M ⟶ N) (g : X ⟶ Y) :
    M.tensorChain X ⟶ N.tensorChain Y where
  app a := Tensor.map (f.app a) g
  linear p z := by
    induction z using Tensor.ind with
    | ha => simp [*]
    | hp => rw [tensorChain_act, Tensor.map_prod, Tensor.map_prod,
        tensorChain_act, f.linear]

theorem tensorChainMap_id (M : DGModule A) (X : Cochain) :
    tensorChainMap (𝟙 M) (𝟙 X) = 𝟙 _ :=
  Hom.ext (fun _ => Tensor.id)

theorem tensorChainMap_comp (f : M ⟶ N) (f' : N ⟶ P)
    (g : X ⟶ Y) (g' : Y ⟶ Z) :
    tensorChainMap f g ≫ tensorChainMap f' g' =
      tensorChainMap (f ≫ f') (g ≫ g') :=
  Hom.ext (fun _ => Tensor.comp ..)

def tensored : DGModule A ⥤ Cochain ⥤ DGModule A where
  obj M :=
    { obj := M.tensorChain
      map := tensorChainMap (𝟙 M)
      map_id := tensorChainMap_id M
      map_comp := by intros; rw [tensorChainMap_comp, comp_id] }
  map f :=
    { app := fun X => tensorChainMap f (𝟙 X)
      naturality := by intros; simp only [tensorChainMap_comp, id_comp, comp_id] }
  map_id M := NatTrans.ext (funext (tensorChainMap_id M))
  map_comp f g := NatTrans.ext (funext fun X => by
    simp only [NatTrans.comp_app, tensorChainMap_comp, comp_id])

theorem weakEq_tensorChainMap {f : M ⟶ N} {g : X ⟶ Y}
    (hf : WeakEq f) (hg : WeakEq g) : WeakEq (tensorChainMap f g) :=
  fun a => Tensor.quasi (f.app a) g (hf a) hg

/-- Free left dg module at `a`. -/
abbrev free (a : A.Obj) : Cochain ⥤ DGModule A where
  obj X := { tensorChain (corep a) X with C := fun b => tensor (A.homComplex a b) X }
  map g := tensorChainMap (𝟙 (corep a)) g
  map_id := tensorChainMap_id _
  map_comp := by intros; rw [tensorChainMap_comp, comp_id]

theorem free_act (a b c : A.Obj) (f : A.homComplex b c) (m : A.homComplex a b) (x : X) :
    (((free a).obj X).act b c).e f ((product _ _).e m x) =
      (product _ _).e ((A.comp a b c).e f m) x :=
  tensorChain_act (M := corep a) b c f m x

theorem homotopical_free (a : A.Obj) : Homotopical (free a) :=
  fun _ _ _ h => weakEq_tensorChainMap (WeakEq.id _) h

def freeEntry (a : A.Obj) (X : Cochain) :
    BigradedDG.Hom X (tensor (A.homComplex a a) X) where
  map := (product _ _).e (A.units.u a)
  preservesDegree _ _ h := by simpa using (product _ _).deg (A.units.deg a) h
  comm x := by simpa [A.units.d] using ((product _ _).diff (A.units.deg a) x).symm

def freeApply (a : A.Obj) (M : DGModule A) :
    (free a).obj (M.C a) ⟶ M where
  app b := Tensor.lift (M.act a b)
  linear f z := by
    induction z using Tensor.ind with
    | ha => simp [*]
    | hp => rw [free_act, Tensor.lift_prod, Tensor.lift_prod, M.assoc']

def freeUnit (a : A.Obj) : 𝟭 _ ⟶ free a ⋙ ev a where
  app X := freeEntry a X
  naturality _ _ f := CochainMap.eq_of_apply_eq (fun x =>
    (Tensor.map_prod (A.homComplex a a).id f (A.units.u a) x).symm)

def freeCounit (a : A.Obj) : ev a ⋙ free a ⟶ 𝟭 _ where
  app M := freeApply a M
  naturality M N f := by
    change (free a).map (f.app a) ≫ freeApply a N = freeApply a M ≫ f
    apply hom_ext
    intro b z
    change Tensor.lift (N.act a b) (Tensor.map (A.homComplex a b).id (f.app a) z) =
      f.app b (Tensor.lift (M.act a b) z)
    induction z using Tensor.ind with
    | ha => simp [*]
    | hp => rw [Tensor.map_prod, Tensor.lift_prod, Tensor.lift_prod, f.linear]; rfl

/-- The free module adjunction. -/
def freeAdj (a : A.Obj) : free a ⊣ ev a where
  unit := freeUnit a
  counit := freeCounit a
  left_triangle_components X := by
    change (free a).map (freeEntry a X) ≫ freeApply a ((free a).obj X) = 𝟙 _
    apply hom_ext
    intro b z
    change Tensor.lift (((free a).obj X).act a b)
      (Tensor.map (A.homComplex a b).id (freeEntry a X) z) = z
    induction z using Tensor.ind with
    | ha => simp [*]
    | hp f x =>
      rw [Tensor.map_prod, Tensor.lift_prod]
      change (((free a).obj X).act a b).e f ((product _ _).e (A.units.u a) x) = _
      rw [free_act, A.units.before]
  right_triangle_components M := by
    refine CochainMap.eq_of_apply_eq fun x => ?_
    change Tensor.lift (M.act a a) ((product _ _).e (A.units.u a) x) = x
    rw [Tensor.lift_prod, M.unit a x]

end DGModule

end

end OAI.CategoryTheory.DG
