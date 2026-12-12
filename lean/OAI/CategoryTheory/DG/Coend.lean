import OAI.CategoryTheory.DG.DGModule.Cofibrations
import OAI.CategoryTheory.DG.Grassmann.Colimits
import OAI.CategoryTheory.DG.Grassmann.ModuleActions

/-!
The trace of a DG bimodule is a coend in complexes. This construction preserves colimits.
-/

/-! Ordinary dg coend, or trace, as a chain complex. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open _root_.CategoryTheory.Limits _root_.OAI.CategoryTheory.DG.DGCat Grassmann
variable {A B : DG.DGCat} (M : DGModule (A ⊗ opp.obj A))

namespace CoendDiagram

abbrev shape (A : DG.DGCat) : MultispanShape.{0, 0} where
  L := A.Obj × A.Obj
  R := A.Obj
  fst := Prod.fst
  snd := Prod.snd

abbrev index : MultispanIndex (shape A) Cochain where
  left p := A.homComplex p.1 p.2 ⊗ M.C p
  right a := M.C (a, a)
  fst p := tensorLiftOfPair ((M.row p.1).act p.2 p.1)
  snd p := tensorLiftOfPair ((M.column p.2).act p.1 p.2)

def fork : Multicofork (index M) :=
  colimit.cocone (index M).multispan

def colim : IsColimit (fork M) :=
  colimit.isColimit _

end CoendDiagram

def coend := (CoendDiagram.fork M).pt

namespace coend

/-- Generator inclusion. -/
def leg (a : A.Obj) : M.C (a, a) ⟶ coend M :=
  (CoendDiagram.fork M).π a

end coend

namespace Grassmann

def coendι (a : A.Obj) (m : GrassmannFiber M (a, a)) : Grassmann (coend M) :=
  map (coend.leg M a) m

@[fun_prop] lemma evenLinear_coendι (a : A.Obj) : EvenLinear (coendι M a) := evenLinear_map _

@[simp] lemma transform_coendι (t : Symmetry) (a : A.Obj) (m) :
    transform t (coendι M a m) = coendι M a (transform t m) :=
  transform_map ..

lemma coendι_balance {a b} (x : GrassmannHom A a b) (m : GrassmannFiber M (a, b)) :
    coendι M a (act (M.row a) (op x) m) =
      coendι M b (act (M.column b) x m) := by
  have e := congrArg (fun f => map f (pair x m)) ((CoendDiagram.fork M).condition (a, b))
  exact (map_comp ((CoendDiagram.index M).fst (a, b)) ((CoendDiagram.fork M).π a)
    (pair x m)).symm.trans (e.trans (map_comp ..))

lemma coendι_determining :
    Determining (fun p : Σ a, GrassmannFiber M (a, a) => coendι M p.1 p.2) :=
  Multicofork.determining (CoendDiagram.colim M)

lemma coendι_ext {X : Cochain} {f g : Grassmann (coend M) → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ a m, f (coendι M a m) = g (coendι M a m)) (z) :
    f z = g z :=
  coendι_determining M hf hg (fun _ => h ..) z

end Grassmann

namespace coend

variable {X : Cochain}
  (f : ∀ a, GrassmannFiber M (a, a) → Grassmann X)

def Balanced : Prop :=
  ∀ ⦃a b⦄ (x : GrassmannHom A a b) (m : GrassmannFiber M (a, b)),
    f a (act (M.row a) (op x) m) =
      f b (act (M.column b) x m)

variable (s : ∀ a, EvenLinear (f a)) (h : coend.Balanced M f)
include s h

lemma exists_desc :
    ∃ g : Grassmann (coend M) → Grassmann X, EvenLinear g ∧ ∀ a m, g (coendι M a m) = f a m :=
  Multicofork.exists_desc (CoendDiagram.colim M) f s (by
    rintro ⟨a, b⟩
    exact pair_ext ((s a).comp (evenLinear_map _)) ((s b).comp (evenLinear_map _)) (@h a b))

def desc : Grassmann (coend M) → Grassmann X :=
  (exists_desc M f s h).choose

@[fun_prop] lemma evenLinear_desc : EvenLinear (desc M f s h) :=
  (exists_desc M f s h).choose_spec.1

@[simp] lemma desc_coendι (a) (m) :
    desc M f s h (coendι M a m) = f a m :=
  (exists_desc M f s h).choose_spec.2 a m

variable (t : ∀ a u m, transform u (f a m) = f a (transform u m))

include t

/-- Chain map descending a balanced family. -/
def liftPairing : coend M ⟶ X :=
  form (desc M f s h) (evenLinear_desc ..)
    (fun u => Determining.transform_ext (coendι_determining M) u (evenLinear_desc ..)
        (evenLinear_desc ..)
      (by rintro ⟨a,m⟩; simp only [desc_coendι, transform_coendι, t]))

@[simp] lemma liftPairing_coendι (a) (m) :
    map (liftPairing M f s h t) (coendι M a m) = f a m := by
  unfold liftPairing; rw [map_form, desc_coendι]

end coend

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace coend
variable {A : DG.DGCat} {M N P : DGModule (A ⊗ opp.obj A)}

lemma ext {X : Cochain} {f g : coend M ⟶ X}
    (h : ∀ a m, Grassmann.map f (coendι M a m) = Grassmann.map g (coendι M a m)) :
    f = g :=
  faithful (coendι_ext M (evenLinear_map f) (evenLinear_map g) h)

def map (f : M ⟶ N) : coend M ⟶ coend N :=
  liftPairing M (fun a m => coendι N a (send f (a, a) m))
    (by point_spine_rw)
    (by intro a b x m
        dsimp only
        rw [act_row, act_column, send_act, send_act, ← act_row, ← act_column]
        exact coendι_balance ..)
    (by point_spine_rw [transform_coendι, transform_send])

lemma map_coendι (f : M ⟶ N) (a) (m) :
    Grassmann.map (coend.map f) (coendι M a m) = coendι N a (send f (a, a) m) :=
  liftPairing_coendι ..

lemma leg_map (f : M ⟶ N) (a) :
    leg M a ≫ coend.map f = (ev (A := A ⊗ opp.obj A) (a, a)).map f ≫ leg N a :=
  faithful (fun m => by rw [Grassmann.map_comp, Grassmann.map_comp]; exact map_coendι ..)

lemma map_id (M : DGModule (A ⊗ opp.obj A)) : coend.map (𝟙 M) = 𝟙 _ :=
  coend.ext (by point_spine_rw [map_coendι, send_id, Grassmann.map_id])

lemma map_comp (f : M ⟶ N) (g : N ⟶ P) :
    coend.map (f ≫ g) = coend.map f ≫ coend.map g :=
  coend.ext (by point_spine_rw [Grassmann.map_comp, map_coendι, send_comp])

def functor (A : DG.DGCat) : DGModule (A ⊗ opp.obj A) ⥤ Cochain where
  obj := coend
  map := coend.map
  map_id := coend.map_id
  map_comp := coend.map_comp

end coend

namespace Grassmann

lemma send_colimit_ext {J : Type} [SmallCategory J] {A : DG.DGCat}
    {F : J ⥤ DGModule A} {c : Cocone F} (h : IsColimit c) {p : A.Obj}
    {X : Cochain} {f g : GrassmannFiber c.pt p → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (e : ∀ j m, f (send (c.ι.app j) p m) = g (send (c.ι.app j) p m)) (m) :
    f m = g m := by
  let f' : envelopeFunctor.obj (c.pt.C p) ⟶ envelopeFunctor.obj X := ModuleCat.ofHom hf.linear
  let g' : envelopeFunctor.obj (c.pt.C p) ⟶ envelopeFunctor.obj X := ModuleCat.ofHom hg.linear
  have : f' = g' := (isColimitOfPreserves (ev p ⋙ envelopeFunctor) h).hom_ext (fun j =>
    ModuleCat.hom_ext (LinearMap.ext (e j)))
  exact ConcreteCategory.congr_hom this m

end Grassmann

namespace coend

variable {A : DG.DGCat} {J : Type} [SmallCategory J] {F : J ⥤ DGModule (A ⊗ opp.obj A)}
  {c : Cocone F} (h : IsColimit c)

namespace Colim

variable (s : Cocone (F ⋙ functor A))

def site (a : A.Obj) : Cocone (F ⋙ ev (a, a)) where
  pt := s.pt
  ι := {
    app := fun j => leg _ a ≫ s.ι.app j
    naturality := by
      intro i j f
      change (ev _).map _ ≫ _ = _ ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, ← leg_map, Category.assoc]
      erw [s.w f]
  }

def legMap (a : A.Obj) : c.pt.C (a, a) ⟶ s.pt :=
  (isColimitOfPreserves (ev (A := A ⊗ opp.obj A) (a, a)) h).desc (site s a)

lemma legMap_send (a : A.Obj) (j) (m) :
    Grassmann.map (legMap h s a) (send (c.ι.app j) (a, a) m) =
      Grassmann.map (s.ι.app j) (coendι _ a m) := by
  have e : (ev (a, a)).map (c.ι.app j) ≫ legMap h s a = leg _ a ≫ s.ι.app j :=
    (isColimitOfPreserves (ev (A := A ⊗ opp.obj A) (a, a)) h).fac (site s a) j
  exact (Grassmann.map_comp _ _ m).symm.trans
    ((congrArg (fun f => Grassmann.map f m) e).trans (Grassmann.map_comp ..))

def result : coend c.pt ⟶ s.pt :=
  liftPairing c.pt (fun a => Grassmann.map (legMap h s a)) (fun _ => evenLinear_map _)
    (by
      intro a b x
      refine send_colimit_ext h (by point_spine_rw) (by point_spine_rw) ?_
      intro j m
      dsimp only
      rw [act_row, act_column, ← send_act, ← send_act, legMap_send, legMap_send,
        ← act_row, ← act_column, coendι_balance])
    (fun _ _ _ => transform_map ..)

lemma result_coendι (a) (m) :
    Grassmann.map (result h s) (coendι _ a m) = Grassmann.map (legMap h s a) m :=
  liftPairing_coendι ..

end Colim
open Colim

def preserved : IsColimit ((functor A).mapCocone c) where
  desc := result h
  fac s j := by
    change coend.map _ ≫ result h s = _
    exact coend.ext (by point_spine_rw [Grassmann.map_comp, map_coendι, result_coendι, legMap_send])
  uniq s f hf := by
    change ∀ j, coend.map (c.ι.app j) ≫ f = s.ι.app j at hf
    refine coend.ext (fun a => send_colimit_ext h (by point_spine_rw) (by point_spine_rw) ?_)
    intro j m
    rw [result_coendι, legMap_send, ← hf, Grassmann.map_comp, map_coendι]
    rfl

instance : PreservesColimits (functor A) :=
  ⟨@fun _ _ => ⟨@fun _ => ⟨fun h => ⟨preserved h⟩⟩⟩⟩

end coend

end

end OAI.CategoryTheory.DG

/-! Derived shadow endpoint conventions. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory

variable {A : DG.DGCat} (M : DGModule (A ⊗ opp.obj A))

/-- Derived shadow. -/
def derivedCoend : Cochain := coend ((cofibrantReplacement _).obj M)

namespace derivedCoend

def leg (a : A.Obj) : Morita.CohomologyMap (M.C (a, a)) (derivedCoend M) :=
  (Morita.CohomologyMap.ofMap (coend.leg ((cofibrantReplacement _).obj M) a)).comp
    ((Morita.CohomologyMap.ofMap ((augment.app M).app (a, a))).inv
      ((quasi_iff_total _).mp (weakEq_augment M (a, a))))

lemma leg_aug (a : A.Obj) (x) :
    leg M a (Morita.CohomologyMap.ofMap ((augment.app M).app (a, a)) x) =
      Morita.CohomologyMap.ofMap (coend.leg ((cofibrantReplacement _).obj M) a) x := by
  erw [leg, Morita.CohomologyMap.comp_apply, Morita.CohomologyMap.inv_apply]

end derivedCoend

end

end OAI.CategoryTheory.DG
