module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ev
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

/-!
# Long exact sequence of a diagram cone
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Function

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Dia

variable {D E K L : Dia C} {k l m n : ℤ}
variable {D' E' K' D'' E'' K'' : Dia C}
  {f : D ⟶ᵈ E} {f' : D' ⟶ᵈ E'} {f'' : D'' ⟶ᵈ E''}
  {T U : Theory C}

namespace ConeView

variable (b : ConeView f K) (T : Theory C)

/-- Comparison on cohomology from the fiber to the realization of the diagram cone. -/
@[instance_reducible] def fiberEv :
    (f.eval T).Fiber.H.Hom (K.ev T) :=
  (b.fromFiber T).H

lemma fiberEv_cl (x) (h : (f.eval T).Fiber.Cycle x) :
    b.fiberEv T ((f.eval T).Fiber.cl x h) =
      (K.eval T).cl (b.fromFiber T x) ((b.fromFiber T).cycle h) :=
  DG.Hom.H_cl ..

@[simp] lemma ι_fiberEv (x) :
    b.ι.ev T (b.fiberEv T x) = (f.eval T).fiberFst.H x := by
  induction x using DG.H_induction
  simp [fiberEv_cl]

@[simp] lemma fiberEv_fiberIn (x) :
    b.fiberEv T ((f.eval T).fiberIn.H x) = b.π.ev T x := by
  induction x using DG.H_induction
  simp only [DG.Hom.H_cl, fiberEv_cl, Hom.ev_cl, fromFiber_fiberIn]

lemma fiberEv_bijective : Bijective (b.fiberEv T) :=
  (b.fromFiber T).qi_of_bijective (b.fromFiber_bijective T)

lemma fiberEv_linear (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] [T.Linear R] :
    (b.fiberEv T).Linear R :=
  (b.fromFiber_linear T R).H

lemma les : DG.LES (f.ev T) (b.π.ev T) (b.ι.ev T) :=
  (DG.LES.equiv (f := f.ev T) (g := (f.eval T).fiberIn.H) (h := (f.eval T).fiberFst.H)
    (E.ev T).id (D.ev T).id (b.fiberEv T)
    (fun _ => rfl) (fun x => (b.fiberEv_fiberIn T x).symm) (b.ι_fiberEv T)
    bijective_id bijective_id (b.fiberEv_bijective T)).mp (f.eval T).fiber_les.rotate

include b in
lemma qi_iff : (f.eval T).QI ↔ (K.eval T).Acyclic :=
  (b.les T).bijective_iff.trans DG.acyclic_iff.symm

section

variable (c : ConeView f' K')
    (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f')

lemma fromFiber_square (z) :
    (b.square c x y sq).eval T (c.fromFiber T z) =
      b.fromFiber T ((f'.eval T).fiberMap (f.eval T) (y.eval T) (x.eval T)
        (eval_sq T x y sq) z) := by
  apply (b.toFiber_bijective T).1
  rw [toFiber_square, toFiber_fromFiber, toFiber_fromFiber]

lemma square_fiberEv (z) :
    (b.square c x y sq).ev T (c.fiberEv T z) =
      b.fiberEv T (((f'.eval T).fiberMap (f.eval T) (y.eval T) (x.eval T)
        (eval_sq T x y sq)).H z) := by
  induction z using DG.H_induction
  simp only [fiberEv_cl, DG.Hom.H_cl, Hom.ev_cl, fromFiber_square]

lemma ev_square_bijective
    (hx : Bijective (x.ev T)) (hy : Bijective (y.ev T)) :
    Bijective ((b.square c x y sq).ev T) := by
  apply ((c.fiberEv_bijective T).of_comp_iff _).mp
  have eq : (b.square c x y sq).ev T ∘ c.fiberEv T =
      b.fiberEv T ∘ ((f'.eval T).fiberMap (f.eval T) (y.eval T) (x.eval T)
        (eval_sq T x y sq)).H :=
    funext (b.square_fiberEv T c x y sq)
  rw [eq]
  exact (b.fiberEv_bijective T).comp
    ((f'.eval T).fiberMap_qi (f.eval T) (y.eval T) (x.eval T) (eval_sq T x y sq) hy hx)

end

variable {T}

lemma fromFiber_theory (α : T.Hom U k) (x) :
    α.eval K (b.fromFiber T x) =
      b.fromFiber U ((f.eval T).fiberMap (f.eval U) (α.eval E) (α.eval D)
        (theory_sq α) x) := by
  apply (b.toFiber_bijective U).1
  rw [toFiber_theory, toFiber_fromFiber, toFiber_fromFiber]

lemma theory_fiberEv (α : T.Hom U k) (x) :
    α.ev K (b.fiberEv T x) =
      b.fiberEv U (((f.eval T).fiberMap (f.eval U) (α.eval E) (α.eval D)
        (theory_sq α)).H x) := by
  induction x using DG.H_induction
  simp only [fiberEv_cl, DG.Hom.H_cl, Theory.Hom.ev_cl, fromFiber_theory]

end ConeView

lemma Hom.les (f : D ⟶ᵈ E) (T : Theory C) :
    DG.LES (f.ev T) (f.π.ev T) (f.ι.ev T) :=
  f.view.les T

lemma Hom.qi_iff (f : D ⟶ᵈ E) (T : Theory C) :
    (f.eval T).QI ↔ (f.cone.eval T).Acyclic :=
  f.view.qi_iff T

lemma ev_coneMap_bijective
    (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') (T : Theory C)
    (hx : Bijective (x.ev T)) (hy : Bijective (y.ev T)) :
    Bijective ((coneMap x y sq).ev T) := by
  rw [coneMap_eq]
  exact f.view.ev_square_bijective T f'.view x y sq hx hy

section Pair

variable {X Y X' Y' : C} {u : X ⟶ Y} {u' : X' ⟶ Y'}

lemma fiberEv_pair (u : X ⟶ Y) (T : Theory C) :
    (ofHom u).view.fiberEv T = (T.pull u).Fiber.H.id := by
  have h : (ofHom u).view.fromFiber T = (T.pull u).Fiber.id :=
    fromFiber_pair ..
  change ((ofHom u).view.fromFiber T).H = _
  rw [h]
  exact DG.Hom.H_id _

lemma ev_pairι (u : X ⟶ Y) (T : Theory C) :
    (pairι u).ev T = (T.pull u).fiberFst.H :=
  congrArg DG.Hom.H (eval_pairι ..)

lemma ev_pairπ (u : X ⟶ Y) (T : Theory C) :
    (pairπ u).ev T = (T.pull u).fiberIn.H :=
  congrArg DG.Hom.H (eval_pairπ ..)

lemma ev_pairMap (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') (T : Theory C) :
    (pairMap x y sq).ev T =
      ((T.pull u').fiberMap (T.pull u) (T.pull y) (T.pull x)
        (fun z => by rw [← T.pull_comp, ← T.pull_comp, sq])).H := rfl

lemma ev_mapPairIso (u : X ⟶ Y) (F : C ⥤ C') (T : Theory C') :
    (mapPairIso u F).hom.ev T = (T.pull (F.map u)).Fiber.H.id := by
  unfold Hom.ev
  rw [eval_mapPairIso]
  exact DG.Hom.H_id _

end Pair
end Dia

lemma Theory.Hom.ev_pair {X Y : C} {k : ℤ} {T U : Theory C}
    (α : T.Hom U k) (u : X ⟶ Y) :
    α.ev (Dia.pair u) =
      ((T.pull u).fiberMap (U.pull u) (α.app Y) (α.app X)
        (fun z => (α.natural u z).symm)).H :=
  congrArg DG.Hom.H (α.eval_pair u)

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
