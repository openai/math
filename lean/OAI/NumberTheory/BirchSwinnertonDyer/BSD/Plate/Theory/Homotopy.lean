module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalPair

/-!
# Homotopy invariance of cohomological evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {T U V W : Theory C} {k l : ℤ}
  {R S : Type} [CommRing R] [CommRing S]

open Dia

namespace Theory

lemma id_fiber_eval_acyclic (T : Theory C) (D : Dia C) :
    (D.eval T.id.fiber).Acyclic := by
  rw [(T.id.fiberCmp_qi D).acyclic_iff, Hom.eval_id]
  intro z hz
  have hz₂ := ((DG.Hom.Fiber.cycle_iff _).mp hz).2
  exact ⟨(z.2, 0), DG.Hom.Fiber.ext hz₂.symm (by simp)⟩

lemma Hom.fiberSndEval_natural (α : T.Hom U)
    {D E : Dia C} (f : D.Hom E k) (z) :
    α.fiberSndEval D (f.eval α.fiber z) =
      tw k (f.eval U (α.fiberSndEval E z)) :=
  congrArg Prod.snd (α.fiberCmp_natural f z)

namespace Pair

/-- Natural homotopy between pairings of theories. -/
structure Homotopy (p q : T.Pair U V) where
  k (X : C) : T.obj X →+ U.obj X →+ V.obj X
  deg {X : C} {i j x y} :
    (T.obj X).Deg i x → (U.obj X).Deg j y → (V.obj X).Deg (i+j-1) (k X x y)
  homotopy (X x y) :
    p.app X x y - q.app X x y = (V.obj X).d (k X x y) +
      (k X ((T.obj X).d x) y + k X ((T.obj X).odd x) ((U.obj X).d y))
  natural {X Y : C} (f : X ⟶ Y) (x y) :
    V.pull f (k Y x y) = k X (T.pull f x) (U.pull f y)

namespace Homotopy

variable {p q : T.Pair U V} (h : p.Homotopy q)

def pre (F : C' ⥤ C) : (p.pre F).Homotopy (q.pre F) where
  k X := h.k (F.obj X)
  deg dx dy := h.deg dx dy
  homotopy X := h.homotopy (F.obj X)
  natural f := h.natural (F.map f)

/-- Factor the difference through the (acyclic) identity fiber on the output. -/
def lift : T.Pair U V.id.fiber where
  app X := DG.Pair.mk'
    (fun x y => (p.app X x y - q.app X x y, h.k X x y))
    (by intros; apply Prod.ext <;> simp [add_sub_add_comm] <;> rfl)
    (by intros; apply Prod.ext <;> simp [add_sub_add_comm] <;> rfl)
    (fun _ _ _ _ dx dy =>
      (DG.Hom.Fiber.deg_iff (V.obj X).id).mpr
        ⟨((p.app X).deg dx dy).sub ((q.app X).deg dx dy), h.deg dx dy⟩)
    (by
      intro x y
      apply Prod.ext
      · change (V.obj X).d (_ - _) = (_ - _) + (_ - _)
        simp [add_sub_add_comm]
      · exact sub_eq_iff_eq_add'.mpr (h.homotopy X x y))
  natural {X Y} f x y :=
    Prod.ext (show V.pull f (_ - _) = _ - _ by rw [map_sub, p.natural, q.natural])
      (h.natural f x y)

lemma lift_app (X x y) :
    h.lift.app X x y = (p.app X x y - q.app X x y, h.k X x y) := rfl

variable [ProdCat C]

lemma eval_sub (D E : Dia C) (x y) :
    p.eval D E x y - q.eval D E x y =
      V.id.fiberFst.eval (D.tensor E) (h.lift.eval D E x y) := by
  refine eval_ext fun i => ?_
  simp [get_eval]
  rfl

include h in
lemma ev_eq (D E : Dia C) : p.ev D E = q.ev D E := by
  apply DG.Pair.ext
  intro x y
  induction x using DG.H_induction
  induction y using DG.H_induction
  rename_i x hx y hy
  rw [ev_cl, ev_cl, DG.cl_eq, h.eval_sub]
  exact (V.id.fiberFst.eval _).boundary
    (V.id_fiber_eval_acyclic _ ((h.lift.eval D E).cycle hx hy))

def eval (D E : Dia C) :
    D.eval T →+ E.eval U →+ (D.tensor E).eval V :=
  biHom (fun x y => V.id.fiberSndEval (D.tensor E) (h.lift.eval D E x y))
    (by simp) (by simp)

lemma eval_deg (D E : Dia C) {x y}
    (hx : (D.eval T).Deg k x) (hy : (E.eval U).Deg l y) :
    ((D.tensor E).eval V).Deg (k+l-1) (h.eval D E x y) :=
  (V.id.fiberSndEval_deg _ ((h.lift.eval D E).deg hx hy)).cast (by omega)

lemma eval_homotopy (D E : Dia C) (x y) :
    p.eval D E x y - q.eval D E x y =
      ((D.tensor E).eval V).d (h.eval D E x y) +
        (h.eval D E ((D.eval T).d x) y +
         h.eval D E ((D.eval T).odd x) ((E.eval U).d y)) := by
  have r := V.id.d_fiberSndEval (D.tensor E) (h.lift.eval D E x y)
  rw [Hom.eval_id, DG.id_apply, DG.Pair.d_apply, map_add] at r
  exact (h.eval_sub D E x y).trans r

lemma get_eval (D E : Dia C) (x y i) :
    (D.tensor E).get V (h.eval D E x y) i =
      tw ((D.tensor E).deg i) (h.k _
        (T.pull (ProdCat.fst _ _) ((T.obj _).par (E.deg i.2) (D.get T x i.1)))
        (U.pull (ProdCat.snd _ _) (E.get U y i.2))) := by
  rw [eval, biHom_apply, Hom.get_fiberSndEval, Pair.get_eval]
  rfl

lemma eval_natural {D E D' E' : Dia C} (f : D.Hom D' k) (g : E.Hom E' l) (x y) :
    (f.tensorDeg g).eval V (h.eval D' E' x y) =
      tw (k+l) (h.eval D E (f.eval T ((D'.eval T).par l x)) (g.eval U y)) := by
  simp only [eval, biHom_apply]
  rw [← h.lift.eval_tensorDeg, Hom.fiberSndEval_natural, tw_tw]

end Homotopy
end Pair

namespace Hom

/-- Natural homotopy of theory morphisms. -/
structure Homotopy (α β : T.Hom U k) where
  s (X : C) : T.obj X →+ U.obj X
  deg (X) : DG.OfDeg (T.obj X) (U.obj X) (k-1) (s X)
  homotopy (X x) :
    α.app X x - β.app X x = (U.obj X).d (s X x) + tw k (s X ((T.obj X).d x))
  natural {X Y : C} (f : X ⟶ Y) (x) :
    s X (T.pull f x) = U.pull f (s Y x)

namespace Homotopy

variable {α β : T.Hom U k} (h : α.Homotopy β)

def pre (F : C' ⥤ C) : (α.pre F).Homotopy (β.pre F) where
  s X := h.s (F.obj X)
  deg X := h.deg (F.obj X)
  homotopy X := h.homotopy (F.obj X)
  natural f := h.natural (F.map f)

def lift : T.Hom U.id.fiber k where
  app X := (U.id.app X).toFiber (α.app X - β.app X)
    (h.s X) (h.deg X) (h.homotopy X)
  natural {X Y} f x :=
    Prod.ext (show _ - _ = U.pull f (_ - _) by simp [α.natural, β.natural])
      (h.natural f x)

lemma lift_app (X x) :
    h.lift.app X x = (α.app X x - β.app X x, h.s X x) := rfl

lemma eval_sub (D : Dia C) (x) :
    α.eval D x - β.eval D x =
      U.id.fiberFst.eval D (h.lift.eval D x) := by
  refine eval_ext fun i => ?_
  simp [h.lift_app]
  rw [← tw_sub]
  rfl

include h in
lemma ev_eq (D : Dia C) : α.ev D = β.ev D := by
  apply DG.Hom.ext
  intro x
  induction x using DG.H_induction
  rename_i x hx
  rw [ev_cl, ev_cl, DG.cl_eq, h.eval_sub]
  exact (U.id.fiberFst.eval D).boundary
    (U.id_fiber_eval_acyclic D ((h.lift.eval D).cycle hx))

def eval (D : Dia C) : D.eval T →+ D.eval U :=
  (U.id.fiberSndEval D).comp (h.lift.eval D).toAddMonoidHom

lemma get_eval (D : Dia C) (x i) :
    D.get U (h.eval D x) i =
      tw ((k-1)*D.deg i) (h.s (D.X i) (D.get T x i)) := by
  change D.get U (U.id.fiberSndEval D (h.lift.eval D x)) i = _
  rw [get_fiberSndEval, Hom.get_eval, map_tw, lift_app, sub_mul,
    one_mul, tw_sub_apply, tw_comm]
  rfl

lemma eval_deg (D : Dia C) : DG.OfDeg _ _ (k-1) (h.eval D) := by
  intro _ _ hx
  exact (U.id.fiberSndEval_deg D ((h.lift.eval D).deg hx)).cast (by omega)

lemma eval_homotopy (D : Dia C) (x) :
    α.eval D x - β.eval D x =
      (D.eval U).d (h.eval D x) + tw k (h.eval D ((D.eval T).d x)) := by
  have r := U.id.d_fiberSndEval D (h.lift.eval D x)
  rw [eval_id, DG.id_apply, DG.Hom.d_apply, map_tw] at r
  exact (h.eval_sub D x).trans r

lemma eval_natural {D E : Dia C} (f : D.Hom E l) (x) :
    h.eval D (f.eval T x) = tw ((k-1)*l) (f.eval U (h.eval E x)) := by
  refine eval_ext fun i => ?_
  rw [get_eval, Dia.Hom.get_eval, map_tw, tw_pi_apply, Dia.Hom.get_eval,
    Word.map_run, Word.tw_run, Word.tw_run]
  refine (f.deg i).congr fun b hb => ?_
  rw [get_eval, h.natural, map_tw, hb, mul_add, add_comm, tw_add_apply]

end Homotopy
end Hom
end Theory
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
