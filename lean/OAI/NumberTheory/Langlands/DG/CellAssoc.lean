module

public import OAI.NumberTheory.Langlands.DG.ProjectionCell
public import OAI.NumberTheory.Langlands.DG.Shape.ShapeSG

/-!
# Associator and braiding cells
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open Shape

variable {K L M : Shape}

namespace Shape

theorem slice1_assoc (K : Shape) (j : L.Obj) (k : M.Obj) :
    K.inl j ≫ₖ (K ⋄ₖ L).inl k ≫ₖ assoc K L M = K.inl (L := L ⋄ₖ M) (j,k) :=
  Hom.ext (fun _ => rfl) (fun _ => HEq.rfl)

theorem slice2_assoc (i : K.Obj) (L : Shape) (k : M.Obj) :
    L.inr i ≫ₖ (K ⋄ₖ L).inl k ≫ₖ assoc K L M = L.inl k ≫ₖ (L ⋄ₖ M).inr i :=
  Hom.ext (fun _ => rfl) (fun _ => HEq.rfl)

theorem slice3_assoc (i : K.Obj) (j : L.Obj) (M : Shape) :
    M.inr (K := K ⋄ₖ L) (i,j) ≫ₖ assoc K L M = M.inr j ≫ₖ (L ⋄ₖ M).inr i :=
  Hom.ext (fun _ => rfl) (fun _ => HEq.rfl)

open Shape.Hom (comp_act run_push)
open Journey

theorem assoc_push (u : Journey K) (v : Journey L) (w : Journey M) :
    (assoc K L M).push ((u.tensor v).tensor w) = u.tensor (v.tensor w) := by
  refine Journey.ext rfl rfl ?_
  intro _ X
  rw [run_push, run_tensor, tgt_tensor, run_tensor, run_tensor, src_tensor, run_tensor,
    Cord.seq_assoc]
  simp only [← comp_act, slice1_assoc, slice2_assoc, slice3_assoc]

theorem swap_push (u : Journey K) (v : Journey L) :
    (swap K L).push (u.tensor v) = v.tensor u := by
  refine Journey.ext rfl rfl ?_
  intro _ X
  rw [run_push, run_tensor, run_tensor, ← comp_act, ← comp_act, swap_inl, swap_inr]
  exact (v.grid u X).symm

end Shape

abbrev Cell3 (A B C D : DGCat.{0}) := Cord (((A.bar ⋄ₖ B.bar) ⋄ₖ C.bar) ⤇ D)

variable {A B C D E F : DGCat.{0}}

def Cell3.point (a : Cell3 A B C D) (x : A.Obj) (y : B.Obj) (z : C.Obj) : Cord D :=
  a.tip ((x,y),z)

def Cell2.point (b : Cell2 A B D) (x : A.Obj) (y : B.Obj) : Cord D :=
  b.tip (x,y)

variable (m : Bia A B D) (n : Bia D C F) (p : Bia B C E) (q : Bia A E F)

namespace Bia

/-- Two ternary composites; use left-associated shapes throughout. -/
@[instance_reducible]
def lhs : Diag ((A.bar ⋄ₖ B.bar) ⋄ₖ C.bar) F :=
  n.box m C.eta

@[instance_reducible]
def rhs : Diag ((A.bar ⋄ₖ B.bar) ⋄ₖ C.bar) F :=
  (assoc A.bar B.bar C.bar).act (q.box A.eta p)

theorem run_lhs (x : Cord A) (y : Cord B) (z : Cord C) :
    ((x.trip.tensor y.trip).tensor z.trip).run (lhs m n) = n.twin (m.twin x y) z := by
  rw [lhs, run_box, run, Cord.run_trip_eta]

theorem run_rhs (x : Cord A) (y : Cord B) (z : Cord C) :
    ((x.trip.tensor y.trip).tensor z.trip).run (rhs p q) = q.twin x (p.twin y z) := by
  rw [rhs, ← Shape.Hom.run_push, assoc_push, run_box, run, Cord.run_trip_eta]

@[instance_reducible]
def flipBia (m : Bia A B D) : Bia B A D :=
  (swap B.bar A.bar).act m

theorem run_flipBia (x : Cord A) (y : Cord B) :
    (y.trip.tensor x.trip).run m.flipBia = m.twin x y := by
  rw [flipBia, ← Shape.Hom.run_push, swap_push, run]

end Bia

/-- An associator cell. -/
def AssCell (a : Cell3 A B C F) : Prop :=
  a.Links (m.lhs n) (p.rhs q)

/-- A braiding cell. -/
def BrCell (r : Bia B A D) (b : Cell2 A B D) : Prop :=
  b.Links m r.flipBia

namespace AssCell

variable {m n p q} {a : Cell3 A B C F} (h : AssCell m n p q a)
include h

theorem valid : a.Links (m.lhs n) (p.rhs q) := h

theorem link (x y z) :
    (a.point x y z).Links (n.obj (m.obj x y) z) (q.obj x (p.obj y z)) :=
  h.valid.tip _

theorem nat (x : Cord A) (y : Cord B) (z : Cord C) :
    n.twin (m.twin x y) z ≫ₛ a.point x.tgt y.tgt z.tgt =
    a.point x.src y.src z.src ≫ₛ q.twin x (p.twin y z) := by
  rw [← Bia.run_lhs, ← Bia.run_rhs]
  exact h.valid.nat _

theorem square {x x' y y' z z'} {f : Cord A} {g : Cord B} {k : Cord C}
    (u : f.Links x x') (v : g.Links y y') (w : k.Links z z') :
    n.twin (m.twin f g) k ≫ₛ a.point x' y' z' =
    a.point x y z ≫ₛ q.twin f (p.twin g k) := by
  rw [← u.src, ← u.tgt, ← v.src, ← v.tgt, ← w.src, ← w.tgt, h.nat]

end AssCell

namespace BrCell

variable {m} {r : Bia B A D} {b : Cell2 A B D} (h : BrCell m r b)
include h

theorem valid : b.Links m r.flipBia := h

theorem link (x y) : (b.point x y).Links (m.obj x y) (r.obj y x) :=
  h.valid.tip _

theorem nat (x : Cord A) (y : Cord B) :
    m.twin x y ≫ₛ b.point x.tgt y.tgt =
    b.point x.src y.src ≫ₛ r.twin y x := by
  rw [← Bia.run, ← Bia.run_flipBia]
  exact h.valid.nat _

theorem square {x x' y y'} {f : Cord A} {g : Cord B}
    (u : f.Links x x') (v : g.Links y y') :
    m.twin f g ≫ₛ b.point x' y' = b.point x y ≫ₛ r.twin g f := by
  rw [← u.src, ← u.tgt, ← v.src, ← v.tgt, h.nat]

end BrCell

end OAI.NumberTheory.Langlands.DG
