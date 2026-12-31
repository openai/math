module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Loom
public import OAI.NumberTheory.Langlands.EN.Canvas
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EN.Erase

/-!
# Carrying a tensor factor through an erasure program

`Has p x y`: x is a product with y on the chosen piece p.
`Shuttle`: choose pieces in all slots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K}

def Has (p : Piece A B) (x : State G A) (y : State G B) : Prop :=
  ∃ z, push p.coord x = y ⊗ₑ z

/-- Elementary heat identities used for the wiring. -/
class HeatLaws (G : Geo K) : Prop where
  dist {A B : Lab K} (p : Piece A B) (x y : State G A) (t : ℝ) :
    dist (heat p x t) (heat p y t) ≤ dist x y
  push {A B C D : Lab K} (p : Piece A B) (q : Piece C D)
    (f : Gate A C) (e : Gate B D) (h : ∀ a, q (f a) = e (p a))
    (x : State G A) (t : ℝ) :
    push f (heat p x t) = heat q (push f x) t
  tens {A B C D : Lab K} (p : Piece A B) (q : Piece C D)
    (x : State G A) (y : State G C) (t : ℝ) :
    heat (p.prod q) (x ⊗ₑ y) t = heat p x t ⊗ₑ heat q y t

lemma has_tile {p : Piece A B} {x : State G A} {y : State G B}
    (z : State G p.rest) (h : tile id x = tile p y * tile p.compl z) :
    Has p x y := by
  refine ⟨z, ?_⟩
  rw [push_eq_iff, ← tile_id_eq, tile_push]
  exact h

lemma has_all {x y : State G A} :
    Has (.all A) x y ↔ x = y := by
  change (∃ z : State G K.unit, push (Gate.prodUnit A).symm x = y ⊗ₑ z) ↔ _
  constructor
  · rintro ⟨z,h⟩
    rw [Subsingleton.elim z 0, ← push_prodUnit_symm] at h
    exact push_injective _ h
  · rintro rfl
    exact ⟨0, push_prodUnit_symm _⟩

lemma has_empty (x : State G A) :
    Has (.empty A) x 0 :=
  ⟨x,push_unitProd_symm _⟩

namespace Has

variable {p : Piece A B} {x x' : State G A} {y y' : State G B}

lemma dist_le (h : Has p x y) (h' : Has p x' y') : dist y y' ≤ dist x x' := by
  obtain ⟨z,h⟩ := h
  obtain ⟨z',h'⟩ := h'
  rw [← dist_push p.coord x, h, h']
  exact dist_left_le_dist_tens ..

lemma tens {q : Piece C D} {u : State G C} {v : State G D}
    (h : Has p x y) (g : Has q u v) :
    Has (p.prod q) (x ⊗ₑ u) (y ⊗ₑ v) := by
  obtain ⟨z,h⟩ := h
  obtain ⟨w,g⟩ := g
  exact ⟨z ⊗ₑ w, by simp [Piece.prod, push_trans, push_prod, h, g, push_shuffle]⟩

lemma push {q : Piece C D} (h : Has p x y)
    (f : Gate A C) (g : Gate B D) (e : Gate p.rest q.rest)
    (law : ∀ a, q.coord (f a) = (g.prod e) (p.coord a)) :
    Has q (push f x) (push g y) := by
  have H : f.trans q.coord = p.coord.trans (g.prod e) := Gate.ext law
  obtain ⟨z,h⟩ := h
  exact ⟨_, by rw [← push_trans, H, push_trans, h, push_prod]⟩

lemma warm (h : Has p x y) (t : ℝ) : Has p (warm x t) (warm y t) := by
  obtain ⟨z,h⟩ := h
  exact ⟨_, by rw [push_warm, h, warm_tens]⟩

lemma heat [HeatLaws G] {F : Lab K} (h : Has p x y)
    (u : Piece A C) (v : Piece B D)
    (r : Piece p.rest F) (e : Gate C (D.prod F))
    (law : ∀ a, (v.prod r) (p.coord a) = e (u a)) (t : ℝ) :
    Has p (heat u x t) (heat v y t) := by
  obtain ⟨z,h⟩ := h
  exact ⟨_, by rw [HeatLaws.push u _ p.coord e law, h, HeatLaws.tens]⟩

end Has

lemma Has.erase [Split G] {p : Piece A C} {q : Piece B D}
    {x : State G (A.prod B)} {y : State G (C.prod D)} (h : Has (p.prod q) x y) :
    Has p (erase x) (erase y) := by
  obtain ⟨z,h⟩ := h
  have H : p.coord.prod q.coord =
      (p.prod q).coord.trans (.shuffle C D p.rest q.rest) := Gate.ext fun _ => rfl
  refine ⟨EN.erase (A := p.rest) (B := q.rest) z, ?_⟩
  erw [← erase_push p.coord q.coord, H, push_trans, h]
  exact erase_shuffle _ _

structure Shuttle (L L' : Loom K) where
  a : Piece L.A L'.A
  n : Piece L.N L'.N
  m : Piece L.M L'.M
  u : Piece L.U L'.U
  v : Piece L.V L'.V

variable {L L' : Loom K}

namespace Shuttle
variable (w : Shuttle L L')

def extra : Piece L.extra L'.extra := w.u.prod w.v

def msg : Piece L.msg L'.msg := w.m.prod w.extra

def reg : Piece L.reg L'.reg := (w.a.prod w.n).prod w.msg

def side : Loom K := ⟨w.a.rest, w.n.rest, w.m.rest, w.u.rest, w.v.rest⟩

variable {x : State G L.reg} {y : State G L'.reg}

lemma finish [Split G] (h : Has w.reg x y) :
    Has w.m (L.finish x) (L'.finish y) := by
  let q : Piece L.m.rest L'.m.rest := w.extra.prod (w.a.prod w.n)
  apply Has.erase (q := q)
  exact h.push _ _ w.side.m.coord (fun _ => rfl)

variable [HeatLaws G]

lemma step (h : Has w.reg x y) (s : Loom.Step) (t : ℝ) :
    Has w.reg (L.step s t x) (L'.step s t y) := by
  cases s with
  | cat => exact h.heat L.a L'.a w.side.a w.a.coord (fun _ => rfl) t
  | one => exact h.heat L.u L'.u w.side.u w.u.coord (fun _ => rfl) t
  | two => exact h.heat L.v L'.v w.side.v w.v.coord (fun _ => rfl) t
  | wash =>
    exact (h.heat L.n.compl L'.n.compl w.side.n.compl
      (w.a.prod w.msg).coord (fun _ => rfl) t).warm (-t)

lemma run [Split G] (h : Has w.reg x y) (ss : List Loom.Step) (t : ℝ) :
    Has w.m (L.run ss t x) (L'.run ss t y) := by
  induction ss generalizing x y with
  | nil => exact w.finish h
  | cons s _ ih => exact ih (w.step h s t)

lemma read [Split G] (h : Has w.reg x y) (T : ℝ) :
    Has w.m (L.read T x) (L'.read T y) := w.run h _ _

end Shuttle

namespace Loom
variable (L : Loom K) [HeatLaws G]

lemma dist_step (s : Step) (t : ℝ) (x y : State G L.reg) :
    dist (L.step s t x) (L.step s t y) ≤ dist x y := by
  cases s
  case wash => rw [step, step, dist_warm]; exact HeatLaws.dist ..
  all_goals exact HeatLaws.dist ..

variable [Split G]

lemma dist_run (ss : List Step) (t : ℝ) (x y : State G L.reg) :
    dist (L.run ss t x) (L.run ss t y) ≤ dist x y := by
  induction ss generalizing x y with
  | nil => simpa [run, finish] using dist_erase (push L.m.coord x) (push L.m.coord y)
  | cons s _ ih => exact (ih ..).trans (L.dist_step s t x y)

lemma dist_read (T : ℝ) (x y : State G L.reg) :
    dist (L.read T x) (L.read T y) ≤ dist x y :=
  dist_run ..

end Loom
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
