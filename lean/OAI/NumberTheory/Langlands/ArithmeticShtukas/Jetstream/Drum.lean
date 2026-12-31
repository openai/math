module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

/-!
# Year motion drum

Pose the earnings test at an episode of the arena.
This file the generic syntax (any reel).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum

open LatticeModifications PIT Supply Cube Filter Coat
open scoped Ac

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}

variable (o : Office M D) (p : Paper M.R)
variable {H : I → Heart}
variable (w : ∀ i, Film (o.lamp i).eye (p.ink i).toMedium (H i))

abbrev stage (x : Atom (M.N i) Grade) :=
  (p.coat i).plate (o.lamp i).eye x.aux x.g

abbrev room (x : Atom (M.N i) Grade) :=
  (w i).v (stage o p x).wire

def cut (P : Plate o.lamp) (x : Atom (M.N i) Grade) : Sb (room o p w x) :=
  (w i).wash _ ((stage o p x).q.pull
    (P.atom i x (Office.file M i (word x))))

def Takes {x y : Atom (M.N i) Grade}
    (e : Ent (M.R i) (M.bench i).A x y)
    (g : Mor (room o p w x) (room o p w y)) :=
  ∃ u : Ent (p.coat i).B _ x y, (p.coat i).Rep e u ∧
    (p.ink i).ok u.arr ∧ (w i).sp u.eval = g

@[instance_reducible]
def gimbal : Gimbal M D (fun i => (H i).C) where
  mask := o.mask
  room := room o p w
  takes := Takes o p w
  high yaw := cut o p w (o.duo.hi yaw)
  low yaw := cut o p w (o.duo.lo yaw)

theorem ok_iff (q : Hop M i n) :
    (gimbal o p w).Ok q ↔
      ∀ base v v' h, (p.ink i).Legal (leg q base (o.mask i) v v' h) := by
  constructor
  · intro a b v v' h
    obtain ⟨g,u,r,k,_⟩ := a b v v' h
    exact ⟨u,r,k⟩
  intro a b v v' h
  obtain ⟨u,r,k⟩ := a b v v' h
  exact ⟨_,u,r,k,rfl⟩

theorem ok_of_legal (q : Hop M i n)
    (h : ∀ v v' (g : Edge v v'), (p.ink i).Legal (q.walk (o.mask i) g.le)) :
    (gimbal o p w).Ok q := by
  rw [ok_iff]
  intro b v v' g
  exact (h v v' g).regrade _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum
