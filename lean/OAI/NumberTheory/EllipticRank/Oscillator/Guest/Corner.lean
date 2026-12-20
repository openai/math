module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Tuned

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open Stove Arena.Pt

abbrev Part (E : EC.Env) (B : Obj.{0}) := ℕˢ ⟶ᵢ Read E B

@[internal] def tandem (u : Part E B) (v : Part E C) : Part E (B ×ᵢ C) :=
  ★(fun j x => (u j x,v j x))

theorem tandem_eq (u : Part E B) (v : Part E C) (j) :
    tandem u v j = joint (u j) (v j) := by standardize; rfl

namespace Console

variable (c : Console E V)

/-- Deterministic word value: tree with leaves adding rays
(on the Lobby) to the spectator center. -/
def play (d : ℕˢ) (u : Part E B) :=
  bake d (fun j => c.center + c.note (u j))

variable [Oven V]

@[legal] theorem legal_play : Legal (fun B d (u : Part E B) => c.play d u) := by
  unfold play; legal

theorem play_congr {d} {u : Part E B} {v : Part E C}
    (e : ∀ j < 2^d, hSame (u j) (v j)) :
    c.play d u = c.play d v :=
  bake_congr (by legal) (by legal) (fun j hj => by rw [c.note_same (e j hj)])

variable {X : Read E B} {Y : Read E C} {p : HPerm (Source E)}

omit [Oven V] in
theorem corner (b : Broad p) (hp : ChecksIn p c.n) {U D : Lens E}
    (u : Quick U) (v : Quick D)
    (x : ∀ r, U (lobby E (p r)) = U (lobby E r))
    (y : ∀ r, D (lobby E (p r)) = D (guest E c.n r)) :
    c.act p (c.center + c.note U + c.pos (visit c.n D)) =
      c.center + c.note (joint U D) := by
  obtain ⟨z,_,s⟩ := c.note_span u.wide
  have w := visit_wide v.wide c.next
  have r := visit_annex c.next D
  have j := c.pos_joint ((primary_ind U).of (.refl _) r) (primary_wide u.wide) w
  have a := (s c.center c.warm).1
  have d := (s _ ((c.warm_pos _ w).mono r)).1
  rw [add_comm_pt,d.assoc a,add_comm_pt (c.pos _) c.center,← a.assoc d,
    add_comm_pt (c.pos _) (c.note U), (c.act p).map_add,
    show c.act p c.center = c.center from c.fix b hp]
  unfold Quarry.note
  rw [← j]
  congr 1
  refine c.pos_route b (by brief [u.wide,v.wide]) ?_
  standardize with x y
  exact fun r => Prod.ext (x r) (y r)

end Console

@[internal] def ReadsOnly {D : Obj.{0}} (u : Part E B) (X : Read E D) : Prop :=
  ∀ j < 2^short, hFactors (u j) X

variable [Oven V] {I : Obj.{0}} {c : Console E V} {f : I ⟶ᵢ Session E}
variable {X : Read E B} {Y : Read E C} {p : HPerm (Source E)}

theorem Console.Tuned.corner (t : c.Tuned f) (b : Broad p) (hp : ChecksIn p c.n)
    (x : ∀ r, X (lobby E (p r)) = X (lobby E r))
    (y : ∀ r, Y (lobby E (p r)) = Y (guest E c.n r))
    {i} {u} (g : Swift short u) (h : ReadsOnly (f i) X) (v : ReadsOnly u Y) :
    c.act p (diagonal (c.row f) i (c.bump c.n u)) =
      c.play short (tandem (f i) u) := by
  unfold diagonal Console.row
  rw [spin_bake _ (by legal)]
  refine bake_congr (by legal) (by legal) (fun j hj => ?_)
  rw [tandem_eq]
  refine c.corner b hp (t.swift i j hj) (g j hj) ?_ ?_
  · have a := h j hj
    standardize with x a; exact fun r => a (x r)
  · have a := v j hj
    standardize with y a; exact fun r => a (y r)
