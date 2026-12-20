module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Console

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

theorem primary_wide {X : Read E B} (x : WideArrow X) :
    WideArrow (primary X) := by brief

theorem visit_wide {X : Read E B} (x : WideArrow X)
    {n} (h : n < Radio.rooms) : WideArrow (visit n X) := by
  have := broad_room h; brief

theorem Quick.wide {X : Lens E} (x : Quick X) : WideArrow X := by
  brief [x.brief]

namespace Quarry
variable (q : Quarry E V)

/-- Positive ray (reading on lobby). -/
def note (X : Read E B) := q.pos (primary X)

/-- Vertical bump: positive ray in room n. -/
def bump (n : ℕˢ) (u : Session E) (j : ℕˢ) := q.pos (visit n (u j))

@[legal] theorem legal_note : Legal (fun B (X : Read E B) => q.note X) := by
  unfold note; legal

@[legal] theorem legal_bump : Legal q.bump := by unfold bump; legal

theorem note_same {X : Read E B} {Y : Read E C} (e : hSame X Y) :
    q.note X = q.note Y := by
  apply Gourd.pos_same
  standardize with e
  exact ⟨fun _ _ h => e.1 h,fun _ _ h => e.2 h⟩

@[simp] theorem note_lens (X : Read E B) : q.note (lens X) = q.note X :=
  q.note_same (lens_same X)

@[simp] theorem note_nil : q.note (nilRead (Feed E)) = 0 := by
  rw [note, show primary (nilRead (Feed E)) = nilRead (Source E) by standardize; rfl]
  exact q.pos_nil

open Stove Arena.Pt

theorem note_sq {X : Read E B} (x : WideArrow X) :
    (q.note X).norm ^ 2 = topS.res (W * hH X) := by
  rw [note,q.pos_sq _ (primary_wide x),primary_h]

theorem note_small {X : Lens E} (x : Quick X) : (q.note X).norm ≤ cQ 938 := by
  rtrop [q.note_sq x.wide,x.short]

variable {n d : ℕˢ} {u : Session E}

theorem bump_small (g : Swift d u) (hn : n < Radio.rooms) {j} (hj : j < 2^d) :
    (q.bump n u j).norm ≤ cQ 938 := by
  have e := q.pos_sq _ (visit_wide (g j hj).wide hn)
  rw [visit_h hn] at e
  unfold bump
  rtrop [(g j hj).short]

theorem bump_warm (g : Swift d u) (hn : n < Radio.rooms) {j} (hj : j < 2^d) :
    q.Warm (annex E) (q.bump n u j) :=
  (q.warm_pos _ (visit_wide (g j hj).wide hn)).mono (visit_annex hn _)

theorem note_span {X : Read E B} (x : WideArrow X) :
    ∃ v, Poles (q.note X) v ∧ ∀ r, q.Warm (annex E) r →
      Split (q.note X) v r ∧ r.pair (q.note X) = 0 :=
  span_pos (primary_ind X) (primary_wide x) (by brief)

theorem bump_update [Oven V] (g : Swift d u) (hn : n < Radio.rooms) (a : d ≤ full)
    {X : Read E B} (x : WideArrow X) {r} (w : q.Warm (annex E) r) :
    update d (q.bump n u) (r + q.note X) = update d (q.bump n u) r + q.note X := by
  obtain ⟨v,_,s⟩ := q.note_span x
  exact update_translate a (by legal) (s _ w).1
    (fun _ hj => (s _ (q.bump_warm g hn hj)).1)

theorem plus_note_small (r : V.Pt) {X : Lens E} (x : Quick X) :
    (r + q.note X).d r ≤ cQ 938 := by
  rw [add_comm_pt]
  have e := d_add_right (q.note X) 0 r
  exact le_trans (by simpa using e) (q.note_small x)
