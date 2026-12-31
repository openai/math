module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.List

/-!
# Finite base graphs for Shrink, partial walks and bounded local views
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

abbrev Copies (k : ℕ) := Fin k → ZMod 2

/-- Each vertex has `d` outgoing slots and `d` incoming slots. The rotation, a
permutation, mates outgoing slots to incoming ones. A base additionally has a
`k`-bit mask for each arc (for a lift with `2^k` copies), and a vertex marking
(e.g. “heavy”). -/
structure Base (d k : ℕ) where
  V : Type
  [fintype : Fintype V]
  rot : Equiv.Perm (V × Fin d)
  mask : V × Fin d → Copies k
  mark : V → Bool

attribute [instance] Base.fintype

theorem card_copies (k : ℕ) : Fintype.card (Copies k) = 2 ^ k := by
  simp [Copies, ZMod.card]

variable {d k : ℕ}

namespace Base
variable (G : Base d k)

abbrev Arc := G.V × Fin d
abbrev Old := G.V × Copies k
abbrev OldArc := G.Old × Fin d

def base (p : G.OldArc) : G.Arc := (p.1.1, p.2)

def copy (p : G.Arc) (c : Copies k) : G.OldArc := ((p.1, c), p.2)

@[simp] theorem base_copy (p : G.Arc) (c : Copies k) : G.base (G.copy p c) = p := rfl
@[simp] theorem copy_fst_snd (p : G.Arc) (c : Copies k) : (G.copy p c).1.2 = c := rfl
@[simp] theorem copy_base (p : G.OldArc) : G.copy (G.base p) p.1.2 = p := rfl

/-- Lift the rotation to the old sites, translating copy indices by the mask
of the outgoing arc. -/
def oldRot : Equiv.Perm G.OldArc where
  toFun p := G.copy (G.rot (G.base p)) (p.1.2 + G.mask (G.base p))
  invFun q :=
    let p := G.rot.symm (G.base q)
    G.copy p (q.1.2 - G.mask p)
  left_inv p := by simp
  right_inv q := by simp

theorem oldRot_copy (p : G.Arc) (c : Copies k) :
    G.oldRot (G.copy p c) = G.copy (G.rot p) (c + G.mask p) := rfl

@[simp] theorem base_oldRot (p : G.OldArc) :
    G.base (G.oldRot p) = G.rot (G.base p) := rfl

@[simp] theorem base_oldRot_symm (p : G.OldArc) :
    G.base (G.oldRot.symm p) = G.rot.symm (G.base p) := rfl

theorem oldRot_fst_snd (p : G.OldArc) :
    (G.oldRot p).1.2 = p.1.2 + G.mask (G.base p) := rfl

/-! ### Partial walks

A letter names *both* the departure and arrival slots, so that a word is
invertible. Thus we can route objects and query fibers with finite-radius
views, even in the presence of cycles or loops; no vertex names or equality
tests between vertices are needed. -/

/-- False is outgoing; indices refer to slots at start and end respectively. -/
abbrev Letter (d : ℕ) := Bool × Fin d × Fin d

abbrev Walk (d : ℕ) := List (Letter d)

/-- Bounded-length walks as a finite type. -/
@[ext]
structure Trail (d r : ℕ) where
  word : Walk d
  bound : word.length ≤ r
deriving DecidableEq

theorem finite_trail (r : ℕ) : Finite (Trail d r) := by
  let := (List.finite_length_le (Letter d) r).fintype
  exact Finite.of_injective
    (fun w => (⟨w.word, w.bound⟩ : {w : List (Letter d) | w.length ≤ r}))
    (fun _ _ h => Trail.ext (congrArg Subtype.val h))

instance (r : ℕ) : Fintype (Trail d r) :=
  letI := finite_trail (d := d) r
  Fintype.ofFinite _

def reverseLetter (i : Letter d) : Letter d := (!i.1, i.2.2, i.2.1)

def rev (w : Walk d) : Walk d := w.reverse.map reverseLetter

@[simp] theorem length_rev (w : Walk d) : (rev w).length = w.length := by
  simp [rev]

@[simp] theorem rev_rev (w : Walk d) : rev (rev w) = w := by
  have : @reverseLetter d ∘ reverseLetter = id := by
    funext i; simp [reverseLetter]
  simp [rev, ← List.map_reverse, this]

def across (b : Bool) : Equiv.Perm G.Arc :=
  if b then G.rot.symm else G.rot

def step (i : Letter d) (v : G.V) : Option G.V :=
  let dst := G.across i.1 (v, i.2.1)
  if dst.2 = i.2.2 then some dst.1 else none

theorem step_eq_some (i : Letter d) (u v : G.V) :
    G.step i u = some v ↔ G.across i.1 (u, i.2.1) = (v, i.2.2) := by
  unfold step
  rcases G.across i.1 (u, i.2.1) with ⟨a, b⟩
  simp [and_comm]

def follow : Walk d → G.V → Option G.V
  | [], v => some v
  | i :: w, v => (G.step i v).bind (follow w)

@[simp] theorem follow_nil (v : G.V) : G.follow [] v = some v := rfl

theorem follow_cons (i : Letter d) (w : Walk d) (v : G.V) :
    G.follow (i :: w) v = (G.step i v).bind (G.follow w) := rfl

@[simp] theorem follow_singleton (i : Letter d) (v : G.V) :
    G.follow [i] v = G.step i v := by
  rw [follow_cons]
  cases G.step i v <;> rfl

theorem follow_append (p q : Walk d) (v : G.V) :
    G.follow (p ++ q) v = (G.follow p v).bind (G.follow q) := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih =>
    rw [List.cons_append, follow_cons, follow_cons]
    cases G.step i v with
    | none => rfl
    | some u => exact ih u

theorem step_reverseLetter (i : Letter d) (u v : G.V) :
    G.step (reverseLetter i) v = some u ↔ G.step i u = some v := by
  rw [step_eq_some, step_eq_some]
  rcases i with ⟨_ | _, j, k⟩
  · exact G.rot.symm_apply_eq.trans eq_comm
  · exact G.rot.symm.symm_apply_eq.trans eq_comm

theorem follow_rev (w : Walk d) (u v : G.V) :
    G.follow (rev w) v = some u ↔ G.follow w u = some v := by
  induction w generalizing u with
  | nil => simp [rev, eq_comm]
  | cons i w ih =>
    have : rev (i :: w) = rev w ++ [reverseLetter i] := by simp [rev]
    rw [follow_cons]
    simp_rw [this, follow_append, Option.bind_eq_some_iff,
      follow_singleton, step_reverseLetter, ih]
    simp [and_comm]

/-! ### Views -/

abbrev Label (d k : ℕ) := Bool × (Fin d → Copies k)

def label (v : G.V) : Label d k := (G.mark v, fun i => G.mask (v, i))

/-- `G.view r v` is a finite record rooted at `v`: for each walk of length
at most `r`, whether it is valid starting here and, if so, the mark and outgoing
masks at the destination. In particular `view` does not give vertex identities. -/
def view (r : ℕ) (v : G.V) (w : Trail d r) : Option (Label d k) :=
  (G.follow w.word v).map G.label

variable {G} {H : Base d k} {u : G.V} {v : H.V} {r s : ℕ}

theorem view_mono (le : r ≤ s) (h : G.view s u = H.view s v) :
    G.view r u = H.view r v := by
  funext w; exact congrFun h ⟨w.word, w.bound.trans le⟩

theorem view_label (h : G.view r u = H.view r v) :
    G.label u = H.label v :=
  Option.some.inj (congrFun h ⟨[], Nat.zero_le _⟩)

theorem view_follow (h : G.view r u = H.view r v) {w : Walk d}
    (le : w.length + s ≤ r) {u' : G.V} (hu : G.follow w u = some u') :
    ∃ v', H.follow w v = some v' ∧ G.view s u' = H.view s v' := by
  have hp := congrFun h ⟨w, by omega⟩
  change (G.follow w u).map G.label = (H.follow w v).map H.label at hp
  rw [hu] at hp
  obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.mp hp.symm
  refine ⟨z, hz, ?_⟩
  funext p
  have len : (w ++ p.word).length ≤ r := by
    rw [List.length_append]
    exact (Nat.add_le_add_left p.bound _).trans le
  simpa [view, follow_append, hu, hz] using congrFun h ⟨w ++ p.word, len⟩

theorem view_follow' (h : G.view r u = H.view r v) {w : Walk d}
    (le : w.length + s ≤ r) {u' : G.V} {v' : H.V}
    (hu : G.follow w u = some u') (hv : H.follow w v = some v') :
    G.view s u' = H.view s v' := by
  obtain ⟨z, hz, hview⟩ := view_follow h le hu
  rwa [Option.some.inj (hv.symm.trans hz)]

theorem view_across (h : G.view r u = H.view r v) (le : 1 + s ≤ r)
    (b : Bool) (i : Fin d) :
    (G.across b (u, i)).2 = (H.across b (v, i)).2 ∧
      G.view s (G.across b (u, i)).1 = H.view s (H.across b (v, i)).1 := by
  let j := (G.across b (u, i)).2
  have ht : G.follow [(b, i, j)] u = some (G.across b (u, i)).1 := by
    rw [follow_singleton, step_eq_some]
  obtain ⟨z, hz, hview⟩ := view_follow (s := s) h (by exact le) ht
  rw [follow_singleton, step_eq_some] at hz
  change H.across b (v, i) = (z, j) at hz
  rw [hz]
  exact ⟨rfl, hview⟩

end Base

end OAI.Geometry.Langlands.EF.Shrink
