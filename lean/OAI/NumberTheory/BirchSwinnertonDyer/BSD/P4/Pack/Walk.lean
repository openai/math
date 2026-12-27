module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Lottery
public import Mathlib.Data.Int.ModEq


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack

structure Walk where
  n : ℕ
  gt : 1 < n

namespace Walk

variable (w : Walk)

def hue (j : ℕ) : Fin w.n := ⟨j % w.n, Nat.mod_lt j (Nat.zero_lt_of_lt w.gt)⟩

def step (b : Bool) : ℤ := if b then w.n + (-1:ℤ) else -1

def height (x : Bits) : ℕ → ℤ
  | 0 => 0
  | m+1 => height x m + w.step (x m)

lemma residue (x : Bits) (m) : w.height x m ≡ -(m:ℤ) [ZMOD w.n] := by
  induction m with
  | zero => simp [height]
  | succ m ih =>
    rw [height, Nat.cast_succ, neg_add]
    apply ih.add
    cases x m <;> simp [step]

lemma height_congr {x y : Bits} {m} (e : ∀ i < m, x i = y i) :
    w.height x m = w.height y m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [height,height,e m (by omega),ih (fun i hi => e i (by omega))]

/-- Last time minimum height is attained through the prefix,
possibly the endpoint. -/
def last (x : Bits) : ℕ → ℕ
  | 0 => 0
  | m+1 =>
    let j := last x m
    if w.height x (m+1) ≤ w.height x j then m+1 else j

lemma succ_last (x : Bits) (m) :
    w.last x (m+1) = if w.height x (m+1) ≤ w.height x (w.last x m)
      then m+1 else w.last x m := by rw [last]

lemma last_le (x : Bits) (m) : w.last x m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [succ_last]; split <;> omega

lemma last_congr {x y : Bits} {m} (e : ∀ i < m, x i = y i) :
    w.last x m = w.last y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := w.last_le y m
    rw [succ_last, succ_last, w.height_congr e, ih (fun i hi => e i (by omega)),
      w.height_congr (m := w.last y m) (fun i hi => e i (by omega))]

lemma minimum (x : Bits) {m j} (hj : j ≤ m) :
    w.height x (w.last x m) ≤ w.height x j ∧
    (w.last x m < j → w.height x (w.last x m) < w.height x j) := by
  induction m with
  | zero => obtain rfl : j = 0 := (by omega); simp [last]
  | succ m ih =>
    rw [succ_last]
    rcases hj.eq_or_lt with rfl | h
    · split <;> omega
    · obtain ⟨_,_⟩ := ih (by omega)
      split <;> omega

lemma success {x : Bits} {m j} (hj : j < m) (e : w.last x m = j) :
    x j = true := by
  have a := (w.minimum x (show j+1 ≤ m by omega)).2 (by omega)
  rw [e,height] at a
  unfold step at a
  split at a
  · assumption
  · omega

def High (x : Bits) (m : ℕ) := 1 < w.height x m

lemma high_local (m) : Lottery.Local m (fun x => w.High x m) :=
  fun _ _ e => by simp [High,w.height_congr e]

lemma last_stable {x : Bits} {m} (h : w.High x m) :
    w.last x (m+1) = w.last x m ∧ w.last x m < m := by
  unfold High at h
  have a := (w.minimum x (Nat.zero_le m)).1
  rw [height] at a
  rw [succ_last,height,step]
  refine ⟨_root_.ite_eq_right ?_, lt_of_le_of_ne (w.last_le x m) ?_⟩
  · split <;> omega
  · intro e; rw [e] at a; omega

/-- Force a success at step j. -/
def force (x : Bits) (j : ℕ) := Function.update x j true

lemma before (x : Bits) {m j} (le : m ≤ j) :
    w.height (force x j) m = w.height x m :=
  w.height_congr (fun i hi => Function.update_of_ne (by omega) ..)

lemma shift_bounds (x : Bits) (j m) :
    w.height x m ≤ w.height (force x j) m ∧
    w.height (force x j) m ≤ w.height x m + w.n := by
  induction m with
  | zero => simp [height]
  | succ m ih =>
    rw [height,height]
    by_cases e : m = j
    · subst j; rw [w.before x le_rfl]; simp only [step,force,Function.update_self,_root_.ite_true]; split <;> omega
    rw [show force x j m = x m from Function.update_of_ne e ..]; omega

/-- An edge at step j is incident to x at length m if it leaves
the forced word (the one with success there). -/
def Edge (x : Bits) (m j : ℕ) := j < m ∧ w.last (force x j) m = j

/-- Before j heights are at least h (the level at j).
After j all heights in x are > h - N. -/
lemma edges_disjoint {x : Bits} {m i j} (lt : i < j)
    (ei : w.Edge x m i) (ej : w.Edge x m j) :
    w.hue i ≠ w.hue j := by
  have pre (k) (hk : k ≤ j) : w.height x j ≤ w.height x k := by
    have a := (w.minimum (force x j) (hk.trans ej.1.le)).1
    rwa [ej.2, w.before x le_rfl,w.before x hk] at a
  have a := (w.minimum (force x i) ej.1.le).2
  rw [ei.2,w.before x le_rfl] at a
  have post := a lt
  have shift := (w.shift_bounds x i j).2
  have lo := pre i lt.le
  intro e
  have mod : (i:ℤ) ≡ (j:ℤ) [ZMOD w.n] := by
    change (i:ℤ) % w.n = (j:ℤ) % w.n
    exact_mod_cast (show i % w.n = j % w.n from congrArg Fin.val e)
  -- The interval [height at j, height at j + N) contains both levels.
  have eq : w.height x j = w.height x i := by
    have dvd := ((w.residue x j).trans (mod.neg.symm.trans (w.residue x i).symm)).dvd
    by_contra ne
    have := Int.le_of_dvd (by omega) dvd
    omega

  by_cases rise : x i = true
  · -- i is outgoing: no later height this low
    rw [show force x i = x by simp [force, ← rise]] at post
    omega
  -- i is incoming: the walk steps below
  have := pre (i+1) lt
  rw [height,step,_root_.ite_eq_right rise] at this
  omega

lemma Edge.unique {w : Walk} {x : Bits} {m i j}
    (ei : w.Edge x m i) (ej : w.Edge x m j) (e : w.hue i = w.hue j) :
    i = j :=
  le_antisymm
    (le_of_not_gt fun lt => w.edges_disjoint lt ej ei e.symm)
    (le_of_not_gt fun lt => w.edges_disjoint lt ei ej e)

lemma stable {x : Bits} {m} (h : w.High x m) (i) :
    w.Edge x (m+1) i ↔ w.Edge x m i := by
  obtain ⟨e,lt⟩ := w.last_stable (x := force x i) (lt_of_lt_of_le h (w.shift_bounds x i m).1)
  rw [Edge,Edge,e]
  omega

lemma edge_local (m i) : Lottery.Local m (fun x => w.Edge x m i) := by
  intro x y e
  have a : w.last (force x i) m = w.last (force y i) m := by
    apply w.last_congr
    intro j hj
    by_cases h : j = i <;> simp [force,h,e _ hj]
  simp only [Edge,a]

def dump (c : ℕ) := if c = 0 then 1 else 0

lemma dump_ne (j) : dump (w.hue j).val ≠ j := by
  rcases j with _|_|j
  · simp [dump,hue]
  · simp [dump,hue,Nat.mod_eq_of_lt w.gt]
  · unfold dump; split <;> omega

open Classical in
def edgeOr (c : ℕ) (p : ℕ → Prop) :=
  if h : ∃ i, p i ∧ (w.hue i).val = c then h.choose else dump c

/-- Total choice of trial at a color (dump unmatched words); or,
at none, use last minimum (thus outgoing if present). -/
def slot (x : Bits) (m : ℕ) : Tint → ℕ
  | none => w.last x m
  | some c => w.edgeOr c (w.Edge x m)

lemma slot_some {x m i} :
    w.slot x m (some (w.hue i)) = i ↔ w.Edge x m i := by
  rw [slot,edgeOr]
  split
  · rename_i h
    exact ⟨fun e => e ▸ h.choose_spec.1, fun ei =>
      h.choose_spec.1.unique ei (Fin.ext h.choose_spec.2)⟩
  · rename_i h
    exact iff_of_false (w.dump_ne _) (fun a => h ⟨i,a,rfl⟩)

lemma slot_source (x : Bits) {m i} (hi : i < m) :
    w.slot x m none = i ↔ w.slot x m (some (w.hue i)) = i ∧ x i = true := by
  rw [w.slot_some]
  change w.last x m = i ↔ _
  by_cases h : x i = true
  · simp [Edge, show force x i = x by simp [force, ← h], hi,h]
  · exact iff_of_false (fun e => h (w.success hi e)) (fun e => h e.2)

lemma slot_free (x : Bits) (m i) :
    w.slot (force x i) m (some (w.hue i)) = i ↔
    w.slot x m (some (w.hue i)) = i := by
  rw [w.slot_some, w.slot_some]
  simp [Edge,force]

lemma slot_le (x : Bits) (m : ℕ) (pos : 1 ≤ m) (t : Tint) :
    w.slot x m t ≤ m := by
  cases t with
  | none => exact w.last_le ..
  | some c =>
    rw [slot,edgeOr]
    split
    · rename_i h; exact h.choose_spec.1.1.le
    · unfold dump; split <;> omega

lemma slot_congr {x y : Bits} {m} (e : ∀ i < m, x i = y i) (t : Tint) :
    w.slot x m t = w.slot y m t := by
  cases t with
  | none => exact w.last_congr e
  | some c => exact congrArg (w.edgeOr c) (funext fun i => propext (w.edge_local m i x y e))

lemma local_slot (m : ℕ) (t : Tint) (D : Set ℕ) :
    Lottery.Local m (fun x => w.slot x m t ∈ D) :=
  fun _ _ e => by simp only [w.slot_congr e t]

lemma slot_stable {x : Bits} {m} (h : w.High x m) (t : Tint) :
    w.slot x (m+1) t = w.slot x m t := by
  cases t with
  | none => exact (w.last_stable h).1
  | some c => exact congrArg (w.edgeOr c) (funext fun i => propext (w.stable h i))

end Walk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
