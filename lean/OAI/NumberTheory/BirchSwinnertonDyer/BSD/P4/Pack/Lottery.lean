module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Cut
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pattern projectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
abbrev Bits := ℕ → Bool

structure Lottery (R : Type*) [Ring R] where
  b : ℕ → R
  idem (n) : b n * b n = b n
  comm (m n) : Commute (b m) (b n)

variable {R : Type*} [Ring R]

namespace Lottery

variable (w : Lottery R)

def pick (x : Bits) (i : ℕ) : R :=
  if x i then w.b i else 1 - w.b i

lemma pick_mem (S : Subring R) (x : Bits) (i : ℕ) (h : w.b i ∈ S) :
    w.pick x i ∈ S := by
  unfold pick
  split
  · exact h
  · exact S.sub_mem S.one_mem h

def pat (x : Bits) (n : ℕ) : R :=
  (List.ofFn (fun i : Fin n => w.pick x i)).prod

variable (x : Bits)

@[simp] lemma pat_zero : w.pat x 0 = 1 := rfl

lemma pat_succ (n) : w.pat x (n+1) = w.pat x n * w.pick x n := by
  rw [pat,List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
  rfl

lemma pat_mem (S : Subring R) (n) (h : ∀ i < n, w.b i ∈ S) :
    w.pat x n ∈ S := by
  induction n with
  | zero => exact S.one_mem
  | succ n ih =>
    rw [pat_succ]
    exact S.mul_mem (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (w.pick_mem _ _ _ (h _ (by omega)))

lemma pat_comm_b (m n) : Commute (w.pat x m) (w.b n) := by
  induction m with
  | zero => exact .one_left _
  | succ m ih =>
    rw [pat_succ]
    apply ih.mul_left
    unfold pick
    split
    · exact w.comm _ _
    · exact (Commute.one_left _).sub_left (w.comm ..)

lemma pat_succ' (n) : w.pat x (n+1) = w.pick x n * w.pat x n := by
  rw [pat_succ]
  unfold pick
  split
  · exact w.pat_comm_b ..
  · exact (Commute.one_right _).sub_right (w.pat_comm_b ..)

def Reads (x : Bits) (n : ℕ) (v : R) : Prop :=
  ∀ i < n, v * w.b i = if x i then v else 0

lemma reads_pat (n) : w.Reads x n (w.pat x n) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [pat_succ', mul_assoc, ih i hi]
      split <;> simp
    · rw [pat_succ, mul_assoc]
      unfold pick
      split <;> simp [sub_mul, w.idem]

namespace Reads
variable {w x} {m : ℕ} {v : R}

lemma mono (h : w.Reads x m v) {n} (le : n ≤ m) : w.Reads x n v :=
  fun i hi => h i (hi.trans_le le)

/-- Left multiplication by a reading projector evaluates patterns. -/
lemma eval (h : w.Reads x m v) (y : Bits) :
    v * w.pat y m = if ∀ i < m, x i = y i then v else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pat_succ, ← mul_assoc, ih (h.mono (Nat.le_succ _))]
    simp only [Nat.forall_lt_succ_right]
    split
    · rename_i he
      simp only [eq_true he, true_and, pick]
      cases ex : x m <;> cases ey : y m <;> simp [mul_sub, h m (by omega), ex]
    · rename_i he; simp [he]
end Reads

lemma pat_idem (n) : w.pat x n * w.pat x n = w.pat x n := by
  simp [(w.reads_pat x n).eval x]

lemma pat_congr (y : Bits) (n) (h : ∀ i < n, x i = y i) :
    w.pat x n = w.pat y n := by
  unfold pat
  congr 2
  funext i
  simp [pick, h i i.isLt]

/-- Test equality reading off each word. -/
lemma detect (n) {a b : R} (h : ∀ x, w.pat x n * a = w.pat x n * b) :
    a = b := by
  induction n with
  | zero => simpa using h (fun _ => false)
  | succ n ih =>
    apply ih
    intro x
    have u (z : Bool) := h (Function.update x n z)
    have r (z : Bool) := w.pat_congr (Function.update x n z) x n
      (fun i hi => Function.update_of_ne hi.ne ..)
    simp only [pat_succ, r, pick, Function.update_self] at u
    simpa [← add_mul, ← mul_add] using congrArg₂ (· + ·) (u false) (u true)

/-- Fill a word out with failures. -/
def fill {m : ℕ} (u : Fin m → Bool) : Bits :=
  fun i => if h : i < m then u ⟨i,h⟩ else false

def Local (m : ℕ) (p : Bits → Prop) : Prop :=
  ∀ x y, (∀ i < m, x i = y i) → (p x ↔ p y)

open Classical in
def event (m : ℕ) (p : Bits → Prop) : R :=
  ∑ u : Fin m → Bool, if p (fill u) then w.pat (fill u) m else 0

lemma event_mem (S : Subring R) (m : ℕ) (p : Bits → Prop)
    (h : ∀ i < m, w.b i ∈ S) :
    w.event m p ∈ S := by
  apply S.sum_mem
  intro u _
  split
  · exact w.pat_mem _ _ _ h
  · exact S.zero_mem

open Classical in
lemma Reads.value {w : Lottery R} {x : Bits} {m : ℕ} {p : Bits → Prop} {v : R}
    (h : w.Reads x m v) (hp : Local m p) :
    v * w.event m p = if p x then v else 0 := by
  let u (i : Fin m) := x i
  rw [event, Finset.mul_sum, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · have c : ∀ i < m, x i = fill u i := fun i hi => by simp [fill,hi,u]
    simp only [← hp _ _ c]
    split
    · exact (h.eval _).trans (_root_.ite_eq_left c)
    · exact mul_zero _
  · intro v _ ne
    split
    · rw [h.eval]
      exact _root_.ite_eq_right (fun hc => ne (funext fun i => by simpa [fill, i.isLt] using (hc i i.isLt).symm))
    · exact mul_zero _

private def skip (j : ℕ) : Lottery R where
  b i := if i = j then 1 else w.b i
  idem i := by split; simp; exact w.idem _
  comm m n := by
    by_cases hm : m = j
    · simp [hm]
    by_cases hn : n = j
    · simp [hn]
    simpa [hm,hn] using w.comm m n

/-- The projector of an event ignoring one bit does not use that support. -/
lemma event_mem_skip (S : Subring R) (j : ℕ) {m : ℕ} {p : Bits → Prop}
    (hp : Local m p)
    (free : ∀ x, p (Function.update x j true) ↔ p x)
    (h : ∀ i < m, i ≠ j → w.b i ∈ S) :
    w.event m p ∈ S := by
  suffices w.event m p = (w.skip j).event m p by
    rw [this]
    apply event_mem
    intro i hi
    by_cases hj : i = j
    · simp [skip,hj]
    · simpa [skip,hj] using h i hi hj
  apply w.detect m
  intro x
  have r : (w.skip j).Reads (Function.update x j true) m (w.pat x m) := by
    intro i hi
    by_cases hj : i = j
    · simp [skip,hj]
    · simpa [skip,hj] using w.reads_pat x m i hi
  rw [(w.reads_pat x m).value hp, r.value hp]
  classical
  exact if_congr (free x).symm rfl rfl

end Lottery
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
