import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
Balanced Boolean words encode paths with up and down steps. Adjacent pairs can be inserted or
removed, and adding an initial ascent produces a Dyck path.
-/

/-! Balanced binary words. Cup insertion, padding, area order. -/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open Finset

abbrev Word := ℕ → Bool

variable {x p : Word} {n i j k : ℕ} {t s : Bool}

def skip (i k : ℕ) := if k < i then k else k+2

lemma skip_strict (i) : StrictMono (skip i) := by
  intro a b h
  unfold skip; split <;> split <;> omega

def insertPair (i : ℕ) (t : Bool) (p : Word) : Word := fun k =>
  if k < i then p k
  else if k = i then !t
  else if k = i+1 then t
  else p (k-2)

@[scoped simp] lemma insertPair_here : insertPair i t p i = !t := by simp [insertPair]

@[scoped simp] lemma insertPair_there : insertPair i t p (i+1) = t := by simp [insertPair]

@[scoped simp] lemma insertPair_skip : insertPair i t p (skip i k) = p k := by
  unfold insertPair skip
  split
  · simp [*]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

@[elab_as_elim]
lemma skip_cases {motive : ℕ → Prop} (k i : ℕ)
    (here : motive i)
    (there : motive (i+1))
    (step : ∀ j, motive (skip i j)) : motive k := by
  obtain rfl | rfl | h | h : k = i ∨ k = i+1 ∨ k < i ∨ k ≥ i+2 := by omega
  · assumption
  · assumption
  · simpa [skip, h] using step k
  · simpa [skip, show ¬k-2 < i by omega, show k-2+2 = k by omega] using step (k-2)

lemma insertPair_exists_iff : (∃ p, x = insertPair i t p) ↔ x i = !t ∧ x (i+1) = t := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · rintro ⟨a, b⟩
    refine ⟨x ∘ skip i, funext fun k => ?_⟩
    refine skip_cases k i ?_ ?_ ?_ <;> simp [a, b]

@[scoped simp] lemma insertPair_eq : insertPair i s x = insertPair i t p ↔ s = t ∧ x = p := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h (i+1),
      funext fun k => by simpa using congrFun h (skip i k)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma skip_swap (h : i ≤ j) (k) :
    skip i (skip j k) = skip (j+2) (skip i k) := by
  unfold skip; split_ifs <;> omega

lemma insertPair_swap (h : i ≤ j) :
    insertPair i s (insertPair j t p) = insertPair (j+2) t (insertPair i s p) := by
  funext k
  refine skip_cases k i ?_ ?_ ?_
  · simp [insertPair, show i < j+2 by omega]
  · simp [insertPair, show i+1 < j+2 by omega]
  · intro l
    rw [insertPair_skip]
    refine skip_cases l j ?_ ?_ ?_
    · rw [show skip i j = j+2 by rw [skip, ite_eq_right (by omega)]]; simp
    · rw [show skip i (j+1) = j+2+1 by unfold skip; split <;> omega]; simp
    · intro a; simp [skip_swap h]

@[to_additive]
lemma prod_skip {R : Type*} [CommMonoid R] (f : ℕ → R) (h : i ≤ n) :
    ∏ k ∈ range (n+2), f k =
    (∏ k ∈ range n, f (skip i k)) * (f i * f (i+1)) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [prod_range_succ, prod_range_succ, mul_assoc]
    congr 1
    apply prod_congr rfl
    intro k hk; simp [skip, mem_range.mp hk]
  | succ n hn ih =>
    rw [show n+1+2=n+2+1 by omega, prod_range_succ, ih,
      prod_range_succ, show skip i n=n+2 by simp [skip,Nat.not_lt.mpr hn]]
    ac_rfl

def increment (t : Bool) : ℤ := if t then 1 else -1

def height (x : Word) (k : ℕ) : ℤ := ∑ j ∈ range k, increment (x j)

@[scoped simp] lemma height_zero : height x 0 = 0 := by simp [height]

lemma height_step : height x (k+1) = height x k + increment (x k) := sum_range_succ _ _

def Terminates (k : ℕ) (x : Word) : Prop := ∀ j, k ≤ j → x j = false

def Balanced (n : ℕ) (x : Word) : Prop := Terminates (2*n) x ∧ height x (2*n) = 0

structure DyckPath (n : ℕ) (x : Word) : Prop where
  balanced : Balanced n x
  up : ∀ k, k ≤ 2*n → 0 ≤ height x k

lemma terminates_insertPair (h : i ≤ k) : Terminates (k+2) (insertPair i t x) ↔ Terminates k x := by
  constructor
  · intro e j hj; simpa using e (skip i j) (by unfold skip; split <;> omega)
  · intro e l hl
    unfold insertPair
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact e _ (by omega)

lemma height_insertPair_left (h : k ≤ i) : height (insertPair i t x) k = height x k := by
  refine sum_congr rfl fun j hj => ?_
  rw [insertPair, ite_eq_left (lt_of_lt_of_le (mem_range.mp hj) h)]

lemma height_insertPair_right (h : i ≤ k) : height (insertPair i t x) (k+2) = height x k := by
  unfold height
  rw [sum_skip _ h]
  cases t <;> simp [increment]

lemma height_insertPair_skip :
    height (insertPair i t x) (skip i k) = height x k := by
  unfold skip; split
  · exact height_insertPair_left (by omega)
  · exact height_insertPair_right (by omega)

lemma balanced_insertPair (hi : i ≤ 2*n) :
    Balanced (n+1) (insertPair i t p) ↔ Balanced n p := by
  unfold Balanced
  rw [show 2*(n+1) = 2*n+2 by omega, terminates_insertPair hi, height_insertPair_right hi]

lemma skip_bound (hi : i ≤ 2*n) :
    skip i k ≤ 2*(n+1) ↔ k ≤ 2*n := by unfold skip; split <;> omega

lemma dyckPath_insertPair (hi : i ≤ 2*n) :
    DyckPath (n+1) (insertPair i false p) ↔ DyckPath n p := by
  constructor
  · intro h
    exact ⟨(balanced_insertPair hi).mp h.balanced, fun k hk =>
      height_insertPair_skip ▸ h.up _ ((skip_bound hi).mpr hk)⟩
  · intro h
    refine ⟨(balanced_insertPair hi).mpr h.balanced, fun k => ?_⟩
    refine skip_cases k i ?_ ?_ ?_
    · rw [height_insertPair_left le_rfl]; intro; exact h.up i hi
    · rw [height_step, height_insertPair_left le_rfl, insertPair_here]
      intro; exact add_nonneg (h.up i hi) (by decide)
    · intro j; rw [height_insertPair_skip, skip_bound hi]; exact h.up _

lemma height_bounds (x) (k : ℕ) : -(k : ℤ) ≤ height x k ∧ height x k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [height_step,increment]; split <;> omega

lemma Balanced.bounds (hx : Balanced n x) (hk : k ≤ 2*n) :
    (k : ℤ)-2*n ≤ height x k ∧ height x k ≤ 2*n-k := by
  induction hk using Nat.decreasingInduction with
  | self => rw [hx.2]; omega
  | of_succ k hk ih => rw [height_step,increment] at ih; split at ih <;> omega

def lowerEnvelope (n k : ℕ) := max (-(k : ℤ)) ((k : ℤ)-2*n)

def MinimumPath (n : ℕ) (x : Word) : Prop := ∀ k, k ≤ 2*n → height x k = lowerEnvelope n k

lemma Balanced.above (hx : Balanced n x) (hk : k ≤ 2*n) :
    lowerEnvelope n k ≤ height x k :=
  max_le (height_bounds ..).1 (hx.bounds hk).1

lemma minimumPath_of (hx : Balanced n x)
    (h : ∀ i, i+1 < 2*n → (∀ p, x ≠ insertPair i false p)) :
    MinimumPath n x := by
  have one {i} (hi : i < 2*n) (ht : x i = true) : height x i = (i : ℤ)-2*n := by
    change i+1 ≤ 2*n at hi
    have run {j} (hj : j ≤ 2*n) : j < 2*n → x j = true → height x j = (j : ℤ)-2*n := by
      induction hj using Nat.decreasingInduction with
      | self => omega
      | of_succ j hj ih =>
        intro _ hj'
        have : height x (j+1) = ((j+1 : ℕ) : ℤ)-2*n := by
          obtain lt|eq := Nat.lt_or_eq_of_le hj
          · apply ih lt
            by_contra! e
            have ⟨p, hp⟩ :=
              insertPair_exists_iff (i := j) (t := false) (x := x) |>.mpr ⟨hj', by simpa using e⟩
            exact h j lt p hp
          · rw [show j+1 = 2*n from eq, hx.2]; omega
        rw [height_step, hj', show increment true = 1 from rfl] at this; omega
    exact run (Nat.le_of_lt hi) hi ht
  intro k hk
  apply le_antisymm _ (hx.above hk)
  induction k with
  | zero => rw [height_zero,lowerEnvelope]; omega
  | succ k ih =>
    specialize ih (by omega)
    rw [height_step]
    cases e : x k
    · rw [show increment false = -1 from rfl]
      unfold lowerEnvelope at *; omega
    · rw [show increment true = 1 from rfl, one hk e, lowerEnvelope]; omega

lemma Balanced.ext (hx : Balanced n x) (hp : Balanced n p)
    (h : ∀ k, k ≤ 2*n → height x k = height p k) : x = p := by
  funext k
  rcases lt_or_ge k (2*n) with lt|ge
  · have e := h (k+1) lt
    rw [height_step, height_step, h _ lt.le] at e
    have := add_left_cancel e
    revert this; cases x k <;> cases p k <;> decide
  · rw [hx.1 k ge, hp.1 k ge]

lemma Balanced.dichotomy (hx : Balanced (n+1) x) :
    MinimumPath (n+1) x ∨ ∃ i, i ≤ 2*n ∧ ∃ p, x = insertPair i false p := by
  by_cases e : ∃ i, i ≤ 2*n ∧ ∃ p, x = insertPair i false p
  · exact .inr e
  · exact .inl (minimumPath_of hx fun i hi p hp => e ⟨i, by omega, p, hp⟩)

lemma DyckPath.peak (hx : DyckPath (n+1) x) :
    ∃ i, i ≤ 2*n ∧ ∃ p, x = insertPair i false p := by
  refine hx.balanced.dichotomy.resolve_left fun pale => ?_
  have h := hx.up 1 (by omega)
  rw [pale 1 (by omega), lowerEnvelope] at h; omega

lemma Balanced.zero (hx : Balanced 0 x) : x = fun _ => false := funext fun k => hx.1 k (by omega)

def Dominates (n : ℕ) (x p : Word) : Prop := ∀ k, k ≤ 2*n → height p k ≤ height x k

def flips (n : ℕ) (x p : Word) : ℤ :=
  ∑ k ∈ range (2*n), if x k && !(p k) then 1 else 0

lemma flips_nonneg : 0 ≤ flips n x p := sum_nonneg fun _ _ => by split <;> decide

@[scoped simp] lemma flips_self : flips n x x = 0 := by simp [flips]

def bit : Bool → ℤ | true => 1 | false => 0

lemma flips_insertPair (hi : i ≤ 2*n) :
    flips (n+1) (insertPair i false x) (insertPair i t p) = flips n x p + bit t := by
  unfold flips
  rw [show 2*(n+1) = 2*n+2 by omega, sum_skip _ hi]
  cases t <;> simp [bit]

def evenCount (n : ℕ) (x : Word) : ℤ :=
  ∑ k ∈ range (2*n), if k%2 = 0 then bit (x k) else 0

lemma evenCount_insertPair (hi : i ≤ 2*n) :
    evenCount (n+1) (insertPair i t x) =
      evenCount n x + if i%2 = 0 then bit (!t) else bit t := by
  unfold evenCount
  rw [show 2*(n+1) = 2*n+2 by omega, sum_skip _ hi]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [insertPair_skip, show skip i k % 2 = k % 2 by unfold skip; split <;> omega]
  · rw [insertPair_here, insertPair_there]; split_ifs <;> omega

lemma dominates_insertPair (hi : i ≤ 2*n) (d : Dominates n x p) :
    Dominates (n+1) (insertPair i false x) (insertPair i t p) := by
  intro k
  refine skip_cases k i ?_ ?_ ?_
  · intro; rw [height_insertPair_left le_rfl, height_insertPair_left le_rfl]; exact d i hi
  · intro; rw [height_step, height_step, height_insertPair_left le_rfl, height_insertPair_left le_rfl]
    exact add_le_add (d i hi) (by rw [insertPair_here, insertPair_here]; cases t <;> decide)
  · intro j; rw [skip_bound hi, height_insertPair_skip, height_insertPair_skip]; exact d j

def prefixUp (m : ℕ) (x : Word) : Word := fun k => if k < m then true else x (k-m)

variable {m : ℕ}

@[scoped simp] lemma prefixUp_add : prefixUp m x (m+k) = x k := by simp [prefixUp]

@[scoped simp] lemma prefixUp_none : prefixUp 0 x = x := by funext j; simp [prefixUp]

@[scoped simp] lemma prefixUp_eq : prefixUp m x = prefixUp m p ↔ x = p :=
  ⟨fun h => funext fun k => by simpa using congrFun h (m+k), by rintro rfl; rfl⟩

lemma prefixUp_insertPair :
    prefixUp m (insertPair i t x) = insertPair (m+i) t (prefixUp m x) := by
  funext k
  rcases lt_or_ge k m with lt|ge
  · unfold prefixUp insertPair; rw [ite_eq_left lt, ite_eq_left (by omega)]; simp [lt]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ge
  rw [prefixUp_add]
  refine skip_cases k i ?_ ?_ ?_
  · simp
  · rw [←Nat.add_assoc]; simp
  · intro j
    rw [insertPair_skip, show m + skip i j = skip (m+i) (m+j) by unfold skip; split_ifs <;> omega,
      insertPair_skip, prefixUp_add]

lemma height_prefixUp_left (h : k ≤ m) : height (prefixUp m x) k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [height_step, ih (by omega), prefixUp, ite_eq_left (by omega)]
    simp [increment]

lemma height_prefixUp_add : height (prefixUp m x) (m+k) = m + height x k := by
  induction k with
  | zero => simp [height_prefixUp_left]
  | succ k ih => rw [←Nat.add_assoc, height_step, height_step, ih, prefixUp_add, add_assoc]

lemma Terminates.beyond (e : Terminates k x) (h : k ≤ j) :
    height x j = height x k + k - j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [height_step, ih,e _ hj,show increment false = -1 from rfl]; omega

lemma Balanced.height_after_end (hx : Balanced n x) (h : 2*n ≤ k) :
    height x k = 2*(n:ℤ) - (k:ℤ) := by rw [hx.1.beyond h,hx.2]; omega

lemma Balanced.prefixUp (hx : Balanced n x) : Balanced (m+n) (prefixUp m x) := by
  constructor
  · intro j hj
    rw [ArcAlgebra.prefixUp, ite_eq_right (by omega)]
    exact hx.1 _ (by omega)
  · rw [show 2*(m+n) = m+(2*n+m) by omega, height_prefixUp_add, hx.height_after_end (by omega)]; omega

lemma dyckPath_prefixUp (hx : Balanced n x) (h : DyckPath n x ∨ n ≤ m) :
    DyckPath (m+n) (prefixUp m x) := by
  refine ⟨hx.prefixUp, fun j hj => ?_⟩
  rcases le_total j m with le|ge
  · rw [height_prefixUp_left le]; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ge
  rw [height_prefixUp_add]
  rcases le_total k (2*n) with le|ge
  · rcases h with t|b
    · have := t.up _ le; omega
    · have := hx.bounds le; have := height_bounds x k; omega
  · rw [hx.height_after_end ge]; omega

lemma Dominates.of_prefixUp (h : Dominates (m+n) (prefixUp m x) (prefixUp m p)) :
    Dominates n x p := by
  intro k hk
  specialize h (m+k) (by omega)
  rw [height_prefixUp_add, height_prefixUp_add] at h; omega

lemma Dominates.over_prefixUp (h : Dominates (m+n) x (prefixUp m p)) (hp : Balanced n p)
    (hx : Balanced (m+n) x) :
    ∃ y, Balanced n y ∧ x = prefixUp m y := by
  have left {k} (hk : k ≤ m) : height x k = k := by
    refine le_antisymm (height_bounds ..).2 ?_
    rw [←height_prefixUp_left (x := p) hk]
    exact h k (by omega)
  let y : Word := fun j => x (m+j)
  have eq : x = prefixUp m y := by
    funext k
    unfold prefixUp; split
    next hk =>
      have := left hk
      rw [height_step, left hk.le, increment] at this
      split at this
      · assumption
      · omega
    next hk =>
      unfold y; rw [Nat.add_sub_of_le (Nat.le_of_not_gt hk)]
  have endHigh {j} (hj : 2*n ≤ j) : height y j = 2*(n : ℤ) - j := by
    have tgt : height x (m+j) = m + height y j := calc
      _ = _ := congrArg (fun f => height f (m+j)) eq
      _ = _ := height_prefixUp_add
    rcases le_total (m+j) (2*(m+n)) with he|he
    · specialize h _ he
      rw [height_prefixUp_add, hp.height_after_end hj] at h
      have := hx.bounds he; omega
    · have := hx.height_after_end he; omega
  refine ⟨y, ⟨?_, ?_⟩, eq⟩
  · intro j hj
    have he := endHigh (Nat.le_succ_of_le hj)
    rw [height_step, endHigh hj] at he
    cases c : y j
    · rfl
    · rw [c, show increment true = 1 from rfl] at he; omega
  · rw [endHigh le_rfl]; omega

lemma flips_prefixUp (hx : Balanced n x) :
    flips (m+n) (prefixUp m x) (prefixUp m p) = flips n x p := by
  unfold flips
  rw [show 2*(m+n) = m+(2*n+m) by omega, sum_range_add]
  simp_rw [prefixUp_add]
  rw [sum_eq_zero (by
    intro j hj; simp [prefixUp, mem_range.mp hj]), zero_add, sum_range_add]
  exact add_eq_left.mpr (sum_eq_zero fun j _ => by
    simp [hx.1 _ (Nat.le_add_right _ _)])

lemma finiteTerminates (k : ℕ) : Finite {x // Terminates k x} :=
  Finite.of_injective (fun x i => x.val (i : Fin k)) (by
    intro x y h
    apply Subtype.ext
    funext j
    rcases lt_or_ge j k with lt|ge
    · exact congrFun h ⟨j, lt⟩
    · rw [x.property _ ge, y.property _ ge])

lemma finiteBalanced (n : ℕ) : Finite {x // Balanced n x} := by
  let := finiteTerminates (2*n)
  exact Finite.of_injective
    (fun x => (⟨x.val, x.2.1⟩ : {x // Terminates (2*n) x}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {x // Terminates (2*n) x} => x.val) h))

def area (n : ℕ) (x : Word) : ℤ := ∑ k ∈ range (2*n+1), height x k

lemma Dominates.le (h : Dominates n x p) : area n p ≤ area n x :=
  sum_le_sum fun _ hk => h _ (Nat.le_of_lt_succ (mem_range.mp hk))

lemma Dominates.lt (h : Dominates n x p) (hx : Balanced n x) (hp : Balanced n p) (ne : p ≠ x) :
    area n p < area n x := by
  obtain ⟨j, hj, he⟩ : ∃ j ≤ 2*n, height p j ≠ height x j := by
    by_contra! e
    exact ne (hp.ext hx e)
  exact sum_lt_sum (fun _ hk => h _ (Nat.le_of_lt_succ (mem_range.mp hk)))
    ⟨j, mem_range.mpr (by omega), lt_of_le_of_ne (h j hj) he⟩

end

end OAI.Algebra.ArcAlgebra
