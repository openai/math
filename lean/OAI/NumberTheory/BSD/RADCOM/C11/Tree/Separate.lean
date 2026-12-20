module
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Zorn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Multiset

variable {S : Type*} [AddCommMonoid S] [SplitRel S]

namespace GradesTo

/-- Simultaneously supplement leaves, substitute new grades there, and scale tree. -/
lemma substitute {ι : Type*} {f : ι → S} {A : S} {t : Multiset ι}
    (h : GradesTo A (t.map f)) (n : ℕ)
    (B : ι → S) (v : ι → Multiset S)
    (hs : ∀ i, GradesTo (n • f i + B i) (v i)) :
    GradesTo (n • A + (t.map B).sum) (t.map v).sum := by
  refine induction_map h (fun X u =>
    GradesTo (n • X + (u.map B).sum) (u.map v).sum) ?_ ?_ ?_
  · simpa only [Multiset.map_zero, sum_zero, smul_zero, add_zero] using nil (S := S)
  · intro i
    simpa only [map_singleton, sum_singleton] using hs i
  · intro X Y Z u r h _ _ l k
    simp only [Multiset.map_add, sum_add]
    exact .split ((h.nsmul n).add (.trivial _ _)) l k

/-- Specialization substituting k equal-context leaves and refining other
leaves into copies of themselves. -/
lemma holes {A X : S} {t : Multiset S} {k : ℕ}
    (h : GradesTo A (t + k • {X}))
    (n : ℕ) {B : S} {v : Multiset S}
    (hs : GradesTo (n • X + B) v) :
    GradesTo (n • A + k • B) (n • t + k • v) := by
  let u : Multiset (Option S) := t.map some + k • {none}
  let f : Option S → S := fun i => i.elim X id
  let B' : Option S → S := fun i => i.elim B (fun _ => 0)
  let v' : Option S → Multiset S := fun i => i.elim v (fun x => n • {x})
  have vf (r : Multiset S) : (r.map (v' ∘ some)).sum = n • r := by
    induction r using Multiset.induction with
    | empty => simp
    | cons x r ih =>
      rw [map_cons, sum_cons, ih, ← singleton_add, nsmul_add]
      rfl
  have bf : (t.map (B' ∘ some)).sum = (0 : S) := by
    change (t.map (fun _ => (0 : S))).sum = 0
    simp
  have hu : GradesTo A (u.map f) := by
    unfold u
    rw [Multiset.map_add, map_map, Multiset.map_nsmul, map_singleton,
      show f ∘ some = id from rfl, Multiset.map_id]
    exact h
  have hv : ∀ i, GradesTo (n • f i + B' i) (v' i) := by
    rintro (_ | x)
    · exact hs
    · change GradesTo (n • x + 0) (n • {x})
      rw [add_zero]
      exact (single x).nsmul n
  have hh := substitute hu n B' v' hv
  simp only [u, Multiset.map_add, Multiset.map_nsmul, map_singleton, map_map, sum_add,
    sum_nsmul, sum_singleton, vf, bf, zero_add] at hh
  exact hh

lemma graft {A X : S} {t v : Multiset S} {k : ℕ}
    (h : GradesTo A (t + k • {X})) (hs : GradesTo X v) :
    GradesTo A (t + k • v) := by
  simpa only [one_nsmul, smul_zero, add_zero] using
    h.holes 1 (B := 0) (v := v) (by simpa only [one_nsmul, add_zero] using hs)

lemma double {A X : S} {t v : Multiset S}
    (h : GradesTo A (t + {X})) (hs : GradesTo (X + X) v) :
    GradesTo (A + A) (t + t + v) := by
  rw [← one_nsmul ({X} : Multiset S)] at h
  simpa only [two_nsmul, one_nsmul, add_zero] using
    h.holes 2 (B := 0) (v := v) (by simpa only [two_nsmul, add_zero] using hs)

/-- Product of contexts at two states: align their holes at multiplicative
expense. -/
lemma align {A B X Y : S} {s t : Multiset S} {k l : ℕ}
    (h : GradesTo A (s + k • {X})) (h' : GradesTo B (t + l • {Y})) :
    GradesTo (l • A + k • B) (l • s + k • t + (k*l) • {X+Y}) := by
  have h₂ : GradesTo (l • X + B) (t + l • {X+Y}) := by
    rw [add_comm _ B, add_comm X]
    simpa only [one_nsmul] using
      h'.holes 1 (B := X) (v := {Y+X}) (by rw [one_nsmul]; exact single _)
  rw [add_assoc, mul_comm k, mul_nsmul, ← nsmul_add]
  exact h.holes l h₂

/-! ## Reachability API -/

variable {ι : Type*} (root : S) (f : ι → S)

/-- Label i occurs as a leaf in some tree starting at copies of root. -/
def Reaches (i : ι) : Prop :=
  ∃ n : ℕ, ∃ t : Multiset ι, GradesTo (n • root) (t.map f + {f i})

lemma reaches_root (i : ι) (h : f i = root) : Reaches root f i :=
  ⟨1, 0, by rw [one_nsmul, Multiset.map_zero, zero_add, h]; exact single _⟩

variable {root f}

lemma Reaches.pencil {i j k : ι} (hi : Reaches root f i)
    (hs : Splits (f i + f i) (f j) (f k)) :
    Reaches root f j ∧ Reaches root f k := by
  obtain ⟨n, t, ht⟩ := hi
  have h := ht.double (two hs)
  refine ⟨⟨n+n, t+t+{k}, ?_⟩, ⟨n+n, t+t+{j}, ?_⟩⟩
  all_goals
    rw [add_nsmul, Multiset.map_add, Multiset.map_add, map_singleton]
    simpa only [add_assoc, add_comm, add_left_comm] using h

/-! ## Zorn argument -/

private lemma sum_le {v w : ι → ℝ} (h : v ≤ w) (t : Multiset ι) :
    (t.map v).sum ≤ (t.map w).sum := by
  induction t using Multiset.induction with
  | empty => simp
  | cons i t ih =>
    rw [map_cons, sum_cons, map_cons, sum_cons]
    exact add_le_add (h i) ih


variable (root f) in
def Feasible (v : ι → ℝ) : Prop :=
  ∀ (t : Multiset ι) (n : ℕ), GradesTo (n • root) (t.map f) → 0 ≤ (t.map v).sum

private lemma lower {c : ι → ℝ} (hr : ∀ i, Reaches root f i)
    (D : Set (ι → ℝ)) (sub : D ⊆ {v | Feasible root f v ∧ v ≤ c})
    (chain : IsChain (fun v w => w ≤ v) D) (y) (hy : y ∈ D) :
    ∃ m ∈ {v | Feasible root f v ∧ v ≤ c}, ∀ v ∈ D, m ≤ v := by
  let B (i : ι) := (fun v : ι → ℝ => v i) '' D
  have ne (i) : (B i).Nonempty := ⟨_, y, hy, rfl⟩
  have bd (i) : BddBelow (B i) := by
    obtain ⟨n, t, ht⟩ := hr i
    refine ⟨-(t.map c).sum, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hF, hle⟩ := sub hv
    have h := hF (t + {i}) n (by rw [Multiset.map_add, map_singleton]; exact ht)
    rw [Multiset.map_add, map_singleton, sum_add, sum_singleton] at h
    linarith only [h, sum_le hle t]
  let m i := sInf (B i)
  have mle (v) (hv : v ∈ D) : m ≤ v := fun _ => csInf_le (bd _) ⟨v, hv, rfl⟩
  refine ⟨m, ⟨?_, le_trans (mle y hy) (sub hy).2⟩, mle⟩
  have approx (t : Multiset ι) (ε : ℝ) (hp : 0 < ε) :
      ∃ v ∈ D, (t.map v).sum < (t.map m).sum + ε := by
    induction t using Multiset.induction generalizing ε with
    | empty => exact ⟨y, hy, by simpa using hp⟩
    | cons i t ih =>
      obtain ⟨v, hv, hv'⟩ := ih _ (half_pos hp)
      have lt : sInf (B i) < m i + ε / 2 := lt_add_of_pos_right _ (half_pos hp)
      obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := (csInf_lt_iff (bd i) (ne i)).mp lt
      simp only [map_cons, sum_cons]
      rcases chain.total hv hw with hwv|hvw
      · exact ⟨w, hw, by linarith only [hw', hv', sum_le hwv t]⟩
      · exact ⟨v, hv, by linarith only [hw', hv', hvw i]⟩
  intro t n ht
  refine le_of_forall_pos_le_add (fun ε hp => ?_)
  obtain ⟨v, hv, hv'⟩ := approx t ε hp
  exact ((sub hv).1 t n ht).trans hv'.le

private lemma minimal (hr : ∀ i, Reaches root f i)
    {c : ι → ℝ} (hc : Feasible root f c) :
    ∃ v ≤ c, Minimal (Feasible root f) v := by
  let D := {v | Feasible root f v ∧ v ≤ c}
  have hz : ∃ v ≤ c, Minimal (fun v => v ∈ D) v :=
    zorn_le_nonempty₀ (α := (ι → ℝ)ᵒᵈ) D (lower hr) c ⟨hc, le_rfl⟩
  obtain ⟨v, hvc, hv, hm⟩ := hz
  exact ⟨v, hvc, hv.1, fun _ hw h => hm ⟨hw, h.trans hvc⟩ h⟩

variable (root f) in
/-- Contexts forcing a lower price bound at X. -/
private def Price (v : ι → ℝ) (X : S) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∃ (n : ℕ) (t : Multiset ι),
    GradesTo (n • root) (t.map f + k • {X}) ∧
      (t.map v).sum ≤ (k : ℝ) * (ε - a)

private lemma Price.add {v : ι → ℝ} {X Y : S} {a b : ℝ}
    (h : Price root f v X a) (h' : Price root f v Y b) :
    Price root f v (X + Y) (a + b) := by
  intro ε hp
  obtain ⟨k, hk, n, s, hs, hsl⟩ := h _ (half_pos hp)
  obtain ⟨l, hl, m, t, ht, htl⟩ := h' _ (half_pos hp)
  refine ⟨k*l, mul_pos hk hl, n*l+m*k, l • s + k • t, ?_, ?_⟩
  · rw [add_nsmul, mul_nsmul, mul_nsmul root, Multiset.map_add,
      Multiset.map_nsmul, Multiset.map_nsmul]
    exact hs.align ht
  · rw [Multiset.map_add, Multiset.map_nsmul, Multiset.map_nsmul, sum_add,
      sum_nsmul, sum_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hsl (Nat.cast_nonneg l),
      mul_le_mul_of_nonneg_left htl (Nat.cast_nonneg k)]

variable {v : ι → ℝ}

private lemma price_single (hv : Minimal (Feasible root f) v) (i : ι) :
    Price root f v (f i) (v i) := by
  classical
  intro ε hp
  let w j := if j = i then v i - ε else v j
  have wi : w i = v i - ε := ite_eq_left rfl
  have le : w ≤ v := by
    intro j
    unfold w
    split
    · subst j; exact sub_le_self _ hp.le
    · exact le_rfl
  have bad : ¬ Feasible root f w := by
    intro hw
    have eq := hv.eq_of_le hw le
    rw [eq] at wi
    linarith only [wi, hp]
  unfold Feasible at bad
  push Not at bad
  obtain ⟨s, n, hs, neg⟩ := bad
  have split (r : Multiset ι) :
      ∃ (t : Multiset ι) (k : ℕ), r = t + k • {i} ∧ (t.map w).sum = (t.map v).sum := by
    induction r using Multiset.induction with
    | empty => exact ⟨0,0,by simp⟩
    | cons j r ih =>
      obtain ⟨t, k, rfl, ht⟩ := ih
      by_cases hji : j = i
      · subst j
        refine ⟨t, k + 1, ?_, ht⟩
        rw [add_nsmul, one_nsmul, ← singleton_add]; abel
      · refine ⟨j ::ₘ t, k, by rw [cons_add], ?_⟩
        rw [map_cons, map_cons, sum_cons, sum_cons, ht, show w j = v j from ite_eq_right hji]
  obtain ⟨t, k, rfl, ht⟩ := split s
  have kp : 0 < k := by
    by_contra h
    obtain rfl : k = 0 := Nat.eq_zero_of_not_pos h
    rw [zero_nsmul, add_zero] at hs neg
    rw [ht] at neg
    exact neg.not_ge (hv.1 t n hs)
  rw [Multiset.map_add, Multiset.map_nsmul, map_singleton] at hs neg
  rw [sum_add, ht, sum_nsmul, sum_singleton, wi, nsmul_eq_mul] at neg
  exact ⟨k, kp, n, t, hs, by linarith only [neg]⟩

private lemma price_sum (hv : Minimal (Feasible root f) v) (s : Multiset ι) :
    Price root f v (s.map f).sum (s.map v).sum := by
  induction s using Multiset.induction with
  | empty =>
    rw [Multiset.map_zero, sum_zero, Multiset.map_zero, sum_zero]
    intro ε hp
    exact ⟨1, Nat.one_pos, 0, 0, by simpa [one_nsmul] using single (0 : S), by simpa using hp.le⟩
  | cons i s ih =>
    rw [map_cons, sum_cons, map_cons, sum_cons]
    exact Price.add (price_single hv i) ih

private lemma move_minimal (hv : Minimal (Feasible root f) v)
    {s t : Multiset ι} (h : GradesTo (s.map f).sum (t.map f)) :
    (s.map v).sum ≤ (t.map v).sum := by
  apply le_of_forall_pos_le_add
  intro ε hp
  obtain ⟨k, hk, n, u, hu, hul⟩ := price_sum hv s ε hp
  have ok := hv.1 (u + k • t) n (by
    rw [Multiset.map_add, Multiset.map_nsmul]
    exact hu.graft h)
  rw [Multiset.map_add, Multiset.map_nsmul, sum_add, sum_nsmul, nsmul_eq_mul] at ok
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k:ℝ) by exact_mod_cast hk)
  linarith only [hul, ok]

variable (f) in
def Monotone (v : ι → ℝ) : Prop :=
  ∀ (s t : Multiset ι), GradesTo (s.map f).sum (t.map f) →
    (s.map v).sum ≤ (t.map v).sum

lemma Monotone.le_of_eq (h : Monotone f v) {i j : ι} (hij : f i = f j) :
    v i ≤ v j := by
  simpa using h {i} {j} (by simpa [hij] using single (f j))

lemma Monotone.eq_of_eq (h : Monotone f v) {i j : ι} (hij : f i = f j) :
    v i = v j :=
  le_antisymm (h.le_of_eq hij) (h.le_of_eq hij.symm)

lemma Monotone.pencil (h : Monotone f v) {i j k : ι} (s : Splits (f i + f i) (f j) (f k)) :
    v i + v i ≤ v j + v k := by
  simpa using h ({i} + {i}) ({j} + {k}) (by simpa using two s)

theorem separation [Zero ι]
    (hr : ∀ i, Reaches (f 0) f i) {c : ι → ℝ}
    (hz : c 0 = 0) (hc : Feasible (f 0) f c) :
    ∃ v ≤ c, v 0 = 0 ∧ Monotone f v := by
  obtain ⟨v, le, hv⟩ := minimal hr hc
  refine ⟨v, le, le_antisymm ((le 0).trans_eq hz) ?_, fun _ _ h => move_minimal hv h⟩

  simpa using hv.1 {0} 1 (by simpa only [map_singleton, one_nsmul] using single (f 0))

end GradesTo
end OAI.NumberTheory.BSD.RADCOM.C11
