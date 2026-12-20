module

public import OAI.NumberTheory.EllipticRank.Geo.Stage
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

inductive Hue where | red | blue | mark | fog
  deriving DecidableEq, Repr

open Hue

instance : Fintype Hue where
  elems := {red, blue, mark, fog}
  complete x := by cases x <;> simp

def Hue.sum {α : Type*} [Add α] (f : Hue → α) :=
  f red + f blue + f mark + f fog

theorem Hue.bump {α : Type*} [AddCommSemigroup α] {f g : Hue → α}
    {i : Hue} {a : α} (hoff : ∀ j, j ≠ i → g j = f j)
    (hon : g i = f i + a) : sum g = sum f + a := by
  cases i <;> simp [sum,hon,hoff] <;> ac_rfl

@[simp] theorem hue_card : Fintype.card Hue = 4 := by decide

namespace Stage

variable (p : Stage)

def full : Hue → ℕ
  | red => p.w
  | blue => 47 * p.w
  | mark => p.marker
  | fog => p.spec

theorem full_lo (i) : p.w ≤ p.full i := by cases i <;> simp only [full] <;> grows
theorem full_hi (i) : p.full i ≤ p.spec := by cases i <;> simp only [full] <;> grows
theorem full_mark {i} (hi : i ≠ fog) : p.full i ≤ p.marker := by
  cases i; · simp only [full]; grows
  · simp only [full]; grows
  · exact le_rfl
  · contradiction

@[scoped lcash_rule] theorem cast_full (i) :
    (p.w : ℝ) ≤ p.full i ∧ (p.full i : ℝ) ≤ p.spec :=
  ⟨by exact_mod_cast p.full_lo i, by exact_mod_cast p.full_hi i⟩

theorem full_pos (i) : 0 < p.full i := by grows

end Stage

/-- Count data, hitting at least one non-fog maximum. -/
@[ext] structure Shape (p : Stage) where
  n : Hue → ℕ
  le (i) : n i ≤ p.full i
  hit : ∃ i, i ≠ fog ∧ n i = p.full i

namespace Shape

open scoped Stage
variable {p : Stage} (s : Shape p)

@[scoped lcash_rule lhs] theorem bound (i) : (s.n i : ℝ) ≤ p.spec := by
  exact_mod_cast (s.le i).trans (p.full_hi i)

@[scoped lcash_rule lhs] theorem red_bound : (s.n red : ℝ) ≤ p.w := by exact_mod_cast s.le red
@[scoped lcash_rule lhs] theorem blue_bound : (s.n blue : ℝ) ≤ 47*p.w := by exact_mod_cast s.le blue
@[scoped lcash_rule lhs] theorem mark_bound : (s.n mark : ℝ) ≤ p.marker := by exact_mod_cast s.le mark

theorem w_le : p.w ≤ Hue.sum s.n := by
  obtain ⟨i,hi,h⟩ := s.hit
  apply (p.full_lo i).trans
  rw [← h]
  unfold Hue.sum
  cases i <;> omega

/-- Emitted bits, including fog, not counting catalysts. -/
def bits := Hue.sum s.n - p.w

theorem bits_add : s.bits + p.w = Hue.sum s.n := Nat.sub_add_cancel s.w_le

def finish (i : Hue) : Shape p where
  n := Function.update s.n i (p.full i)
  le j := by
    by_cases h : j = i
    · simp [h]
    simpa [h] using s.le j
  hit := by
    obtain ⟨j,hj,he⟩ := s.hit
    exact ⟨j,hj,by by_cases h : j = i <;> simp [h,he]⟩

open scoped Classical in
/-- Erase one count if feasible. -/
def erase (i : Hue) : Shape p :=
  let n := Function.update s.n i 0
  if h : ∃ j, j ≠ fog ∧ n j = p.full j then {
    n
    le j := by
      by_cases hj : j = i
      · simp [n,hj]
      simpa [n,hj] using s.le j
    hit := h
  } else s

theorem erase_off (i j) (h : j ≠ i) : (s.erase i).n j = s.n j := by
  unfold erase; dsimp; split <;> simp [h]

private theorem erases (i) (hi : s.n i < p.full i ∨ i = fog) :
    (s.erase i).n i = 0 := by
  obtain ⟨j,hj,h⟩ := s.hit
  have hj' : j ≠ i := by rintro rfl; rcases hi with hi | hi; exact hi.ne h; contradiction
  unfold erase
  dsimp
  rw [dite_eq_left ⟨j,hj,by simp [hj', h]⟩]
  simp

@[simp] theorem erase_fog : (s.erase fog).n fog = 0 := erases s fog (.inr rfl)

theorem erase_self (i) (hi : s.n i < p.full i) : (s.erase i).n i = 0 :=
  erases s i (.inl hi)

/-- Move: advance one count (possibly by zero). -/
structure Move (t : Shape p) (i : Hue) (k : ℕ) : Prop where
  off (j) : j ≠ i → t.n j = s.n j
  on : t.n i = s.n i + k

theorem finish_move (i) : s.Move (s.finish i) i (p.full i - s.n i) where
  off _ h := Function.update_of_ne h _ _
  on := (Function.update_self ..).trans (Nat.add_sub_of_le (s.le i)).symm

theorem fog_move : (s.erase fog).Move s fog (s.n fog) where
  off j h := (s.erase_off _ j h).symm
  on := by simp

variable {s t : Shape p} {i : Hue} {k : ℕ}

theorem Move.bits (h : s.Move t i k) : t.bits = s.bits + k := by
  have e := Hue.bump h.off h.on
  have := t.bits_add
  have := s.bits_add
  omega

theorem Move.le (h : s.Move t i k) : s.n i + k ≤ p.full i := h.on ▸ t.le i

theorem Move.lt (h : s.Move t i k) (hk : 0 < k) : s.n i < p.full i := by
  have := h.le; omega

theorem Move.k_le (h : s.Move t i k) : k ≤ p.spec :=
  (Nat.le_add_left _ _).trans (h.le.trans (p.full_hi i))

theorem Move.zero (h : s.Move t i 0) : t = s := by
  ext j
  by_cases hj : j = i
  · simp [hj,h.on]
  · exact h.off j hj

end Shape
end OAI.NumberTheory.EllipticRank.Geo
