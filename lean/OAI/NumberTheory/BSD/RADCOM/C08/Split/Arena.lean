module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Motion
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Sync

/-!
# Arena for bipartite tests

A venue of rows, columns, and edge auxiliaries. Labels equivariant
under finitary row and column permutations descend to their indicated
patches of rows (we need this on one or two rows).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Venue Exchange Filter
open scoped Classical

inductive Cell
  | row (i : ℕ)
  | col (k : ℕ)
  | aux (i k : ℕ)

instance : Countable Cell := by
  let f : Cell → ℕ ⊕ ℕ ⊕ ℕ × ℕ
    | .row i => .inl i
    | .col k => .inr (.inl k)
    | .aux i k => .inr (.inr (i, k))
  have h : Function.Injective f := by
    rintro (_|_|_) (_|_|_) h <;> simp_all [f]
  exact h.countable

namespace Cell

def index : Cell → ℕ
  | .row i => i
  | .col k | .aux _ k => k

def place (p q : Equiv.Perm ℕ) : Cell ↪ Cell where
  toFun
    | .row i => .row (p i)
    | .col k => .col (q k)
    | .aux i k => .aux (p i) (q k)
  inj' := by rintro (_|_|_) (_|_|_) <;> simp


private theorem interval (m n : ℕ) :
    ∃ p : Equiv.Perm ℕ, FinPerm p ∧ (∀ i, i < m → p i = i) ∧
      (∀ i, m ≤ i → i < n → n ≤ p i) := by
  let f (i : ℕ) :=
    if i < m then i
    else if i < m + n then i + n
    else if i < m + n + n then i - n
    else i
  have h : Function.Involutive f := by intro i; dsimp [f]; split_ifs <;> omega
  refine ⟨h.toPerm, ?_, ?_, ?_⟩
  · change f =ᶠ[atTop] id
    filter_upwards [eventually_ge_atTop (m + n + n)] with i hi
    dsimp [f]; split_ifs <;> omega
  · intro i hi; exact ite_eq_left hi
  · intro i hi hn; change n ≤ f i; dsimp [f]; split_ifs <;> omega

theorem away (m : ℕ) (s : Finset Cell) (h : ∀ i, i < m → row i ∉ s) :
    ∃ p q : Equiv.Perm ℕ, FinPerm p ∧ FinPerm q ∧ (∀ i, i < m → p i = i) ∧
      Disjoint s (s.map (place p q)) := by
  let n := s.sup index + 1
  have b {i} (hi : i ∈ s) : i.index < n := Nat.lt_succ_of_le (Finset.le_sup hi)
  obtain ⟨p, hp, fp, gp⟩ := interval m n
  obtain ⟨q, hq, -, gq⟩ := interval 0 n
  refine ⟨p, q, hp, hq, fp, Finset.disjoint_left.mpr ?_⟩
  intro i hi hmap
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hmap
  apply (b hi).not_ge
  cases j with
  | row j => exact gp j (not_lt.mp (fun e => h j e hj)) (b hj)
  | col k => exact gq k k.zero_le (b hj)
  | aux j k => exact gq k k.zero_le (b hj)

theorem point (i : ℕ) : ∃ p : Equiv.Perm ℕ, FinPerm p ∧ p 0 = i := by
  refine ⟨Equiv.swap 0 i, ?_, Equiv.swap_apply_left ..⟩
  unfold FinPerm
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop 0] with j hj hk
  exact Equiv.swap_apply_of_ne_of_ne hk.ne' hj.ne'

theorem pair {i j : ℕ} (e : i ≠ j) :
    ∃ p : Equiv.Perm ℕ, FinPerm p ∧ p 0 = i ∧ p 1 = j := by
  obtain ⟨p, hp, hi⟩ := point i
  refine ⟨p.trans (Equiv.swap (p 1) j), ?_, ?_, Equiv.swap_apply_left ..⟩
  · unfold FinPerm at *
    filter_upwards [hp, eventually_gt_atTop (p 1), eventually_gt_atTop j] with k hk h₁ h₂
    rw [Equiv.trans_apply, hk]
    exact Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne'
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
      (p.injective.ne (by decide)) (by rwa [hi]), hi]

end Cell

variable {C : Sheet}

def Cell.color (B H : C.Ob) : Cell → C.Ob
  | .row _ | .col _ => B
  | .aux .. => H

variable [C.Tensor] [C.Rectangle] [C.Length]

structure Arena (B H : C.Ob) where
  V : Venue C Cell
  eqn (i) : Cell.color B H i = V.w.obj {i}

namespace Arena
variable {B H : C.Ob}

theorem nonempty [VenueTask] [C.ProductLength] (tail : Tail C)
    (hb : 0 < B.rk) (hh : 0 < H.rk) : Nonempty (Arena B H) := by
  obtain ⟨V, e⟩ := VenueTask.countable (Cell.color B H)
    (by rintro (_|_|_); exact hb; exact hb; exact hh) tail
  exact ⟨⟨V, e⟩⟩

variable (A : Arena B H)

def r (i : ℕ) : A.V.Patch B := A.V.atOne (.row i) (A.eqn (.row i))
def c (k : ℕ) : A.V.Patch B := A.V.atOne (.col k) (A.eqn (.col k))
def h (i k : ℕ) : A.V.Patch H := A.V.atOne (.aux i k) (A.eqn (.aux i k))

@[wt] theorem rr {i j} (e : i ≠ j) : A.r i ♢ A.r j :=
  apart_atOne (by simpa)
@[wt] theorem cc {k l} (e : k ≠ l) : A.c k ♢ A.c l :=
  apart_atOne (by simpa)
@[wt] theorem rc (i k) : A.r i ♢ A.c k :=
  apart_atOne (by simp)
@[wt] theorem rh (i j k) : A.r i ♢ A.h j k :=
  apart_atOne (by simp)
@[wt] theorem ch (l i k) : A.c l ♢ A.h i k :=
  apart_atOne (by simp)
@[wt] theorem hh₁ {i j k l} (e : i ≠ j) : A.h i k ♢ A.h j l :=
  apart_atOne (by simp [e])
@[wt] theorem hh₂ {i j k l} (e : k ≠ l) : A.h i k ♢ A.h j l :=
  apart_atOne (by simp [e])

section
variable (p q : Equiv.Perm ℕ)

def motion : A.V.Shift where
  f := Cell.place p q
  keep i := by rw [← A.eqn, ← A.eqn]; cases i <;> rfl

theorem move_r (i) : (A.motion p q).move (A.r i) = A.r (p i) :=
  Shift.move_atOne ..

theorem move_c (k) : (A.motion p q).move (A.c k) = A.c (q k) :=
  Shift.move_atOne ..

theorem move_h (i k) : (A.motion p q).move (A.h i k) = A.h (p i) (q k) :=
  Shift.move_atOne ..

end

variable [C.ProductLength] [C.Complete] [Splitting C]
  {G : Type*} [MeasurableSpace G]

theorem point (L : ℕ → Label A.V.obj.End G)
    (eqv : ∀ p q, FinPerm p → FinPerm q → ∀ i,
      (A.motion p q).RelLab (L i) (L (p i))) :
    ∃ M : Label B.End G, ∀ i, (A.r i).incl.lab M = L i := by
  obtain ⟨M, e⟩ := fixed_lab (A.r 0) (L 0) (by
    intro s hs
    obtain ⟨p, q, hp, hq, fp, d⟩ := Cell.away 1 s (by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact Finset.disjoint_singleton_left.mp hs)
    have f := fp 0 (by decide)
    exact ⟨A.motion p q, by rw [move_r, f], d, by simpa only [f] using eqv p q hp hq 0⟩)
  refine ⟨M, fun i => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Cell.point i
  rw [← A.move_r p 1]
  apply ((A.motion p 1).relLab_cylinder _ _).uniq
  rw [e]
  exact eqv _ 1 hp EventuallyEq.rfl _

theorem pair (L : ℕ → ℕ → Label A.V.obj.End G)
    (eqv : ∀ p q, FinPerm p → FinPerm q → ∀ i j,
      (A.motion p q).RelLab (L i j) (L (p i) (p j))) :
    ∃ M : Label (B * B).End G, ∀ i j (_ : i ≠ j),
      (A.r i ⋈ A.r j).incl.lab M = L i j := by
  have : (0 : ℕ) ≠ 1 := by decide
  obtain ⟨M, e⟩ := fixed_lab (A.r 0 ⋈ A.r 1) (L 0 1) (by
    intro s hs
    obtain ⟨p, q, hp, hq, fp, d⟩ := Cell.away 2 s (by
      intro i hi
      apply Finset.disjoint_left.mp hs
      change Cell.row i ∈ ({Cell.row 0} : Finset Cell) ∪ {Cell.row 1}
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp)
    have f := fp 0 (by decide)
    have g := fp 1 (by decide)
    exact ⟨A.motion p q, by simp only [Shift.move_join, move_r, f, g],
      d, by simpa only [f, g] using eqv p q hp hq 0 1⟩)
  refine ⟨M, fun i j hij => ?_⟩
  obtain ⟨p, hp, rfl, rfl⟩ := Cell.pair hij
  have g := (A.motion p 1).relLab_cylinder (A.r 0 ⋈ A.r 1) M
  simp only [e, Shift.move_join, move_r] at g
  exact g.uniq (eqv p 1 hp EventuallyEq.rfl 0 1)

end Arena
end OAI.NumberTheory.BSD.RADCOM.Split
