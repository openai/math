module

public import OAI.NumberTheory.Langlands.RankedInterval
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Finite chains

A chain includes both endpoints bottom and top, and may have repetitions.
Used for grid energies, finite test scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A finite chain of cuts, including endpoints. -/
@[ext] structure FlagChain (L : Type*) [Preorder L] [BoundedOrder L] (n : ℕ) where
  cut : Fin (n+1) → L
  mono : Monotone cut
  cut_zero : cut 0 = ⊥
  cut_last : cut (Fin.last n) = ⊤

namespace FlagChain

variable {n : ℕ} {L : Type*}

section Cuts
variable [Preorder L] [BoundedOrder L] (C : FlagChain L n)

attribute [simp] cut_zero cut_last

/-- Left endpoint of a step. -/
def lo (i : Fin n) : L := C.cut i.castSucc

/-- Right endpoint of a step. -/
def hi (i : Fin n) : L := C.cut i.succ

theorem le (i : Fin n) : C.lo i ≤ C.hi i := C.mono (Nat.le_succ _)

variable {i j : Fin n}

theorem lo_mono : Monotone C.lo := fun _ _ h => C.mono h
theorem hi_mono : Monotone C.hi := fun _ _ h => C.mono (Nat.succ_le_succ h)

theorem hi_le_lo (h : i < j) : C.hi i ≤ C.lo j := C.mono h

/-- The subquotient at step i. -/
abbrev Cell (i : Fin n) := RankIcc (C.le i)

/-- The trivial chain. -/
def one : FlagChain L 1 where
  cut i := if i = 0 then ⊥ else ⊤
  mono i j h := by fin_cases i <;> fin_cases j <;> simp_all
  cut_zero := rfl
  cut_last := rfl

@[simp] theorem lo_one : (one : FlagChain L 1).lo 0 = ⊥ := rfl
@[simp] theorem hi_one : (one : FlagChain L 1).hi 0 = ⊤ := rfl

/-- The binary chain through a cut. -/
def two (x : L) : FlagChain L 2 where
  cut i := if i = 0 then ⊥ else if i = 1 then x else ⊤
  mono i j h := by fin_cases i <;> fin_cases j <;> simp_all
  cut_zero := rfl
  cut_last := rfl

@[simp] theorem cut_two_one (x : L) : (two x).cut 1 = x := rfl
@[simp] theorem lo_two_zero (x : L) : (two x).lo 0 = ⊥ := rfl
@[simp] theorem lo_two_one (x : L) : (two x).lo 1 = x := rfl
@[simp] theorem hi_two_zero (x : L) : (two x).hi 0 = x := rfl
@[simp] theorem hi_two_one (x : L) : (two x).hi 1 = ⊤ := rfl

/-- Map a chain. -/
def map {M : Type*} [Preorder M] [BoundedOrder M]
    (f : L → M) (hm : Monotone f) (hb : f ⊥ = ⊥) (ht : f ⊤ = ⊤) :
    FlagChain M n where
  cut i := f (C.cut i)
  mono := hm.comp C.mono
  cut_zero := by rw [cut_zero, hb]
  cut_last := by rw [cut_last, ht]

variable {M : Type*} [Preorder M] [BoundedOrder M] {f : L → M}

@[simp] theorem cut_map {hm hb ht} (k) : (C.map f hm hb ht).cut k = f (C.cut k) := rfl
@[simp] theorem lo_map {hm hb ht} (k) : (C.map f hm hb ht).lo k = f (C.lo k) := rfl
@[simp] theorem hi_map {hm hb ht} (k) : (C.map f hm hb ht).hi k = f (C.hi k) := rfl

variable {A : Type*} [AddCommGroup A]

theorem sum_sub_succ (v : Fin (n + 1) → A) :
    ∑ i : Fin n, (v i.succ - v i.castSucc) = v (Fin.last _) - v 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm, ← Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, add_comm]

/-- Telescope over a chain. -/
theorem sum_sub (v : L → A) :
    ∑ i, (v (C.hi i) - v (C.lo i)) = v ⊤ - v ⊥ := by
  simpa only [hi, lo, cut_last, cut_zero] using sum_sub_succ (fun i => v (C.cut i))

end Cuts

section Rank
variable [Lattice L] [BoundedOrder L] [Ranked L] (C : FlagChain L n)

/-- Mass (rank) of a step. -/
def mass (i : Fin n) : ℝ := rk (C.hi i) - rk (C.lo i)

theorem mass_nonneg (i) : 0 ≤ C.mass i := sub_nonneg.mpr (rk_mono (C.le i))

theorem mass_pos {i} : 0 < C.mass i ↔ C.lo i < C.hi i :=
  ⟨fun h => lt_of_le_of_ne (C.le i) (ne_of_apply_ne rk (sub_pos.mp h).ne),
   fun h => sub_pos.mpr (rk_strictMono h)⟩

theorem rk_top_cell (i) : rk (⊤ : C.Cell i) = C.mass i := rfl

theorem rk_cut_cell (i) (x : L) :
    rk (RankIcc.cut (C.le i) x) = rk (x ⊓ C.hi i) - rk (x ⊓ C.lo i) := by
  rw [RankIcc.rk_eq, RankIcc.val_cut]
  have h := rk_sup_add_rk_inf (x ⊓ C.hi i) (C.lo i)
  rw [inf_assoc, inf_eq_right.mpr (C.le i)] at h
  rw [sub_eq_sub_iff_add_eq_add, h]

theorem sum_rk_cut' (x : L) : ∑ i, rk (RankIcc.cut (C.le i) x) = rk x - rk (⊥ : L) := by
  simpa only [rk_cut_cell, inf_top_eq, inf_bot_eq] using C.sum_sub (fun a => rk (x ⊓ a))

end Rank

variable [CompleteLattice L] [Ranked L] [CutOK L] (C : FlagChain L n)

theorem sum_mass : ∑ i, C.mass i = rk (⊤ : L) := by
  simpa only [mass, rk_bot, sub_zero] using C.sum_sub rk

theorem sum_rk_cut (x : L) : ∑ i, rk (RankIcc.cut (C.le i) x) = rk x := by
  rw [sum_rk_cut', rk_bot, sub_zero]

end FlagChain

end OAI.NumberTheory.Langlands
