module

public import OAI.NumberTheory.BSD.Case
public import OAI.NumberTheory.BSD.C14.Scale

/-!
# Row of horizontal coordinates

For a given axis, the recurrence will use d horizontal coordinates with
independently chosen centers. Here we give the basic data structure for
such a row and arrange sufficient spacing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness

/-- Coordinate data for one axis. Slot zero reserved for the final output. -/
structure Row (X : Case) (u : Param) where
  dir : Fin X.a
  z : Fin u.d ↪ ℕ
  b : Fin u.d → ℚ
  z_ne (j) : z j ≠ 0

namespace Row

private theorem sparse_aux (n : ℕ) (e : Fin n → ℤ) (he : ∀ j, |e j| ≤ 1)
    (h : (∑ j, e j * 2 ^ j.val) = 0) : ∀ j, e j = 0 := by
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ,
      ← mul_assoc, ← Finset.sum_mul] at h
    have h0 := abs_le.mp (he 0)
    have k : (∑ i : Fin n, e i.succ * 2 ^ i.val) = 0 := by omega
    exact Fin.cases (by omega) (ih (fun i => e i.succ) (fun i => he i.succ) k)

/-- Arrange that every positive integral multiple of an edge center is
a large integer. -/
theorem exists_spaced (X : Case) (u : Param) (i : Fin X.a) (R : ℝ) :
    ∃ row : Row X u, row.dir = i ∧
      ∀ e : Fin u.d → ℤ, IsEdge e →
      ∀ M : ℕ, 0 < M →
      ∃ c : ℤ, (c : ℚ) = M * ∑ j, e j * row.b j ∧ R ≤ |(c : ℝ)| := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  let z : Fin u.d ↪ ℕ := ⟨fun j => j.val + 1, fun _ _ h => Fin.ext (Nat.succ.inj h)⟩
  refine ⟨⟨i,z,fun j => 2 ^ j.val * N,fun _ => Nat.succ_ne_zero _⟩, rfl, ?_⟩
  intro e he M hM
  let a : ℤ := ∑ j, e j * 2 ^ j.val
  have ha : a ≠ 0 := fun h => he.2 (funext (sparse_aux _ _ he.1 h))
  refine ⟨M * a * N, ?_, hN.le.trans ?_⟩
  · change _ = M * ∑ j, (e j : ℚ) * (2 ^ j.val * N)
    simp only [← mul_assoc, ← Finset.sum_mul, a]
    push_cast
    rfl
  · rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    apply le_mul_of_one_le_left (Nat.cast_nonneg N)
    exact_mod_cast Int.one_le_abs (mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') ha)

end Row
end OAI.NumberTheory.BSD.C14
