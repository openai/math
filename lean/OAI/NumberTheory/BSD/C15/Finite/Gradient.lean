module

public import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
public import OAI.NumberTheory.BSD.C15.Mixed.Energy
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.FMat.Vec
import OAI.NumberTheory.BSD.AG.Widths.Scale
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open FMat

/-- Completion of the square for the width decrement. -/
theorem outer_center_dec (x y : MarkRow) (c : ℚ) {m d : ℚ} (h : m-d ≠ 0) :
    m • outer (x - c • y) - d • outer x =
    (m-d) • outer (x - (m*c/(m-d)) • y) + (-m*d*c^2/(m-d)) • outer y := by
  simp only [outer_sub, outer_smul_of_trivial, crossW_smul_right]
  simp only [smul_sub, smul_add, smul_smul]
  rw [sub_right_comm, add_sub_right_comm, ← sub_smul,
    mul_div_cancel₀ (m*c) h, sub_add_eq_add_sub, add_assoc, ← add_smul,
    show (m-d) * (m*c/(m-d))^2 + -m*d*c^2/(m-d) = m*c^2 by field_simp; ring]

namespace Mixed.Pair

/-- The center of a translated line after width decrement. -/
theorem Valid.center_dec {p : Pair} (hp : p.Valid) (c : ℚ)
    {m d : ℚ} (h : 0 < m-d) :
    ((p.line c m).dec (d • p.z.sq)).Center (fun _ => m-d)
      (fun _ => (m*c/(m-d)) • p.u.row)
      ((-m*d*c^2/(m-d)) • p.u.sq) where
  toFrame := hp.toFrame
  pos _ _ := h
  pts _ _ := hp.urow.qsmul _
  aux := hp.outer_u hp.urow _
  form := by
    rw [Shape.dec_z, line_z, Finset.sum_singleton]
    exact outer_center_dec _ _ c h.ne'

/-- Gradient of shapes along the ladder. Zero is the initial line definitionally. -/
def rung (p : Pair) (c : ℚ) (m i : ℕ) : Shape :=
  { p.line c m with w := match i with
    | 0 => (p.line c m).w
    | _+1 => (p.line c m).w - (i:ℚ) • p.z.sq }

variable (p : Pair) (c : ℚ) (m i j : ℕ)

theorem rung_zero : p.rung c m 0 = p.line c m := rfl

theorem rung_dec : p.rung c m i = (p.line c m).dec ((i:ℚ) • p.z.sq) := by
  cases i with
  | zero => rw [rung_zero, Nat.cast_zero, zero_smul, Shape.dec_zero]
  | succ => rfl

theorem rung_dec_rung :
    (p.rung c m i).dec (((j:ℚ) - i) • p.z.sq) = p.rung c m j := by
  rw [rung_dec, rung_dec, Shape.dec_dec, ← add_smul, add_sub_cancel]

variable {p}

theorem Valid.rung_unary (hp : p.Valid) :
    (p.rung c m i).Unary p.z ((m:ℚ)-i) := by
  rw [rung_dec]
  exact (hp.unary c _).dec _

theorem Valid.rung_step (hp : p.Valid) :
    (p.rung c m j).Step (p.rung c m i) (((j:ℚ) - i) • p.z.sq) := by
  rw [← rung_dec_rung _ _ _ i]
  have h := hp.rung_unary c m i
  exact Shape.Step.dec h.toValid (h.sq _)

variable {m i}

theorem Valid.rung_energy (hp : p.Valid) (X : Case) (hm : 0 < m) (hi : 2*i ≤ m) :
    ∃ w g U, (p.rung c m i).Center w g U ∧ -((c:ℝ)^2 * m) ≤ energy X U := by
  have h : 0 < (m:ℚ)-i := sub_pos.mpr (by exact_mod_cast show i < m by omega)
  rw [rung_dec]
  refine ⟨_, _, _, hp.center_dec c h, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul, energy_row, smul_eq_mul, mul_one]
  rw [← Rat.cast_natCast (α := ℝ), ← Rat.cast_pow, ← Rat.cast_mul, ← Rat.cast_neg, Rat.cast_le]
  rw [le_div_iff₀ h]
  calc
    _ ≤ -(c ^ 2 * m) * (i : ℚ) := by
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
      rw [le_sub_iff_add_le, ← two_mul]
      exact_mod_cast hi
    _ = _ := by ring

end Mixed.Pair
end OAI.NumberTheory.BSD
