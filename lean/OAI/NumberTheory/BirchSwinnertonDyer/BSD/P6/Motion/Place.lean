module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Placement of the axes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

/-- Placement. Common length `exp logLen`; on axis i the placed
endpoints are `left i`, `left i + exp logLen`. The choice of only
finitely many active axes will come later. Here we allow placement
data even on unused axes (and allow boundary placements). -/
@[ext]
structure Place where
  logLen : ℝ
  left : ℝ → ℝ
  nonneg i : 0 ≤ left i
  upper i : left i + Real.exp logLen ≤ 1

namespace Place
variable (p : Place)

def len : ℝ := Real.exp p.logLen

def right (i : ℝ) : ℝ := p.left i + p.len

def cost : ℝ := -p.logLen

theorem len_pos : 0 < p.len := Real.exp_pos _

theorem len_le : p.len ≤ 1 :=
  (le_add_of_nonneg_left (p.nonneg 0)).trans (p.upper 0)

theorem logLen_nonpos : p.logLen ≤ 0 := Real.exp_le_one_iff.mp p.len_le

theorem cost_nonneg : 0 ≤ p.cost := neg_nonneg.mpr p.logLen_nonpos

theorem abs_logLen : |p.logLen| = p.cost := abs_of_nonpos p.logLen_nonpos

theorem left_lt_right (i : ℝ) : p.left i < p.right i :=
  lt_add_of_pos_right _ p.len_pos

theorem right_le (i : ℝ) : p.right i ≤ 1 := p.upper i

theorem left_lt (i : ℝ) : p.left i < 1 := (p.left_lt_right i).trans_le (p.right_le i)

theorem inv_len : p.len⁻¹ = Real.exp p.cost := (Real.exp_neg _).symm

theorem exp_le_len {t : ℝ} (h : p.cost ≤ t) : Real.exp (-t) ≤ p.len :=
  Real.exp_le_exp.mpr (neg_le.mp h)

/-- Full placement. -/
def full : Place where
  logLen := 0
  left _ := 0
  nonneg _ := le_rfl
  upper _ := by simp

instance : Inhabited Place := ⟨full⟩

@[simp] theorem full_logLen : full.logLen = 0 := rfl

@[simp] theorem full_left (i : ℝ) : full.left i = 0 := rfl

@[simp] theorem full_len : full.len = 1 := Real.exp_zero

@[simp] theorem full_cost : full.cost = 0 := neg_zero

@[simp] theorem full_right (i : ℝ) : full.right i = 1 := by simp [right]

end Place

/-- Placement chamber with a positive lower bound on placement length. -/
abbrev Cab (t : ℝ) := {p : Place // p.cost ≤ t}

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
