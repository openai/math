module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic

/-!
# Mixed placements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

open P2

/-- Placement on one axis. -/
@[ext] structure Dock where
  logLen : ℝ
  left : ℝ
  nonneg : 0 ≤ left
  upper : left + Real.exp logLen ≤ 1

namespace Dock

variable (p : Dock)

def len : ℝ := Real.exp p.logLen
def cost : ℝ := -p.logLen
def right : ℝ := p.left + p.len

theorem len_pos : 0 < p.len := Real.exp_pos _

theorem len_le : p.len ≤ 1 :=
  (le_add_of_nonneg_left p.nonneg).trans p.upper

theorem logLen_nonpos : p.logLen ≤ 0 := Real.exp_le_one_iff.mp p.len_le

theorem cost_nonneg : 0 ≤ p.cost := neg_nonneg.mpr p.logLen_nonpos

theorem abs_logLen : |p.logLen| = p.cost := abs_of_nonpos p.logLen_nonpos

theorem left_lt_right : p.left < p.right := lt_add_of_pos_right _ p.len_pos

theorem right_le : p.right ≤ 1 := p.upper

theorem left_lt : p.left < 1 := p.left_lt_right.trans_le p.right_le

theorem inv_len : p.len⁻¹ = Real.exp p.cost := (Real.exp_neg _).symm

theorem exp_le_len {t : ℝ} (h : p.cost ≤ t) : Real.exp (-t) ≤ p.len :=
  Real.exp_le_exp.mpr (neg_le.mp h)

def full : Dock := ⟨0, 0, le_rfl, by simp⟩

instance : Inhabited Dock := ⟨full⟩

@[simp] theorem full_logLen : full.logLen = 0 := rfl
@[simp] theorem full_left : full.left = 0 := rfl
@[simp] theorem full_len : full.len = 1 := Real.exp_zero
@[simp] theorem full_cost : full.cost = 0 := neg_zero
@[simp] theorem full_right : full.right = 1 := by simp [right]

variable (R : Realization)

def F : Pole := R.b • Pole.atBase (.finite (ratPlace ⟨2, Nat.prime_two⟩))

def offset : Pole := p.left • (R.ref - F R)

/-- The scaled reference pole. -/
def pole : Pole := p.len • R.ref + p.offset R

lemma pole_eq : p.pole R = p.right • R.ref - p.left • F R := by
  rw [pole, offset, right, add_smul, smul_sub]
  abel

@[simp] lemma full_offset : full.offset R = 0 := by simp [offset]
@[simp] lemma full_pole : full.pole R = R.ref := by simp [pole]

end Dock

namespace Place

variable (p : Place) (i : ℝ)

def dock : Dock := ⟨p.logLen, p.left i, p.nonneg i, p.upper i⟩

@[simp] lemma logLen_dock : (p.dock i).logLen = p.logLen := rfl
@[simp] lemma left_dock : (p.dock i).left = p.left i := rfl
@[simp] lemma len_dock : (p.dock i).len = p.len := rfl
@[simp] lemma right_dock : (p.dock i).right = p.right i := rfl
@[simp] lemma cost_dock : (p.dock i).cost = p.cost := rfl
@[simp] lemma full_dock : full.dock = fun _ => Dock.full := rfl

end Place

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
