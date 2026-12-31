module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLeaflet

/-!
# Addresses for activation

Each wing of an active pen can claim five tasks per step: two in an optical
correction, three in a physical correction. We assign batch numbers to them,
in a range reserved for this purpose. One optical task uses a hot (charged)
marker, the others are neutral. In the physical correction there is also
a claim for softness in the bed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

set_option backward.isDefEq.respectTransparency.types false in
inductive Task
  /-- The charged marker of the optical correction. -/
  | heat
  /-- The accompanying neutral optical correction. -/
  | aim
  /-- Physical correction transaction for vacuum. -/
  | vac
  /-- Physical correction solo. -/
  | iso
  /-- Physical correction for optics. -/
  | cool
  deriving DecidableEq, Fintype

namespace Task

def solo : Task → Bool
  | iso => true
  | _ => false

/-- True in an optical correction. -/
def brush : Task → Bool
  | heat | aim => true
  | _ => false

def band : Task → ℕ
  | heat => 15
  | aim => 17
  | vac | iso => 19
  | cool => 21

theorem band_bounds (t : Task) : 15 ≤ t.band ∧ t.band ≤ 21 := by
  cases t <;> decide

theorem odd (t : Task) : t.band % 2 = 1 := by
  cases t <;> decide

theorem inj {s t : Task} (h : s.band = t.band) (h' : s.solo = t.solo) : s = t := by
  cases s <;> cases t <;> first | rfl | contradiction

end Task

variable [Request] [Design] [Forecast]

structure Addr (y : Year) where
  step : Fin y.steps
  wing : Bool
  task : Task
  deriving DecidableEq, Fintype

abbrev Batch (y : Year) := Bool × Fin (Pen.Print.size y.menu)

def reserved (y : Year) (b : Batch y) : Prop :=
  15 * y.steps ≤ b.2.val ∧ b.2.val < 30 * y.steps

namespace Addr

variable {y : Year}

def band (a : Addr y) : ℕ := a.task.band + a.wing.toNat

theorem band_bounds (a : Addr y) : 15 ≤ a.band ∧ a.band ≤ 22 := by
  unfold band
  exact ⟨a.task.band_bounds.1.trans (Nat.le_add_right ..),
    Nat.add_le_add a.task.band_bounds.2 (Bool.toNat_le _)⟩

def index (a : Addr y) : ℕ := a.band * y.steps + a.step.val

theorem index_lt (a : Addr y) : a.index < 30 * y.steps :=
  calc
    a.index < a.band * y.steps + y.steps := Nat.add_lt_add_left a.step.isLt _
    _ = (a.band+1) * y.steps := (Nat.succ_mul ..).symm
    _ ≤ 30 * y.steps := Nat.mul_le_mul_right _ (Nat.succ_le_succ (a.band_bounds.2.trans (by decide : 22 ≤ 29)))

def batch (a : Addr y) : Batch y :=
  (a.task.solo, ⟨a.index, a.index_lt.trans_le (Nat.mul_le_mul_right _ (by decide : 30 ≤ 32))⟩)

theorem reserved (a : Addr y) : reserved y a.batch :=
  ⟨(Nat.mul_le_mul_right _ a.band_bounds.1).trans (Nat.le_add_right ..), a.index_lt⟩

theorem not_last (a : Addr y) : a.batch.2.val + 1 ≠ Pen.Print.size y.menu := by
  have ha := a.step.isLt
  have hb := a.index_lt
  change a.index + 1 ≠ 32 * y.steps
  omega

theorem not_muted (a : Addr y) : Pen.muted a.batch = false := by
  simp [Pen.muted, a.not_last]

theorem step_index (a : Addr y) : a.index % y.steps = a.step.val := by
  rw [index, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt a.step.isLt,
    Nat.mod_eq_of_lt a.step.isLt]

theorem batch_injective : Function.Injective (batch (y := y)) := by
  intro a b h
  have hi : a.index = b.index := congrArg (fun z => z.2.val) h
  have hs : a.step.val = b.step.val := by rw [← step_index, ← step_index, hi]
  rw [index, index, hs] at hi
  have hb : a.band = b.band := Nat.eq_of_mul_eq_mul_right (Fin.pos a.step) (Nat.add_right_cancel hi)
  unfold band at hb
  have hn : a.wing.toNat = b.wing.toNat := by
    have := a.task.odd
    have := b.task.odd
    have := Bool.toNat_le a.wing
    have := Bool.toNat_le b.wing
    omega
  rw [hn] at hb
  have ht : a.task = b.task := Task.inj (Nat.add_right_cancel hb) (congrArg Prod.fst h)
  have aux : ∀ c d : Bool, c.toNat = d.toNat → c = d := by decide
  exact congr (congrArg₂ Addr.mk (Fin.ext hs) (aux _ _ hn)) ht

end Addr

/-- Reserved addresses have no initial programs. -/
def Reserve [Zoom] (y : Year) (f : Pen.Ink K KC) : Prop :=
  ∀ l : (Pen.Print.staff y.menu).Lane, reserved y ((Pen.Print.staff y.menu).batch l) →
    ∀ e t, f l e t = 0

/-! ### Widths and salaries -/

/-- Hot task labels. -/
abbrev Keys (y : Year) := Year.Cell × Bool × Fin y.steps

abbrev Rate (y : Year) := Keys y → ℤ

/-- Spatial width at step h. -/
def radial (y : Year) (j : Year.Rank) (h : ℕ) : ℝ := y.aim j 150000 + h * y.step

/-- Angular width at step h. -/
def angular (y : Year) (j : Year.Rank) (h : ℕ) : ℝ := y.aim j 10000 + h * y.step

/-- Small width fee. -/
def tiny (y : Year) : ℝ := y.x / y.menu.v 244.8

/-- Assigned aperture. -/
def aperture (y : Year) (j : Year.Rank) (k : Keys y) : ℝ :=
  angular y j k.2.2.val + y.step / 4

def wage (y : Year) (j : Year.Rank) (d : ℝ) : Task → ℝ
  | .heat => d/2 - 24 * y.p j - y.x * c 157
  | .aim => d - 24 * y.p j - y.x * c 157
  | .vac | .cool => d - 24 * y.p j - y.x * c 166
  | .iso => d - 2 * y.fare j false true - y.x * c 166

def softWage (y : Year) (d : ℝ) : ℝ := d - y.x * c 166

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
