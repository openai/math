module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade.ReflectWallRecordFees

/-!
# Modes for wall records

ADn1, smooth (`smooth = true`) or high finite regularity. For `k`
budgeted in advance, even `k+1` orders of stresses are available in
uniform norms, in both modes. In smooth mode recordings admit all
orders locally but must avoid the scar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section

open scoped PayGrade

open scoped ContDiff

structure Mode where
  smooth : Bool
  k : ℕ

/-- Input regularity on visible collapse, sufficient for both modes. -/
def price (k : ℕ) : ℕ := k + 10 ^ 40 + 1000 + 10 ^ 40 * k

namespace Mode

variable (M : Mode)

noncomputable section

/-- Smooth, or finite level. -/
def level (n : ℕ) : ℕ∞ω := if M.smooth then ∞ else n

def w : ℕ := M.k + 1000

/-- Output geometry. -/
def wall : ℕ∞ω := M.level M.w

/-- Output signals. -/
def reg : ℕ∞ω := M.level (M.k + 1)

def Allows (n : ℕ) : Prop := (n : ℕ∞ω) ≤ M.reg

/-- Through regularity used for experiment setup, for both modes. -/
def order : ℕ := 10^22 * M.w

end
end Mode

attribute [fees] Mode.w Mode.level Mode.reg Mode.wall Mode.Allows Mode.order price

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
