module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic bounds along a carrier scale

See Conv.1. `K.Bd b x` is a growth bound `K^(b+o(1))` on the norm of `x`,
i.e., cost at least `-b`. `K.g.Dom x y` compares to a variable scale instead
of an exact power, still allowing subpower loss; `ordinary.Dom x y` is big-O
(in both, everything is along the ultrafilter, RHS real with absolute value).
Cost terminology is for actual (nonnegative) norms.
For the corresponding APIs see `Calc.Bounds`, `Calc.Dom`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- A scale going to infinity (normalized above 1). -/
structure Scale where
  val : ℋ ℝ
  one_lt [Cur] : 1 < val
  large (c : ℝ) : Ev (c ≤ val)

/-- Loss gauge: bound up to a constant, or up to subpower loss at scale K. -/
inductive Gauge where
  | ordinary
  | byScale (K : Scale)

export Gauge (ordinary)

/-- Loss gauge allowing subpowers of K. -/
def Scale.g (K : Scale) : Gauge := Gauge.byScale K

variable {E : ℋ (Type*)} [∀ [Cur], Norm E]

/-- `x` is dominated by `y` (norm ≤ absolute value, up to the allowed loss). -/
def Gauge.Dom (G : Gauge) (x : ℋ E) (y : ℋ ℝ) : Prop :=
  match G with
  | .ordinary => ∃ c : ℝ, Ev (‖x‖ ≤ c * |y|)
  | .byScale K => ∀ ε : ℝ, 0 < ε → Ev (‖x‖ ≤ K.val ^ ε * |y|)

namespace Scale

variable (K : Scale)

/-- Upper bound `K^(b+o(1))` on the norm of `x` (cost ≥ `-b`). -/
def Bd (b : ℝ) (x : ℋ E) : Prop :=
  ∀ c : ℝ, b < c → Ev (‖x‖ ≤ K.val ^ c)

/-- Lower bound `K^(b+o(1))` on the norm of `x` (cost ≤ `-b`). -/
def Lo (b : ℝ) (x : ℋ E) : Prop :=
  ∀ c : ℝ, c < b → Ev (K.val ^ c ≤ ‖x‖)

/-- Exact growth exponent `b` (cost = `-b`). -/
def Mag (b : ℝ) (x : ℋ E) : Prop := K.Bd b x ∧ K.Lo b x

/-- Moderate (cost > −∞). -/
def Modt (x : ℋ E) : Prop := ∃ b, K.Bd b x

/-- Negligible (cost = +∞). -/
def Negl (x : ℋ E) : Prop := ∀ b, K.Bd b x

theorem pos [Cur] : 0 < K.val := lt_trans zero_lt_one K.one_lt

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
