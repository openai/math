module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseInlet
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear

/-!
# Correction: estimates and conventions

The `Close` namespace uses these conventions for estimates:
* `H` Sobolev, `F` hybrid weight, `HX` metric ball,
* `Jet` pointwise derivative bounds, `Full` all such,
* `run` to unify single-state and secant estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

-- Performance: fast instances in this and downstream modules.

open scoped Accelerate FastAdditive FastGear

@[expose] public section
noncomputable section

open scoped StableAttractors.Price

attribute [local instance] Run.curr

/-- Nominal order. -/
def m [Cut] : ℝ := baseReg

def β [Cut] : ℝ := Uexp - 1

/-- Power of the reference frequency. -/
abbrev powN [Trial] (e : ℝ) := freq ^ e

/-- Correction budget. -/
abbrev R [Trial] := powN radExp

/-- Top or Lipschitz level. -/
def Level [Cut] (j : ℝ) : Prop := j = m ∨ j = m-1

/-- Ultra cutoff (dyadic), comparable with `N^(1+β)`. -/
def U [Cut] [Trial] := DSS.level Ktop

set_option backward.isDefEq.respectTransparency.types false in
inductive Probe
  | atLeft | atRight | slope
  deriving Fintype, Inhabited

/-- Test at an endpoint or by divided difference (d is a nominal distance between inputs). -/
def run {Y : Type} [Sub Y] [SMul ℝ Y] (d : ℝ) (i : Probe) (f : Bool → Y) : Y :=
  match i with
  | .atLeft => f false
  | .atRight => f true
  | .slope => d⁻¹ • (f true - f false)

abbrev fd {Y : Type} [Sub Y] [SMul ℝ Y] (d : ℝ) (x y : Y) : Y :=
  d⁻¹ • (x-y)

section

variable [Run]
variable {Y : Type} [Gear Y]

/-- Sobolev norm bound with subpower losses. -/
structure H (s : ℝ) (f : ℋ Y) (r : ℋ ℝ) : Prop where
  has : Ev (Gear.Has per s f)
  norm : N.g.Dom (Gear.norm per s f) r

/-- Spacetime norm bound with the hybrid Sobolev weight and subpower losses. -/
structure F (j h : ℝ) (f : ℋ Y) (r : ℋ ℝ) : Prop where
  lo : H (0.505 + h) f r
  hi : H (j + h) f (r * powN (j-0.505))

end

/-- Cone of cost bounds. -/
structure Cone {Y : Type} [AddCommGroup Y] [Module ℝ Y] (p : Y → ℝ → Prop) : Prop where
  zero : p 0 0
  mono {f a b} : p f a → a ≤ b → p f b
  add {f g a b} : p f a → p g b → p (f+g) (a+b)
  smul {f a} (c : ℝ) : p f a → p (c • f) (|c| * a)

/-- Bound in a cost cone with subpower losses. -/
def OnBudget [Run] {Y : Type} (p : ℋ (Y → ℝ → Prop))
    (f : ℋ Y) (r : ℋ ℝ) : Prop :=
  ∃ b : ℋ ℝ, N.g.Dom b r ∧ Ev (p f b)

/-- Metric budget up to subpower losses. -/
def HX [Run] (g : ℋ Met) (j : ℝ) : ℋ Met → ℋ ℝ → Prop :=
  OnBudget (XBall g j)

/-- Sup bound. -/
def Sup [Run] {E : Type} [SeminormedAddCommGroup E]
    (f : ℋ (X 4 → E)) (r : ℋ ℝ) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ≠ 0) → N.g.Dom (f x) r

/-- Uniform scaled symbol bounds; irrelevant value at the puncture. -/
def Jet [Run] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ∞) (p : ℋ ℝ) (f : ℋ (X 4 → E)) (r : ℋ ℝ) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ≠ 0) →
    N.g.Sym n f x (fun _ => p / len x) r

/-- Echoing field with zero value at origin. -/
def Echo [Trial] {E : Type} [Zero E] (f : X 4 → E) : Prop :=
  f 0 = 0 ∧ DSS.Per per f

/-- Echoing with scaled symbol estimates at all fixed orders. -/
structure Full [Run] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℋ ℝ) (f : ℋ (X 4 → E)) (r : ℋ ℝ) : Prop where
  echo : Ev (Echo f)
  jet : Jet ⊤ p f r

/-- Compactness convention for families: only pointwise continuity, with bounded
high norms. -/
structure Chart [Trial] {Y : Type} [Gear Y] [TopologicalSpace Y]
    {T : Type} [TopologicalSpace T] (s : ℝ) (f : T → Y) (A : Set T) : Prop where
  cont : ContinuousOn f A
  bound : ∃ C, ∀ x ∈ A, Gear.Bd per s (f x) C

attribute [price_unfold] powN R m Level

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
