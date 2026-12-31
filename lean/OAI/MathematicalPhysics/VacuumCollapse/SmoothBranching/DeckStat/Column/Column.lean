module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# A supported inverse with localized columns

For the weld correction (cf. Rh3.6). Here we use cofactor variables with
constant-principal-part constraints. The desired linear problem has lower-order
coefficients incorporating both ordinary linearization and effective shifts from
high-frequency terms.

For any such coefficients on the torus we can invert on errors supported in a
closed annulus (or ball) `D`, if allowed extra *column* sources in an arbitrarily small
open patch. The column response is regularizing; later we model it by modulating
wave amplitudes.

The API gives internal linear solvers with an estimate even at low (negative)
Sobolev order. Sharp bounds (level 2), absolute-standard exponents. The support
statements are exact.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Column

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro Constraint Function
open scoped ContDiff Matrix.Norms.Elementwise
sb_fix_matrix

/-- Closed annulus as originally used, or (for Beam) a closed ball in
max norm. -/
def Shell (D : Set (V 3)) : Prop :=
  (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 / 4 ∧
    D = {x | ∃ k : Λ 3, a ≤ rad (x + grid k) ∧ rad (x + grid k) ≤ b}) ∨
  ∃ p : V 3, ∃ r : ℝ, 0 < r ∧ (∀ y ∈ Metric.closedBall p r, ‖y‖ ≤ 1/3) ∧
    D = {x | ∃ k : Λ 3, x + grid k ∈ Metric.closedBall p r}

/-- Periodic column patch; may be a closed subset of the available modulation zone. -/
def Patch (D U : Set (V 3)) : Prop :=
  (∀ x (k : Λ 3), x + grid k ∈ U ↔ x ∈ U) ∧ (interior (D ∩ U)).Nonempty

abbrev Lower := V 3 → Change.Jet →L[ℝ] (ℝ × V 3)

def lower (T : Lower) (z : Pair) : Source := fun x =>
  T x (Change.jet z x)

def Solves (T : Lower) (D U : Set (V 3))
    (P : Source →ₗ[ℝ] Pair) (col : Source →ₗ[ℝ] Source) : Prop :=
  ∀ f, (torGauge (sob 6)).mem f → support f ⊆ D →
    L (P f) + lower T (P f) + col f = f ∧
    IsSymm (P f) ∧
    support (P f) ⊆ D ∧
    support (col f) ⊆ D ∩ U

def Estimate (s t C : ℝ) (P : Source →ₗ[ℝ] Pair)
    (col : Source →ₗ[ℝ] Source) : Prop :=
  ∀ f r, (torGauge (sob 6)).mem f → TorBall (sob s) f r →
    TorBall (sob (s + 2)) (fst (P f)) (C * r) ∧
    TorBall (sob (s + 1)) (snd (P f)) (C * r) ∧
    TorBall (sob t) (col f) (C * r)

/-- Membership at one Sobolev order. -/
abbrev Mem (s : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 3 → E) :=
  (torGauge (sob s)).mem f

/-- Regularity gain (even at orders beyond the quantitative estimates). -/
def Improves (P : Source →ₗ[ℝ] Pair) (Q : Source →ₗ[ℝ] Source) : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ f, Mem k f →
    Mem (k+1) (Change.jet (P f)) ∧ ∀ s, Mem s (Q f)

/-- A simultaneous family of sharp estimates (even with a common level-2 constant). -/
class SolverAPI : Prop where
  closed (D : Set (V 3)) : Shell D → IsClosed D
  solve (s : ℝ) (T : Hy Lower) (D U : Hy (Set (V 3))) :
    Std 2 D → Std 2 U → Ev (Shell D) → Ev (Patch D U) →
    (∀ m : ℕ, T ≲g[Budget.level 2, torGauge (sob m)] 1) →
    ∃ P : Hy (Source →ₗ[ℝ] Pair), ∃ col : Hy (Source →ₗ[ℝ] Source), ∃ C : Hy ℝ,
      Ev (Solves T D U P col) ∧ Ev (ContDiff ℝ ∞ T → Improves P col) ∧
      Std 2 C ∧ Ev (0 < C) ∧
      ∀ m : ℕ, Ev (Estimate s m C P col) ∧ Ev (Estimate m m C P col)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Column
