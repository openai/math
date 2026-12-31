module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Receipt

/-!
# Purses, receipt laws and RI issuance

The shape of transactions on a Desk. For their existence under
a package of geometric and analytic hypotheses, see API.

Purse plots are pointwise analyticity tests in candidate parameters,
not regularity tests in station coordinates. Test velocity/force/stress on
workspace only, launch height everywhere, pack coordinates everywhere
(fees include trim).

In particular center poses need only be valid in the sense of
`ProbeBudget.Valid`, not budgeted; their launch height can already
include a full-scale input. Solver transactions use pose *increments*
paid by `ProbeBudget.Money`.
-/

open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace ProbeBudget
variable [Scale] [Params] (d : ProbeBudget)

/-- Pointwise analyticity of a pose. -/
structure PosePlot (x : 𝓡 → Pose) : Prop where
  v : ∀ q ∈ d.D, Disc (fun z => (x z).v q)
  p : ∀ q, Disc (fun z => (x z).p q)
  α : Disc (fun z => (x z).α)
  b : Repinning.Pack.Plot (fun z => (x z).b)

/-- Pointwise analyticity of a defect. -/
structure DefectPlot (x : 𝓡 → Defect) : Prop where
  f : ∀ q ∈ d.D, Disc (fun z => (x z).f q)
  S : ∀ q ∈ d.D, Disc (fun z => (x z).S q)
  T : ∀ q ∈ d.D, Disc (fun z => (x z).T q)
  X : Disc (fun z => (x z).X)
  b : Repinning.Pack.Plot (fun z => (x z).b)

/-- Defect variables sufficiently regular to use receipts. -/
structure Spec (x : Defect) : Prop where
  f : RegularOn x.f d.D
  S : RegularOn x.S d.D
  T : RegularOn x.T d.D

variable [HarmonicTransfer.Return.Baseline]

/-- Pose budget. -/
structure Money (x : Pose) (A : ℝ) : Prop where
  valid : d.Valid x
  speed : d.Speed x.v A
  height : d.Height x.p A
  alpha : d.Alpha x.α A
  fee : Repinning.Fee d.dial x.b (d.tier.repin * A) (d.tier.issue * A) (d.tier.diagnose * A)

/-- Defect budget. -/
structure Cost (x : Defect) (A : ℝ) : Prop where
  raw : d.Raw x.f A
  rough : d.Rough x.S x.X A
  body : d.Body x.T A
  fee : Repinning.Fee d.dial x.b (d.tier.repin * A) A A

/-- Pose purse. -/
def pose : AnalyticGauge Pose := ⟨d.Money, d.PosePlot⟩

/-- Defect purse. -/
def defect : AnalyticGauge Defect := ⟨d.Cost, d.DefectPlot⟩

open scoped Repinning.Fast StressInverse.Fast
open Filter Topology

/-! ## Elementary transactions -/

/-- Certificate of good behavior of a desk's purses (Pose and Defect) and
receipt algebra. The linearity assertions apply *under* kinematic or
regularity assumptions. Continuity here is budget convergence in
increments → pointwise convergence of receipts. -/
structure Office : Prop where
  pose : d.pose.Good
  defect : d.defect.Good
  spec {x A} : d.Cost x A → d.Spec x
  zero : d.Valid 0
  add {x y} : d.Valid x → d.Valid y → d.Valid (x + y)
  sub {x y} : d.Valid x → d.Valid y → d.Valid (x - y)
  smul (c : 𝓡) {x} : d.Valid x → d.Valid (c • x)
  ρ_zero : d.ρ 0 = 0
  ρ_add {x y} : d.Valid x → d.Valid y → d.ρ (x + y) = d.ρ x + d.ρ y
  ρ_sub {x y} : d.Valid x → d.Valid y → d.ρ (x - y) = d.ρ x - d.ρ y
  ρ_smul (c : 𝓡) {x} : d.Valid x → d.ρ (c • x) = c • d.ρ x
  σ_zero : d.σ 0 = 0
  σ_add {x y} : d.Spec x → d.Spec y → d.σ (x + y) = d.σ x + d.σ y
  σ_sub {x y} : d.Spec x → d.Spec y → d.σ (x - y) = d.σ x - d.σ y
  σ_smul (c : 𝓡) {x} : d.Spec x → d.σ (c • x) = c • d.σ x
  ρ_lim {u x} : d.Valid x → d.pose.Lim u x →
    Tendsto (fun n => d.ρ (u n)) atTop (𝓝 (d.ρ x))
  σ_lim {u x} : d.Spec x → d.defect.Lim u x →
    Tendsto (fun n => d.σ (u n)) atTop (𝓝 (d.σ x))

  circle : RegularOn d.circleS d.D
  visible {x} : d.Valid x → Repinning.Visible (d.selfField x)

  raw_zero : d.raw 0 = 0
  raw_add {f g} : RegularOn f d.D → RegularOn g d.D → d.raw (f + g) = d.raw f + d.raw g
  raw_sub {f g} : RegularOn f d.D → RegularOn g d.D → d.raw (f - g) = d.raw f - d.raw g
  raw_smul (c : 𝓡) {f} : RegularOn f d.D → d.raw (c • f) = c • d.raw f
  raw_congr {f g} : EqOn f g d.D → d.raw f = d.raw g
  stress_zero : d.stress 0 = 0
  stress_add {S T} : RegularOn S d.D → RegularOn T d.D → d.stress (S + T) = d.stress S + d.stress T
  stress_sub {S T} : RegularOn S d.D → RegularOn T d.D → d.stress (S - T) = d.stress S - d.stress T
  stress_smul (c : 𝓡) {S} : RegularOn S d.D → d.stress (c • S) = c • d.stress S
  stress_congr {S T} : EqOn S T d.D → d.stress S = d.stress T
  stress_dev {S} : RegularOn S d.D → d.stress (deviator ∘ S) = d.stress S
  stress_lim {u : ℕ → Stress} {x} : RegularOn x d.D →
    (∀ ε > 0, ∀ᶠ n in atTop, MovingDomain.LineExtensionBound d.L (u n - x) ε) →
    Tendsto (fun n => d.stress (u n)) atTop (𝓝 (d.stress x))

  speed : AnalyticGauge.Laws d.Speed
  height : AnalyticGauge.Laws d.Height
  alpha : AnalyticGauge.Laws d.Alpha
  raw : AnalyticGauge.Laws d.Raw
  rough : AnalyticGauge.Laws (fun S => d.Rough S 0)
  body : AnalyticGauge.Laws d.Body

lemma Office.raw_neg {d : ProbeBudget} (o : d.Office) {f} (h : RegularOn f d.D) :
    d.raw (-f) = -d.raw f := by
  simpa only [neg_one_smul] using o.raw_smul (-1) h

/-!
## RI issuance theorem: conclusion

Given calibrated masks and a unit demand, one can issue a pose costing
one, together with an ordinary command and fast beacon waves. Small
smoothing errors left to the caller are themselves in the defect purse.

No claim about closure or plot behavior of these operations. The
solver calls RI at fixed inputs (for instance coefficient-by-coefficient).
-/

/-- Right inverse via market transaction. -/
def Sale : Prop :=
  ∀ m, d.Masked m → ∀ i, d.Cost i 1 →
    ∃ x e S w, d.Money x 1 ∧ d.Cost e d.tier.gain⁻¹ ∧ d.Slow S ∧ d.Fast w ∧
      d.ρ x = d.σ i + d.stress S + d.stress (broadcast m w) - d.σ e

end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
