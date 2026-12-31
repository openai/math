module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Output
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Problem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Gauge

/-!
# Horizon graph construction criterion

The input criterion is **geometric**, with no particular vacuum PDE built in.
It applies to auxiliary Lorentzian metrics in a temporal annular chart, given
also a gate (used for downstream persistence), some margins, and a model
profile with angular dynamics.

The main hypothesis is the existence of:

* a collar gauge for a shrinking annulus around the model horizon,
* a Hamiltonian on the collar, extended off-sphere,
* a model for the characteristic field,

such that the HJ solver criterion holds. The gauge supplies radius and thus
a scale-normalized height z for each time and angle, with the collar bounded by
z = ±1. The Hamiltonian describes the causal cone in these coordinates.
Positive z points pre, i.e. towards smaller radius.

`Criterion` lists conditions on these witnesses; `Input` is the full criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false
@[expose] public section

noncomputable section

open Filter Set World
open scoped Matrix.Norms.Elementwise Topology ContDiff NNReal
open HJ (Problem seam shift)

variable (k : ℕ) (o T lo : ℝ) (L : ℝ≥0)
variable (gate cap : RadGraph) (model : NSModel) (g : ℕ → V 4 → Mat 4 4)
variable (p : Problem (V 3)) (s : ℕ → Gauge)

/-- Radius in gauge coordinates, uncurried. -/
def Gauge.radFn (s : Gauge) (q : ℝ × V 3 × ℝ) : ℝ := s.radius q.1 q.2.1 q.2.2

/-- Single-launch conditions. -/
structure CriterionAt (i : ℕ) : Prop where
  metric (x) : x ∈ chamber (Iio o) →
    ContDiffAt ℝ 1 (g i) x ∧ ∀ᶠ y in 𝓝 x, Sliced (g i y)
  valid : (s i).Valid (g i) o p.τ (p.H i)
  fit {t x z} : t < o → rad x = 1 → |z| ≤ 1 →
    (s i).radius t x z ∈ Icc lo (cap.r (t, x))
  tail (q) : TendsCAt k atTop (fun j => shift (seam T j) (s i).radFn)
    (fun r => model.r.r (r.1, r.2.1)) q

structure Criterion : Prop where
  one_le : 1 ≤ k
  times : o ∈ Ioo 0 T
  rim_lt : rim < lo
  model_good : model.Good T
  model_bound (t x) : ‖x‖ ≤ 1 → ‖fderiv ℝ model.r.r (t, x)‖ < L
  /-- Near the source point of the model horizon, inside the gate.
  Angular comparison taken on the sphere. -/
  gate_clear : ∀ᶠ z in atTop ×ˢ 𝓝 (model.src, model.r.r (0, model.src)),
    rad z.2.1 = 1 → z.2.2 < gate.r (seam T z.1, z.2.1)
  valid : p.Valid
  T_eq : T = p.T
  budget : k + 1 ≤ p.J
  source : model.src ∈ interior p.cap
  base (t x y) : (p.model (t, x, y)).1 = model.B (t, x)
  eventually_at : ∀ᶠ i in atTop, CriterionAt k o T lo cap model g p s i
  tends (q) : TendsCAt k (comap Prod.fst atTop)
    (fun ij => shift (seam T ij.2) (s ij.1).radFn)
    (fun r => model.r.r (r.1, r.2.1)) q

/-- Hypothesis for graph construction in a family of expanding chambers. -/
def Input : Prop := ∃ p s, Criterion k o T lo L gate cap model g p s

class API : Prop where
  solve {k : ℕ} {o T lo : ℝ} {L : ℝ≥0} {gate cap : RadGraph} {model : NSModel}
      {g : ℕ → V 4 → Mat 4 4} :
    Input k o T lo L gate cap model g → ∃ h, Output k o T lo L gate cap model g h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
