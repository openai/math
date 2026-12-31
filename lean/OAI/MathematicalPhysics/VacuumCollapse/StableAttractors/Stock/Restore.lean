module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RayDefs

/-!
# Acceptance of surgical perturbations (Stock)

Definitions for both returns (from stabilization and site preparation).
See `Second.Stock.RestoreAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cyl ER Set

/-- Pair satisfying the equations at fixed settings, with tracked marker. -/
structure Proposal (c : Source.Config) (b : Background)
    (g : Side → TenF) (m : Mark) : Prop where
  reg : ∀ s, COn (4 * c.M) (g s) (tube 1)
  per : ∀ s, Periodic (g s) b.L
  agree : ∀ x ∈ over, tensor (g .inner) x =
    pullMetric (cross .inner) (tensor (g .outer)) x
  solved : ∀ s, ∀ x ∈ tube 1, (b.law s).F (g s) x = 0
  inner : Wave.Dies ((b.law .inner).cF (g .inner)) 30 .out (ball 1) 0 b.L
  outer : Wave.Dies ((b.law .outer).linF (g .outer)) 30 .supp (ball 1) 0 b.L
  mark : IsMark (tensor (g .inner)) b.L m
  rates : m.v = b.v

/-- Density for preserving the curvature test. -/
def Freckled (b : Background) (g : ℋ TenF) : Prop :=
  {x | gap (b.H .inner) x < 0} ⊆ closure
    {y | ∃ x : ℋ (X 4), Cv x y ∧ CvJet 2 g x (b.g .inner) y}

/-- Convergence criteria common to both cases:
an interior ray comparison input (contrast, to get through nodes),
small exterior low jets, and two inputs to preserve geometric witnesses.
Further Hessian/jet convergence criteria are in `Mild`, `Sharp`. -/
structure Payload (c : Source.Config) (b : Background)
    (g : ℋ (Side → TenF)) (m : ℋ Mark) (K : Scale) : Prop where
  proposal : Ev (Proposal c b g m)
  contrast : Robust.MetricContrast K (tube 1) (tensor (g .inner)) (b.G .inner)
  tiny (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) (w : List (Fin 4)) (hw : w.length ≤ 1) :
    K.Bd (-0.08) (pds w (g .outer) x - pds w (b.g .outer) x)
  marked (t : ℝ) : CvJet 11 (g .inner) (m.x t) (b.g .inner) (b.mark.x t)
  dense : Freckled b (g .inner)

/-- Site preparation case. -/
def Mild (b : Background) (g : ℋ (Side → TenF)) : Prop :=
  (∀ x : ℋ (X 4), Ev (x ∈ tube 1) → ∀ y, Cv x y →
    CvJet 1 (g .inner) x (b.g .inner) y) ∧
  ∀ s : Side, ∀ ε > (0 : ℝ), Ev (
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, 0 ≤ w t) ∧
      (∀ t, (∫ u in t..t+1, w u) ≤ ε) ∧
      ∀ x ∈ tube 1, dist (tape 2 (tensor (g s)) x) (tape 2 (b.G s) x) ≤ w (x 0))

/-- A single phase metric oscillation. -/
def chirp (k : ℝ) (φ : ScalF) (V : X 4 × ℝ → Ten ℝ) : TenF :=
  fun x => k⁻¹ • V (x, k * φ x)

/-- No phase estimates needed where amplitude vanishes. -/
def Chirp (K : Scale) (φ : ℋ ScalF) (V : ℋ (X 4 × ℝ → Ten ℝ)) (x : ℋ (X 4)) : Prop :=
  Ev (∀ᶠ y in nhds x, ∀ θ, V (y, θ) = 0) ∨
  ∃ h : ℋ ℝ, Ev (1 ≤ h) ∧ K.g.Drift 2 φ x 1 h ∧
    K.g.Sym 2 V (x, K.val * φ x) 1 (K.val ^ (-0.02 : ℝ) / h)

/-- Interior off-node condition at a limit point, for use also with
partially filled metrics. -/
def Packet (g : ℋ TenF) (D : ℋ (Set (X 4))) (g₀ : TenF) (y : X 4) : Prop :=
  ∃ (K : Scale) (φ : ℋ ScalF) (V : ℋ (X 4 × ℝ → Ten ℝ)),
    ∀ᶠ z in nhds y, ∀ x : ℋ (X 4), Ev (x ∈ D) → Cv x z →
      Chirp K φ V x ∧ CvJet 2 (g - chirp K.val φ V) x g₀ z

/-- Stabilization case. The last condition ensures any exterior
packets with fast effects have clearance to the horizon (for vacuum). -/
structure Sharp (b : Background) (g : ℋ (Side → TenF)) (K : Scale) : Prop where
  inner : ∃ ε > 0, ∀ y ∈ tube 1, -ε ≤ gap (b.H .inner) y →
    Packet (g .inner) (tube 1) (b.g .inner) y
  outer : ∀ y ∈ tube 1, Packet (g .outer) (tube 1) (b.g .outer) y
  clearance (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1))
    (h : ¬ K.Lo (-0.03) (max 0 (gap (b.H .outer) x))) (y : X 4) (hc : Cv x y) :
    CvJet 2 (g .outer) x (b.g .outer) y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock
