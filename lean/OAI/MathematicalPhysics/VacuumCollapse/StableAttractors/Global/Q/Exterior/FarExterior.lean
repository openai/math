module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticalBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.RInfinityFarDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reference exterior and gate stability interface ([V] Q4–5, Q7)

Coordinates:
`projectBasic u y n = (−Y, −u n)` where `Y = −u y`.
Existence: `exists_exterior` in `API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

/-- A conformal metric in the exterior region `shape` with additional data
specifying the tail of an asymptotically flat slice. See `Benchmark`. -/
structure Exterior where
  /-- Width, simultaneously for collar, strip and post margin. -/
  width : ℝ
  /-- |u| at start of full tail. -/
  start : ℝ
  h : X 4 → Mat 4
  mass : ℝ
  /-- Slice y as function of |u| (tail only). -/
  V : ℝ → ℝ
  /-- Slice |u| as function of AF radius (tail only). -/
  T : ℝ → ℝ

namespace Exterior

/-- Collar near `u=−1`, strip near Scri, tail reaching spatial infinity. -/
def region (a b : ℝ) : Set (ℝ × ℝ) :=
  Opt.band a ∪ {p | p.1 ≤ -1 + a ∧ -p.1 * p.2 ∈ Icc 0 a} ∪
    {p | p.1 ≤ -b ∧ -p.1 * p.2 ∈ Icc 0 6}

/-- Gate `Y=g`, with post margin d. -/
def gate (g d : ℝ) : Set (X 4) :=
  {x | x 0 = -g ∧ ret x ≤ -1 + d}

variable (e : Exterior)

def shape : Set (ℝ × ℝ) := region e.width e.start

/-- AF slice immersion (tail only). -/
def slice (x : X 3) : X 4 :=
  projectBasic (-e.T (len x)) (e.V (e.T (len x))) (ang x)

def data : CData (X 3) :=
  induced e.slice (Opt.phys e.h)

/-- AF remainder pair (spatial metric minus model, `D × second form`) in zoomed coordinates. -/
def errors (D : ℝ) (x : X 3) : Mat 3 × Mat 3 :=
  (e.data.1 (D • x) - (1 + 2 * e.mass / len (D • x)) • Mat.one 3,
   D • e.data.2 (D • x))

/-- Properties of the reference exterior (except for gate stability). -/
structure Benchmark : Prop where
  width_pos : 0 < e.width
  width_lt : e.width < 1 / 2
  start_gt : 1 < e.start
  dn : Opt.DNOn 4000 e.h e.shape
  mass_pos : 0 < e.mass
  /-- Uniform regularity up to Scri (length zooms). -/
  tail {D : ℋ ℝ} {x : ℋ (X 4)} {x₀ : X 4} :
    Tendsto @D curU atTop → Cv x x₀ → ret x₀ < 0 → Ev (x 0 ∈ Icc (-6) 0) →
    OB 3000 (pullMetric (zoom D) e.h) x 1 ∧
      ∃ h₀, Cv (pullMetric (zoom D) e.h x) h₀ ∧ Opt.Form x₀ h₀
  coords {D r : ℋ ℝ} {r₀ : ℝ} :
    Tendsto @D curU atTop → Cv r r₀ → 0 < r₀ →
    CvJet 3000 (fun t => D * e.V (D * t)) r (fun t => 2 / t) r₀ ∧
      CvJet 3000 (fun t => e.T (D * t) / D) r id r₀
  /-- `O(D⁻²)` zoom remainder. -/
  af {D : ℋ ℝ} {x : ℋ (X 3)} {x₀ : X 3} :
    Tendsto @D curU atTop → Cv x x₀ → 0 < len x₀ →
    OB 2000 (e.errors D) x ((D ^ 2)⁻¹)

/-- Perturbed metric in double null gauge near gate,
within tolerance ε × (dyadic length)^(−1.5) at gate. -/
structure GateClose (g : ℝ) (d ε : ℋ ℝ) (h : ℋ (X 4 → Mat 4)) : Prop where
  gate_pos : 0 < g
  gate_lt : g < e.width
  margin : Ev (0 < d ∧ d < e.width)
  tol_pos : Ev (0 < ε)
  tol_small : Cv ε 0
  dn : Ev (∀ x ∈ gate g d, ∀ᶠ y in 𝓝 x, Opt.DNAt 600 h y)
  close {D : ℋ ℝ} {x : ℋ (X 4)} :
    Ev (1 / 2 ≤ D ∧ -ret x ∈ Icc (1 / 2) 2 ∧ zoom D x ∈ gate g d) →
    OB 600 (pullMetric (zoom D) (h - e.h)) x (ε * D ^ (-3 / 2 : ℝ))

/-- Gate stability. Perturbations as above lead to a regular far piece
through a slightly smaller post margin. -/
structure Ready : Prop extends Benchmark e where
  evolve {g : ℝ} {d ε : ℋ ℝ} {h : ℋ (X 4 → Mat 4)} : GateClose e g d ε h →
    Ev (∃ F : Far, F.gate = g ∧ F.OK (d / 2) ∧ ∀ x, 1 - d / 2 ≤ len x →
      (induced (X.cons (-g)) (Opt.phys h)).eval x =
        (induced (X.cons (-g)) F.g).eval x)

end Exterior

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
