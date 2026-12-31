module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.RespondCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Pool

/-!
# Collar response

Reflecting proof, cf. ADS gfast. Solving the regular wave problem
in the collar. Exact inside, through wall interaction; the solution
also gives a metric solving Einstein. We include uniqueness and a
kernel test for mixed signals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Profile Bell

variable [Zoom]

def CloseY (d : Day) (p : ℝ) (y : Ang → KV 4 → Paint K) :=
  ∀ θ, ∀ x ∈ Yard, Price p (y θ x - d.y x)

lemma CloseY.mono {d : Day} {p q : ℝ} {y} (h : CloseY d p y) (le : q ≤ p) :
    CloseY d q y :=
  fun θ x hx => (h θ x hx).mono le

structure WakeY (d : Day) (μ : Ang → KV 4 → Potential K) (y : Ang → KV 4 → Paint K) : Prop where
  sound (θ x) (hx : x ∈ Yard) : (potKit d.toStage (y θ)).SoundAt x
  wall (θ x) (hx : z x = 0) :
    (potKit d.toStage (y (double θ))).WallAt
      (Wall.stress d.seed.drum d.seed.charge (d.seed.pot + μ θ)) x
  ein (θ x) (hx : x ∈ Yard) : WAction.B omega (d.seed.drum.fabric (y θ)) x = 0
  soft : (∀ θ, ∀ x ∈ Yard, μ θ x = μ 0 x) → ∀ θ, ∀ x ∈ Yard, y θ x = y 0 x

class SurfTheory : Prop where
  solve [Zoom] {d : Day} (h : d.Sound) (big : 10^200 ≤ d.k)
    {I I₀ : Type} [Reps I I₀] {P : Pad I} {c l} (hl : d.Visible c P l) {μ} :
    Stitch P (yardM c) (fun i => d.wallPrism c (l i)) d.tickCost μ →
    ∃ y, Stitch P (yardM c) (fun i => d.stagePrism c (l i)) 0 y ∧
      ∀ i ∈ P.s, LawY d (μ i) (y i) ∧ CloseY d (0.9 * d.tickCost) (y i)
  unique [Zoom] {d : Day} (h : d.Sound) (big : 10^200 ≤ d.k)
    {c l} (hl : d.Valid c l) {μ y y'} :
    LawY d μ y → Pat (yardM c) (d.stagePrism c l) 0 y → CloseY d (d.tickCost/2) y →
    LawY d μ y' → Pat (yardM c) (d.stagePrism c l) 0 y' → CloseY d (d.tickCost/2) y' →
    ∀ θ, ∀ x ∈ Yard, y θ x = y' θ x
  wake [Zoom] {d : Day} (h : d.Sound) (big : 10^200 ≤ d.k)
    {c l} (hl : d.Valid c l) {μ y} :
    LawY d μ y → Pat (yardM c) (d.stagePrism c l) 0 y → CloseY d (d.tickCost/2) y →
    Pat (yardM c) (d.wallPrism c l) d.tickCost μ → WakeY d μ y
  mixed [Zoom] {d : Day} (h : d.Sound) (big : 10^200 ≤ d.k)
    {c l} (hl : d.Valid c l) {y v} {p : ℝ} :
    Pat (yardM c) (d.stagePrism c l) 0 y → CloseY d (d.tickCost/2) y →
    (∀ θ, ∀ x ∈ Yard, Drum.skew (y θ x) = y θ x) →
    Pat (yardM c) (d.stagePrism c l) p v →
    (∀ θ, ∀ x ∈ Yard, Drum.skew (v θ x) = v θ x) →
    (∀ s : Signal, ¬ s.both → ∀ θ, ∀ x ∈ Yard, sectionOf s v θ x = 0) →
    (∀ θ, ∀ x ∈ Yard, difZ (fun A => d.seed.drum.wave d.seed.ink A x) (y θ) (v θ) = 0) →
    ∀ θ, ∀ x ∈ Yard, v θ x = 0
  fabric [Zoom] {d : Day} (h : d.Sound) (big : 10^200 ≤ d.k)
    {I I₀ : Type} [Reps I I₀] {P : Pad I} {c l} (hl : d.Visible c P l) {y} :
    Stitch P (yardM c) (fun i => d.stagePrism c (l i)) 0 y →
    (∀ i ∈ P.s, CloseY d (d.tickCost/2) (y i)) →
    Stitch P (yardM c) (fun i => d.stagePrism c (l i)) 0 (fun i θ => d.seed.drum.fabric (y i θ))
  fabric_price [Zoom] {d : Day} (h : d.Sound) {p y} : 0 ≤ p → CloseY d p y →
    ∀ θ, ∀ x ∈ Yard, Price p (d.seed.drum.fabric (y θ) x - d.g x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond
