module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings

/-!
# Finite impulse response in powers

Interfaces used for feedback (e.g., EBoard):
* `FIR`: Operator smoothing in powers, memory one period.
* `Reader`: Also delayed, weakly sensing, respecting parameter estimates.

See `Sixth.Channels.ReadAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Filter Set Topology

/-- Sampling locus for output germ at x. -/
def stencil (P : ℝ) (W : Set (X 4)) (x : X 4) : Set (X 4) :=
  {y ∈ W | y 0 ∈ Icc (x 0 - P) (x 0)}

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact properties: smooth output; periodicity of the operator;
linearity (additivity under continuity hypotheses) and locality on stencil. -/
structure ExactFIR (P : ℝ) (W : Set (X 4)) (L : (X 4 → E) → X 4 → F) : Prop where
  cd (u) : ContDiff ℝ (↑(⊤ : ℕ∞)) (L u)
  echo (m : ℤ) (u) : L (shift (m * P) u) = shift (m * P) (L u)
  smul (r : ℝ) (u) : L (r • u) = r • L u
  germ_add {x u v} : ContinuousOn u (stencil P W x) → ContinuousOn v (stencil P W x) →
    L (u + v) =ᶠ[𝓝 x] L u + L v
  germ_congr {x u v} : EqOn u v (stencil P W x) → L u =ᶠ[𝓝 x] L v

/-- Smoothing in powers: to pay for output at x to *all* orders
it suffices to pay for input values on the stencil. -/
structure FIR (K : Scale) (P : ℋ ℝ) (W : ℋ (Set (X 4))) (L : ℋ ((X 4 → E) → X 4 → F)) :
    Prop where
  exact : Ev (ExactFIR P W L)
  sym {u : ℋ (X 4 → E)} {x : ℋ (X 4)} {b : ℋ ℝ} :
    (∀ y : ℋ (X 4), Ev (y ∈ stencil P W x) → K.g.Dom (u y) b) →
    K.g.Sym ⊤ (L u) x 1 b

/-- Output test on d can use input test on D. -/
def Samples {K : Scale} (P : ℋ ℝ) (W : ℋ (Set (X 4))) (d D : View K (X 4)) : Prop :=
  ∀ x : ℋ (X 4), d.has x →
    ∀ y : ℋ (X 4), Ev (y ∈ stencil P W x) → D.has y ∧ K.g.Dom (D.w y) (d.w x)

end

/-! ## Sensitivity -/

/-- Vanishes weakly against slow compact tests on W, and continuous there. -/
structure QuietTest {ι : Type} [Fintype ι] (K : Scale) (W : ℋ (Set (X 4)))
    (u : ℋ (X 4 → ι → ℝ)) : Prop where
  continuous : Ev (ContinuousOn u W)
  quiet (φ : ℋ (X 4 → ℝ)) (x : ℋ (X 4)) (i : ι) :
    (View.all K (X 4)).Cap 0 φ →
    Ev (tsupport φ ⊆ W ∩ Metric.closedBall x K.val) →
    K.Negl (∫ y, φ y * u y i)

/-- A field invisible weakly to sensors on W (quiet against slow
localized tests) gives negligible output. -/
def Sensitive {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Scale) (W : ℋ (Set (X 4))) (L : ℋ ((X 4 → ι → ℝ) → X 4 → F)) : Prop :=
  ∀ {u : ℋ (X 4 → ι → ℝ)}, QuietTest K W u → (View.all K (X 4)).Null (L u)

/-! ## Stronger readers -/

variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Parameter calculus: at parameter and output point `(p,x)`,
joint regularity, commuting parameter derivatives, and germ dependence.
Can test regularity/agreement at parameter `p` and each point in
`stencil P W x`. -/
structure ReadParam (P : ℝ) (W : Set (X 4)) (L : (X 4 → ι → ℝ) → X 4 → F) : Prop where
  cAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {u : E → X 4 → ι → ℝ} {p : E} {x : X 4} :
    (∀ y ∈ stencil P W x, CAt k (Function.uncurry u) (p, y)) →
    CAt k (fun z : E × X 4 => L (u z.1) z.2) (p, x)
  pds {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    {u : E → X 4 → ι → ℝ} {p : E} {x : X 4} :
    ∀ w : List I, (∀ y ∈ stencil P W x, CAt w.length (Function.uncurry u) (p, y)) →
    ∀ᶠ z : E × X 4 in 𝓝 (p, x),
      pds w (fun q => L (u q) z.2) z.1 = L (fun y => pds w (fun q => u q y) z.1) z.2
  germ {E : Type} [TopologicalSpace E] {u v : E → X 4 → ι → ℝ} {p : E} {x : X 4} :
    (∀ y ∈ stencil P W x, Function.uncurry u =ᶠ[𝓝 (p, y)] Function.uncurry v) →
    ∀ᶠ z : E × X 4 in 𝓝 (p, x), L (u z.1) z.2 = L (v z.1) z.2

/-- Adds delay, sensitivity and parameter calculus to FIR. -/
structure Reader (K : Scale) (P : ℋ ℝ) (W : ℋ (Set (X 4)))
    (L : ℋ ((X 4 → ι → ℝ) → X 4 → F)) : Prop extends FIR K P W L where
  /-- Estimates with a fixed positive delay. -/
  delay : ∃ d : ℝ, 0 < d ∧ ∀ {u : ℋ (X 4 → ι → ℝ)} {x : ℋ (X 4)} {b : ℋ ℝ},
    (∀ y : ℋ (X 4), Ev (y ∈ stencil P W x) → Ev (y 0 + d ≤ x 0) →
      K.g.Dom (u y) b) →
    K.g.Sym ⊤ (L u) x 1 b
  param_exact : Ev (ReadParam P W L)
  sensitive : Sensitive K W L
  /-- Parameter symbol estimates. Input spatial/temporal derivative prices
  may be arbitrary, output spatial/temporal derivative price is 1. -/
  param {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E I] [Fintype I]
    {k : ℕ∞} {u : ℋ (E → X 4 → ι → ℝ)} {p : ℋ E} {x : ℋ (X 4)}
    {pc : ℋ (I → ℝ)} {b : ℋ ℝ} :
    (∀ y : ℋ (X 4), Ev (y ∈ stencil P W x) →
      ∃ c : ℋ (Fin 4 → ℝ),
        K.g.Sym k (fun z => u z.1 z.2) (p, y) (Sum.elim pc c) b) →
    K.g.Sym k (fun z => L (u z.1) z.2) (p, x) (Sum.elim pc 1) b

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
