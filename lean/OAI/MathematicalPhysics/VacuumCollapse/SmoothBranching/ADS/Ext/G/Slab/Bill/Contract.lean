module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Seal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Pricing the slab energy forms

This interface supplies passage-slice geometry for the energy criterion,
and a weak recovery statement (following Hilbert evolution).

* `Shape` is the hypothesis to obtain energy stability, via `SoundSlice`
  and `Seal`. It uses derivatives up to order two of the metric. In addition
  to the two limiting backgrounds we ask for an AF comparison, stationary
  with negligible Ricci curvature, in the inner region.
* The other hypotheses concern estimates needed in application. Higher
  derivatives in the time and auxiliary parameters for use by the evolution;
  then **if** supplied an approximate Hilbert solution, we recover an
  approximate spacetime metric solution on an exterior slab, weakly.
  Basic control of the metric coefficients is encapsulated in `Ops.neat`,
  obtained along with stability.

Throughout, we work on the *real* spatial ball (and variables are in hole
units). Uniform estimates are expressed via ultrapowers. The infinitesimal
mass hypothesis in `Shape` is *not* used after calibration; this allows using
fixed small masses in an iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Filter MeasureTheory Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Physical geometry

`Params` consists of the scaled time parameter and auxiliary parameters θ.
Unscaled spacetime coordinates are `X4`, the zeroth coordinate t = δ∙s.
`gBar` is compactified; metric variations are not. The forcing `f` is for
`EE.Spot.linDensity`, using the physical (uncompactified) metric and
Λ = −3m².
-/

abbrev X4 := V 4
abbrev M4 := Mat 4 4
abbrev Params := ℝ × X4
abbrev TensorField := Params → X3 → M4

structure Data where
  m : ℝ
  δ : ℝ
  gBar : TensorField
  f : TensorField

/-- Closed shell with wall; `gBar` and relevant compact data must be smooth there. -/
def shell (m : ℝ) : Set X3 :=
  {x | edge ≤ rad x ∧ 0 ≤ z m x}

namespace Data
variable (d : Data)

def Λ : ℝ := -3 * d.m^2

def pt (p : Params) (x : X3) : X4 := tx (d.δ * p.1) x

def par (θ : X4) (t : ℝ) : Params := (t / d.δ, θ)

def atAngle (k : TensorField) (θ : X4) (y : X4) : M4 :=
  k (d.par θ (y 0)) (sp y)

def g (θ : X4) (y : X4) : M4 :=
  ((z d.m (sp y))^2)⁻¹ • d.atAngle d.gBar θ y

def density (θ : X4) : X4 → M4 :=
  EE.Spot.density d.Λ (EE.Spot.vol (d.g θ)) (d.g θ)

def divergence (θ : X4) : X4 → X4 :=
  EE.Spot.divDen (d.g θ) (d.atAngle d.f θ)

def residual (k : TensorField) (θ : X4) : X4 → M4 :=
  EE.Spot.linDensity d.Λ (EE.Spot.vol (d.g θ)) (d.g θ) (d.atAngle k θ) -
    d.atAngle d.f θ

end Data

def Regular (f : TensorField) (p : Params) (U : Set X3) : Prop :=
  ∀ x ∈ U, Cal.SmoothNear (Function.uncurry f) (p,x) ∧
    ∀ᶠ q in 𝓝 (p,x), (f q.1 q.2).IsSymm

/-! ## Shape -/

def lapseS (x : X3) : ℝ :=
  (2 - ψ x) / ψ x

def schwarz (y : X4) : M4 :=
  Matrix.diagonal <| tx (-(lapseS (sp y))^2) (fun _ => (ψ (sp y))^4)

def hyper (m : ℝ) (y : X4) : M4 :=
  Matrix.diagonal <| tx (-(2 - z m (sp y))^2) (fun _ => 1)

def leading (μ : ℝ) (y : X4) : M4 :=
  hyper 0 y + (2 * μ / rad (sp y)) • 1

def ann (m : ℝ) (l : ℕ) (v : X4 → M4) (y : X4) : ℝ :=
  jnorm l (fun h : X4 => v (y + tx (h 0 / m) (R (sp y) • sp h))) 0

def eye (m : ℝ) : Set X3 :=
  {x | edge ≤ rad x ∧ m * rad x ≤ 1/2}

structure Pilot (d : Hy Data) (p : Hy Params) (v : Hy (X4 → M4))
    (μ : Hy ℝ) : Prop where
  mass : μ ≲ 1
  stationary : Ev (∀ y, v y = v (tx 0 (sp y)))
  regular : Ev (∀ y, sp y ∈ eye d.m → Cal.SmoothNear v y ∧ ∀ᶠ z in 𝓝 y, (v z).IsSymm)
  decay (x : Hy X3) :
    Ev (x ∈ eye d.m) →
    ann d.m 2 (v - leading μ) (d.pt p x) ≲ 1 / (R x)^2
  near (x : Hy X3) :
    Ev (x ∈ eye d.m) →
    ann d.m 2 (d.atAngle d.gBar p.2 - v) (d.pt p x) ≲ (d.m * R x)^2
  ricci (x : Hy X3) :
    Ev (x ∈ eye d.m) →
    ann d.m 1 (EE.Spot.ricci v) (d.pt p x) ≲ d.m ^ 50

structure Shape (d : Hy Data) (p : Hy Params) : Prop where
  mass : Ev (0 < d.m)
  time : Ev (0 < d.δ)
  tiny : d.m ≺ 1
  regular : Ev (Regular d.gBar p (shell d.m))
  inner (x : Hy X3) :
    Ev (x ∈ shell d.m) → (R x ≲ 1) →
    ann d.m 2 (d.atAngle d.gBar p.2 - schwarz) (d.pt p x) ≺ 1
  outer (x : Hy X3) :
    Ev (x ∈ shell d.m) → (1 ≺ R x) →
    ann d.m 2 (d.atAngle d.gBar p.2 - hyper d.m) (d.pt p x) ≺ 1
  pilot : ∃ (v : Hy (X4 → M4)) (μ : Hy ℝ), Pilot d p v μ

/-! ## Operations -/

structure Ops where
  form (d : Data) : Params → Forms d.m
  load (d : Data) : Params → Load d.m
  gauge : Data → Params → Smearing → FieldPair
  neat : Data → Params → Prop
  /-- Geometric variation reconstructed from phase and multiplier.
  Uses compact parameter set P and approximation tolerance ε. -/
  emit (d : Data) (P : Set Params) (ε : ℝ) : (Params → Load d.m) → TensorField

namespace Ops
variable (o : Ops) (d : Data)

def velocity (p : Params) : Forms d.m :=
  (d.m * d.δ)⁻¹ • fderiv ℝ (o.form d) p (1, 0)

def sample (p : Params) : Sample :=
  ⟨_, o.form d p, o.velocity d p, o.gauge d p⟩

def constraint (y : Params → Load d.m) (p : Params) : He d.m :=
  violation (o.form d p) (o.load d p) (y p).1

def error (c : ℝ) (y : Params → Load d.m) (p : Params) : Y d.m :=
  adj (project d.m) (defect c (o.form d p) (o.load d p)
    (y p).1 (d.δ⁻¹ • (fderiv ℝ y p (1, 0)).1) (y p).2)

end Ops

/-! ## Pricing higher derivatives

At any budget including geometric costs (in particular inverse mass).
‖f‖ in raw coordinate norms; no z factor requested or charged.
The norm of the form itself is restored separately by stability.
-/

def Data.first (d : Data) (x : X3) (p : Params) : M4 × (X4 →L[ℝ] M4) :=
  (d.gBar p x, fderiv ℝ (d.atAngle d.gBar p.2) (d.pt p x))

structure Offer (o : Ops) (d : Hy Data) (p : Hy Params) (b : Budget) (F : Hy ℝ) : Prop where
  mass : d.m⁻¹ ≲[b] 1
  scale : d.δ ≲[b] 1
  neat : Ev (o.neat d p)
  regular : Ev (Regular d.f p (shell d.m))
  metric (x : Hy X3) (n : ℕ) :
    Ev (x ∈ shell d.m) → jnorm n (fderiv ℝ (d.first x)) p ≲[b] d.δ
  force (x : Hy X3) (n : ℕ) :
    Ev (x ∈ shell d.m) → jnorm n (fun q => d.f q x) p ≲[b] F

structure Cost (o : Ops) (d : Hy Data) (p : Hy Params) (b : Budget) (F : Hy ℝ) : Prop where
  cd_form : Ev (Cal.SmoothNear (o.form d) p)
  cd_load : Ev (Cal.SmoothNear (o.load d) p)
  form (n : ℕ) : jnorm n (fderiv ℝ (o.form d)) p ≲[b] d.δ
  load (n : ℕ) : jnorm n (o.load d) p ≲[b] F
  zero : Ev ((∀ x ∈ exterior d.m, d.f p x = 0) → o.load d p = 0)

/-! ## Recovery

Given the phase and multiplier, with parameters, test the equation modulo
the exterior constraints as in `Seal`. Besides the given phase residual,
the price for weak recovery includes

* divergence of the forcing,
* the background equation error (including first derivative, with
  natural wall weights) times the solution cost in C¹ time.

Compactly supported spacetime tests are for the *physical* metric.
-/

structure Terms (o : Ops) (d : Hy Data) (P : Hy (Set Params)) (b : Budget)
    (F A ε τ c K : Hy ℝ) (y : Family (Params → Load d.m)) : Prop where
  compact : Ev (IsCompact P)
  accuracy : Ev (0 < ε)
  penalty : c ≲[b] 1
  limited : K ≲[b] 1
  offer (p : Hy Params) :
    Ev (p ∈ P) → Offer o d p b F
  stable : Ev (∀ p ∈ P, (o.sample d p).stable c K)
  smooth : Ev (∀ p ∈ P, Cal.SmoothNear y p)
  jets (p : Hy Params) (n : ℕ) :
    Ev (p ∈ P) → jnorm n y p ≲[b] A
  constraint : Ev (∀ p ∈ P, o.constraint d y p = 0)
  error (p : Hy Params) :
    Ev (p ∈ P) → ‖o.error d c y p‖ ≲[b] ε
  divergence (p : Hy Params) (x : Hy X3) :
    Ev (p ∈ P) → Ev (x ∈ exterior d.m) →
    ‖d.divergence p.2 (d.pt p x)‖ ≲[b] ε
  density (p : Hy Params) (x : Hy X3) :
    Ev (p ∈ P) → Ev (x ∈ exterior d.m) →
    (z d.m x)^2 * ‖d.density p.2 (d.pt p x)‖ ≲[b] τ
  density_deriv (p : Hy Params) (x : Hy X3) :
    Ev (p ∈ P) → Ev (x ∈ exterior d.m) →
    (z d.m x)^3 * ‖fderiv ℝ (d.density p.2) (d.pt p x)‖ ≲[b] τ

def region (m : ℝ) (I : Set ℝ) : Set X4 :=
  {x | x 0 ∈ I ∧ sp x ∈ exterior m}

structure Testing (d : Hy Data) (P : Hy (Set Params)) (b : Budget)
    (θ : Hy X4) (I : Hy (Set ℝ)) (Z : Hy (X4 → M4)) (J : Hy ℝ) : Prop where
  times : Ev (IsOpen I ∧ ∀ t ∈ I, d.par θ t ∈ P)
  finite : Ev (volume I ≠ ⊤)
  length : (volume.real I) ≲[b] 1
  smooth : Ev (ContDiff ℝ ∞ Z)
  compact : Ev (HasCompactSupport Z)
  sub : Ev (tsupport Z ⊆ region d.m I)
  bound (x : Hy X4) :
    Ev (x ∈ region d.m I) → ‖Z x‖ + z d.m (sp x) * ‖fderiv ℝ Z x‖ ≲[b] J

structure Receipt (d : Hy Data) (P : Hy (Set Params)) (b : Budget)
    (A ε τ : Hy ℝ) (y : Family (Params → Load d.m)) (k : Hy TensorField) : Prop where
  regular : Ev (∀ p ∈ P, Regular k p (shell d.m))
  zero : Ev (∀ p ∈ P, y p = 0 → k p = 0)
  jets (p : Hy Params) (n : ℕ) :
    Ev (p ∈ P) → (∫ x in exterior d.m, jnorm n (fun q => k q x) p) ≲[b] A
  weak (θ : Hy X4) (I : Hy (Set ℝ)) (Z : Hy (X4 → M4)) (J : Hy ℝ) :
    Testing d P b θ I Z J →
    (∫ x, EE.pair (d.residual k θ x) (Z x)) ≲[b] (ε + |τ * A / d.δ|) * J

/-! ## Contract -/

structure Valid (o : Ops) : Prop where
  sound {d : Hy Data} {p : Hy Params} :
    Shape d p →
    Ev (o.neat d p) ∧ SoundSlice (o.form d p) (o.velocity d p) (o.gauge d p)
  cost {d : Hy Data} {p : Hy Params} {b : Budget} {F : Hy ℝ} :
    Offer o d p b F → Cost o d p b F
  receipt {d : Hy Data} {P : Hy (Set Params)} {b : Budget}
      {F A ε τ c K : Hy ℝ} {y : Family (Params → Load d.m)} :
    Terms o d P b F A ε τ c K y →
    Receipt d P b A ε τ y (o.emit d P ε y)

class Theory : Prop where
  ops : ∃ o, Valid o

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
