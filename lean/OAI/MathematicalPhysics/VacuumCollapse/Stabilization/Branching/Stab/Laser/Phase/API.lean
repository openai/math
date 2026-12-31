module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase

/-!
# Nonfocusing phase-shift parametrix interface

See Hm ("Propagation outside the nodes"), Hn4.1 and [V] L3, N4.1.
The certificate `Lit` is pointwise; in particular one can splice across
a buffer free of packets. It does not use ray coordinates or require
a bound on the number of tubes.

* `Theory.local_parametrix` gives the local criterion for the Laser
  linear theory.
* `Theory.long` is a model with low energy growth on slabs of
  logarithmic length. The hypothesis supplies a red patch and a rule
  selecting whole tail packets inside it.
* `Theory.repair` gives a weighted correction on an outflow chamber.
  Support is preserved at an inner rim. Used for retarded estimates,
  keeping feedback in the baseline equation; the correction vanishes
  away from the packet.

All matrices normalized with 00 entry -1. Residual convention `wc`.
Spatial derivatives measured in fixed Cartesian coordinates.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Filter Set MeasureTheory SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Gauge

sb_fix_matrix

variable {ι : Type} [Fintype ι]

/-! ## Pointwise certificate -/

def H (s : Scale) : Hy ℝ := s.K ^ (1 / 100000 : ℝ)
def small (s : Scale) : Hy ℝ := s.K ^ (-1 / 8 : ℝ)

abbrev Coeff (ι : Type) := V 4 → LC ι ℝ
abbrev Field (ι : Type) := V 4 → ι → ℝ

def principal (P : Coeff ι) : V 4 → Mat 4 4 := fun x => (P x).a

def high : ℕ∞ω := 100000

/-- Uniform hyperbolicity. -/
structure Sound (A : Hy (Mat 4 4)) : Prop where
  good : Ev (GoodA A)
  limit : ∃ A₀ : Mat 4 4, GoodA A₀ ∧ Near (𝓝 A₀) A

/-- Bounds not involving the large potential. -/
structure Substrate (P : Hy (Coeff ι)) (x : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ high P x)
  sound : Sound ((P x).a)
  grad_a : ‖grad (principal P) x‖ ≲ 1
  b : ‖(P x).b‖ ≲ 1

/-- Packet mask and phase-shift data. -/
structure Glass (ι : Type) where
  r : V 4 → ℝ
  φ : V 4 → ℝ
  g : V 4 → Mat 4 4
  μ : Field ι
  B : Field ι
  D : Field ι

namespace Glass

def k (z : Glass ι) (x : V 4) : V 3 :=
  sp (grad z.φ x)

def eik (z : Glass ι) (x : V 4) : ℝ :=
  grad z.φ x ⬝ᵥ (z.g x *ᵥ grad z.φ x)

def spike (z : Glass ι) (K : ℝ) (x : V 4) : Matrix ι ι ℝ :=
  K • Matrix.vecMulVec (z.D x) (z.μ x)

end Glass

/-- Geometry inside the mask. For the local and slab parametrix we
also ask for the transverse curvature bound (`strict`), used instead of
frame data. -/
structure Beam (s : Scale) (A : Hy (Mat 4 4)) (z : Hy (Glass ι))
    (x : Hy (V 4)) (strict : Prop := True) : Prop where
  cdφ : Ev (ContDiffAt ℝ 6 z.φ x)
  cdg : Ev (ContDiffAt ℝ 6 z.g x)
  cdμ : Ev (ContDiffAt ℝ 6 z.μ x)
  gradφ : ‖j2 (grad z.φ) x‖ ≲ H s
  lowg : ‖grad z.g x‖ ≲ 1
  g : ‖j2 z.g x‖ ≲ H s
  μ : ‖j2 z.μ x‖ ≲ H s
  good : Ev (GoodA (z.g x))
  close : ‖z.g x - A‖ ≲ H s / s.K
  eik : ‖j1 z.eik x‖ ≲ H s / s.K
  nonzero : 1 ≲ H s * ‖z.k x‖
  angular : strict → ∀ Y Z : Hy (V 3), Ev (Y ⬝ᵥ z.k x = 0) → Ev (Z ⬝ᵥ z.k x = 0) →
    Z ⬝ᵥ (fderiv ℝ z.k x (tx 0 Y)) ≲ ‖z.k x‖ * ‖Y‖ * ‖Z‖

structure Geometry (s : Scale) (A : Hy (Mat 4 4)) (z : Hy (Glass ι))
    (x : Hy (V 4)) (strict : Prop := True) : Prop where
  cdr : Ev (ContDiffAt ℝ 6 z.r x)
  r : ‖j2 z.r x‖ ≲ H s
  beam : Ev (z.r x < 5) → Beam s A z x strict

/-- Carrier, amplitude and local-potential matching. -/
structure Power (s : Scale) (P : Hy (Coeff ι)) (z : Hy (Glass ι))
    (x : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ 2 z.B x)
  cont : Ev (ContinuousAt z.D x)
  support : Ev (1 < z.r x → z.B x = 0 ∧ z.D x = 0)
  B : ‖z.B x‖ ≲ small s
  D : ‖z.D x‖ ≲ small s
  wave : ‖wc P z.B x‖ ≲ small s
  error : ‖grad z.B x - s.K • (fun i => grad z.φ x i • z.D x)‖ ≲ small s
  potential : ‖(P x).c - z.spike s.K x‖ ≲ 1

/-- Full pointwise hypothesis. -/
structure Lit (s : Scale) (P : Hy (Coeff ι)) (z : Hy (Glass ι))
    (x : Hy (V 4)) (strict : Prop := True) : Prop where
  base : Substrate P x
  geo : Geometry s ((P x).a) z x strict
  power : Power s P z x

/-! ## The long slab -/

def Periodic {E : Type} (f : V 4 → E) : Prop :=
  ∀ t : ℝ, Micro.TPer (fun x => f (tx t x))

/-- Low growth for a slab model: homogeneous solutions exist and the
cost from bottom energy to any slice energy is polynomial. -/
structure Low (s : Scale) (M : Hy (Coeff ι)) (a b : Hy ℝ) : Prop where
  per : Ev (Periodic M)
  good : ∀ x : Hy (V 4), Ev (x 0 ∈ Icc a b) → Substrate M x
  solves : ∀ u₀ u₁ : Hy (V 3 → ι → ℝ),
    Ev (Micro.TPer u₀ ∧ Micro.TPer u₁ ∧ ContDiff ℝ high u₀ ∧ ContDiff ℝ high u₁) →
    ∃ u : Hy (Field ι),
    Ev (Periodic u ∧
      (∀ x, u (tx a x) = u₀ x ∧ pd 0 u (tx a x) = u₁ x) ∧
      ∀ x, x 0 ∈ Icc a b → ContDiffAt ℝ 2 u x ∧ wc M u x = 0) ∧
    ∀ t r : Hy ℝ, Ev (t ∈ Icc a b) →
      ((fun x => j1 u (tx a x)) ≲g[L2 Micro.tvol] r) →
      ((fun x => j1 u (tx t x)) ≲g[s.poly, L2 Micro.tvol] r)

/-- Recipe for isolating a group of packets in a red patch. `Q` is a
mild backdrop. The patch `ρ < 4` lies in one period cell; `S` selects
whole packets (`r ≤ 1`), away from the patch edge. -/
structure Isolate (s : Scale) (P Q : Hy (Coeff ι)) (z : Hy (Glass ι))
    (a b : Hy ℝ) (ρ : Hy (V 4 → ℝ)) (S : Hy (Set (V 4))) : Prop where
  lt : Ev (a < b)
  length : b - a ≲ Real.log s.K
  per : Ev (Periodic Q)
  mild : ∀ x : Hy (V 4), Substrate Q x ∧ ‖(Q x).c‖ ≲ 1
  cd : Ev (ContDiff ℝ high ρ)
  patch : ∀ x : Hy (V 4), Ev (ρ x < 4) →
    Ev (‖sp x‖ < 1 / 3) ∧ ‖j2 ρ x‖ ≲ 1 ∧ Lit s P z x
  select : Ev (∀ x : V 4, x 0 ∈ Icc a b → ρ x < 4 → z.r x ≤ 1 →
    (∀ᶠ y in 𝓝 x, y ∈ S ↔ x ∈ S) ∧ (x ∈ S → ρ x ≤ 1))

def Fits (P Q : Coeff ι) (z : Glass ι) (a b : ℝ) (ρ : V 4 → ℝ) (S : Set (V 4))
    (M : Coeff ι) : Prop :=
  ∀ x, x 0 ∈ Icc a b → ‖sp x‖ < 1 / 2 →
    (((ρ x ≤ 1 ∧ (x ∈ S ∨ 1 < z.r x)) ∨ P x = Q x) → M x = P x) ∧
    (4 ≤ ρ x → M x = Q x)

/-! ## The supported estimate -/

def outer (x : V 4) : ℝ := rad (sp x)

def cylinder (R a b : ℝ) : Set (V 4) :=
  {x | x 0 ∈ Icc a b ∧ outer x ≤ R}

def active (R a b : ℝ) (σ : V 4 → ℝ) : Set (V 4) :=
  {x | x ∈ cylinder R a b ∧ -1 ≤ σ x}

/-- A covector cutting uniformly spacelike levels, increasing to the future. -/
structure Outflow (A : Hy (Mat 4 4)) (n : Hy (V 4)) : Prop where
  timelike : Ev (n ⬝ᵥ (A *ᵥ n) < 0)
  margin : 1 ≲ n ⬝ᵥ (A *ᵥ n)
  sign : Ev ((A *ᵥ n) 0 < 0)

namespace Engine

def avg (g : Mat 4 4) : Mat 4 4 := (2:ℝ)⁻¹ • (g + gᵀ)
def stain (g : Mat 4 4) (p : V 4) := (p ⬝ᵥ (g *ᵥ p)) * (p ⬝ᵥ p)⁻¹
def tune (g : Mat 4 4) (p : V 4) : Mat 4 4 := avg g - stain g p • 1
def clock (G : Mat 4 4) (u : V 4) : ℝ := (G *ᵥ u) 0
def fly (G : Mat 4 4) (u : V 4) : V 4 := (clock G u)⁻¹ • (G *ᵥ u)

end Engine

/-- The ray field, normalized in time, after slightly adjusting the
co-metric to make the phase exactly optical. -/
def ray (z : Glass ι) (x : V 4) : V 4 :=
  Engine.fly (Engine.tune (z.g x) (grad z.φ x)) (grad z.φ x)

/-- Local energy data along a packet. Used only inside the mask.
`frame` stores vector fields as rows. The advected shift's derivatives
will first be estimated after applying this frame. -/
structure RayMeter where
  age : V 4 → ℝ
  frame : V 4 → Mat 4 4

def RayMeter.wash (m : RayMeter) (X : V 4 → V 4) (ε : ℝ) (x : V 4) : ℝ :=
  fderiv ℝ m.age x (X x) - 2 * ε - (jacmat X x).trace

def RayMeter.conn (m : RayMeter) (X : V 4 → V 4) (x : V 4) : Mat 4 4 :=
  (fderiv ℝ m.frame x (X x) + m.frame x * (-(jacmat X x)ᵀ)) * (m.frame x)⁻¹

/-- Time/damping condition on a beam. We want a positive damping rate
`wash` for transport (working in squared-energy weight
`exp(2 ε t - age)`); and negligible commutator coefficients `conn`
relative to the damping. This permits a long continuation with
slow deformation of rays: one can use a nearly commuting frame from
transported coordinates, and `age` incorporating the log Jacobian
to pay for the divergence. -/
structure Lease (s : Scale) (m : Hy RayMeter) (X : Hy (V 4 → V 4))
    (ε : Hy ℝ) (x : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ 2 m.age x)
  clock : ‖j2 m.age x‖ ≲ H s ^ 32
  span : Ev (|m.age x| ≤ 12 * Real.log (H s))
  frame_cd : Ev (ContDiffAt ℝ 1 m.frame x)
  size : ‖m.frame x‖ ≲ H s ^ 12
  grad : ‖fderiv ℝ m.frame x‖ ≲ H s ^ 40
  unit : Ev (IsUnit (m.frame x).det)
  inv : ‖(m.frame x)⁻¹‖ ≲ 1
  wash_pos : Ev (0 < m.wash X ε x)
  wash_large : 1 ≲ m.wash X ε x
  strain : ‖m.conn X x‖ ≺₀ m.wash X ε x

/-- Geometry of the extended interval, with `σ < 0` the region of
vanishing. No time/spatial periodicity required here. -/
structure Chamber (s : Scale) (P : Hy (Coeff ι)) (z : Hy (Glass ι))
    (R : ℝ) (a b : Hy ℝ) (σ : Hy (V 4 → ℝ)) (ε : Hy ℝ) : Prop where
  radius : R ∈ Ioo 0 (2 / 5)
  lt : Ev (a < b)
  rim : ∀ x : Hy (V 4), Ev (x ∈ cylinder R a (b + 1)) →
    Ev (ContDiffAt ℝ 7 σ x) ∧ ‖σ x‖ ≲ 1 ∧ ‖j2 (grad σ) x‖ ≲ 1
  inside : ∀ x : Hy (V 4), Ev (x ∈ cylinder R a (b + 1) ∧ |σ x| ≤ 1) →
    Outflow ((P x).a) (grad σ x) ∧ 1 ≲ ‖sp (grad σ x)‖
  outside : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Hy (V 4),
    Ev (x ∈ cylinder R a (b + 1) ∧ R - δ < outer x) →
    Ev (σ x < -1) ∨ Ev (1 < σ x) ∧ Outflow ((P x).a) (grad outer x)
  lit : ∀ x : Hy (V 4), Ev (x ∈ active R a (b + 1) σ) → Lit s P z x False
  time : ∃ m : Hy RayMeter, ∀ x : Hy (V 4),
    Ev (x ∈ active R a (b + 1) σ ∧ z.r x < 5) → Lease s m (ray z) ε x

def principalOp (P : Coeff ι) (u : Field ι) (x : V 4) : ι → ℝ :=
  boxJet (P x).a (hess u x)

def defect (K : ℝ) (P : Coeff ι) (z : Glass ι) (u v : Field ι)
    (x : V 4) : ι → ℝ :=
  wc P v x - z.spike K x *ᵥ u x

def weight {E : Type} [SMul ℝ E] (ε : ℝ) (f : V 4 → E) (x : V 4) : E :=
  Real.exp (ε * x 0) • f x

/-- A bounded baseline response through one extra unit. -/
structure Baseline (P : Hy (Coeff ι)) (R : ℝ) (a b : Hy ℝ)
    (σ : Hy (V 4 → ℝ)) (ε : Hy ℝ) (u : Hy (Field ι)) : Prop where
  rate : ε ≲ 1
  cd : Ev (∀ x ∈ cylinder R a (b + 1), ContDiffAt ℝ 6 u x)
  vanishes : Ev (∀ x ∈ cylinder R a (b + 1), σ x < 0 → u x = 0)
  init : Ev (∀ x ∈ cylinder R a (b + 1), x 0 = a → j1 u x = 0)
  bound : weight ε (j1 u) ≲g[L2 (volume.restrict (active R a (b + 1) σ))] 1
  wave : weight ε (principalOp P u) ≲g[L2 (volume.restrict (active R a (b + 1) σ))] 1

structure Repair (s : Scale) (P : Hy (Coeff ι)) (z : Hy (Glass ι))
    (R : ℝ) (a b : Hy ℝ) (σ : Hy (V 4 → ℝ)) (ε : Hy ℝ)
    (u v : Hy (Field ι)) : Prop where
  cd : Ev (∀ x ∈ cylinder R a b, ContDiffAt ℝ 2 v x)
  vanishes : Ev (∀ x ∈ cylinder R a b, σ x < 0 ∨ z.B x = 0 → v x = 0)
  init : Ev (∀ x ∈ cylinder R a b, x 0 = a → j1 v x = 0)
  small : weight ε v ≺₀g[L2 (volume.restrict (active R a b σ))] 1
  bound : weight ε (j1 v) ≲g[L2 (volume.restrict (active R a b σ))] s.K
  error : weight ε (defect s.K P z u v) ≺₀g[L2 (volume.restrict (active R a b σ))] 1

/-! ## Interface -/

class Theory : Prop where
  /-- Uniformization on shrinking sets. -/
  thicken {ι : Type} [Fintype ι] (s : Scale) (P : Hy (Coeff ι)) (z : Hy (Glass ι))
    (d : Hy (V 4 → ℝ))
    (h : ∀ x : Hy (V 4), d x ≺ 1 → Lit s P z x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Hy (V 4), Ev (|d x| < δ) → Lit s P z x

  local_parametrix {ι : Type} [Fintype ι] (s : Scale) (p : V 4) (P : Hy (Coeff ι))
    (z : Hy (Glass ι))
    (h : ∀ x : Hy (V 4), Near (𝓝 p) x → Lit s P z x) :
    Parametrix s p P

  long {ι : Type} [Fintype ι] {s : Scale} {P Q : Hy (Coeff ι)} {z : Hy (Glass ι)}
    {a b : Hy ℝ} {ρ : Hy (V 4 → ℝ)} {S : Hy (Set (V 4))}
    (h : Isolate s P Q z a b ρ S) :
    ∃ M : Hy (Coeff ι), Low s M a b ∧ Ev (Fits P Q z a b ρ S M)

  repair {ι : Type} [Fintype ι] {s : Scale} {P : Hy (Coeff ι)} {z : Hy (Glass ι)}
    {R : ℝ} {a b ε : Hy ℝ} {σ : Hy (V 4 → ℝ)} {u : Hy (Field ι)}
    (h : Chamber s P z R a b σ ε)
    (hu : Baseline P R a b σ ε u) :
    ∃ v : Hy (Field ι), Repair s P z R a b σ ε u v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase
