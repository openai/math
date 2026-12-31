module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Packet interfaces

A single Gaussian packet built along a ray. `BeamAPI` gives its local,
pre-cutoff version with complex phase and an augmented Einstein operator.
`PacketAPI` gives a packet after cutoff: localized, in exact axial gauge,
solving the actual linearized Einstein equations up to tiny error.
See Mb2.

We use NSA estimates through all standard orders. `r` is the relative
wavelength. Errors smaller than all powers of `r` are called tiny here.
All coordinates and fields in this file are physical (on the punctured space).
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Operators -/

abbrev CField := V 4 → Ten ℂ

section
variable {ι κ : Type}

def realPart : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  .pi fun i => Complex.reCLM.comp (.proj i)

def imagPart : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  .pi fun i => Complex.imCLM.comp (.proj i)

def packC : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℂ) :=
  .pi fun i =>
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj i).prodMap (.proj i))

@[simp] theorem realPart_apply (x : ι → ℂ) (i : ι) : realPart x i = (x i).re := rfl
@[simp] theorem imagPart_apply (x : ι → ℂ) (i : ι) : imagPart x i = (x i).im := rfl
@[simp] theorem packC_re (x : (ι → ℝ) × (ι → ℝ)) (i : ι) : (packC x i).re = x.1 i := rfl
@[simp] theorem packC_im (x : (ι → ℝ) × (ι → ℝ)) (i : ι) : (packC x i).im = x.2 i := rfl

abbrev cx (A : Matrix κ ι ℝ) := A.map Complex.ofReal

end

/-- Complex-linear extension. -/
def gravC (g : Fabric) (h : CField) : CField :=
  fun x => packC (gravLin g (fun y => realPart (h y)) x, gravLin g (fun y => imagPart (h y)) x)

def box (g : Fabric) (h : CField) : CField :=
  fun x => boxJet (met g x)⁻¹ (rj2 h x).2

def axial (l : V 4) : Mat 4 10 :=
  samples fun h => mat h *ᵥ l

theorem axial_mulVec (l : V 4) (h : Ten ℝ) : axial l *ᵥ h = mat h *ᵥ l := by
  apply samples_mulVec
  · intro a b; rw [map_add, Matrix.add_mulVec]
  · intro c a; rw [map_smul, Matrix.smul_mulVec]

def aug (r : ℝ) (g : Fabric) (L : VField) (h : CField) : CField :=
  fun x =>
    let c := cx (axial (L x))
    gravC g h x + (r^2)⁻¹ • ((cᵀ * c) *ᵥ h x)

def eik (g : Fabric) (φ : V 4 → ℂ) (x : V 4) : ℂ :=
  let z := (rj1 φ x).2
  z ⬝ᵥ (cx ((met g x)⁻¹) *ᵥ z)

def wave (r : ℝ) (φ : V 4 → ℂ) (A : CField) : CField :=
  fun x => Complex.exp (Complex.I * φ x / r) • A x

/-- Remove only the real oscillatory phase. -/
def demod (r : ℝ) (φ : V 4 → ℂ) : CField → CField :=
  wave r (fun x => -((φ x).re : ℂ))

/-! ## Input -/

/-- Data for constructing a single beam. Its phase gradient is
`freq` (allowed either sign) times the transported null covector. -/
structure BeamPath where
  g : Fabric
  x : V 4
  p : V 3
  freq : ℝ
  lo : ℝ
  hi : ℝ
  L : VField
  H : Ten ℂ
deriving Inhabited

namespace BeamPath

variable (d : BeamPath)

def interval : Set ℝ := Set.Ioo d.lo d.hi

def center (q : ℝ) : V 4 := Flight.pos (met d.g) d.x d.p q

def covector (q : ℝ) : V 4 :=
  d.freq • cov (met d.g) q (ray (met d.g) (d.x 0) (sp d.x, d.p) q)

def tube (w : ℝ) : Set (V 4) :=
  {y | y 0 ∈ d.interval ∧ dist y (d.center (y 0)) < w * rad (d.center (y 0))}

end BeamPath

def width (r : ℝ) : ℝ := r ^ (0.33 : ℝ)

/-- Estimates in units `δ rad` around `x`. -/
abbrev Grade [Zoom] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (δ bound : Hy ℝ) (f : Hy (V 4 → F)) (x : Hy (V 4)) : Prop :=
  AllJetAt subp bound (fun y => f (x + (δ * rad x) • y)) 0

section
variable [Zoom] [Depth]

def TinyJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Hy (V 4 → F)) (x : Hy (V 4)) : Prop :=
  ∀ n : ℕ, Grade 1 (r^n) f x

/-- Sliced metric in a level-2 standard compact container. Also cylinder
jets macro bounded. -/
structure Background (g : Hy Fabric) : Prop where
  compact : ∃ K : Hy (Set (Ten ℝ)), Std 2 K ∧
    Ev (IsCompact K ∧ (∀ z ∈ K, Sliced (mat z)) ∧ ∀ x ∈ X, g x ∈ K)
  jet {x : Hy (V 4)} : Ev (x ∈ X) →
    AllJetAt mac 1 (fun y => g (x + rad x • y)) 0

structure Input (d : Hy BeamPath) : Prop where
  bg : Background d.g
  event : Ev (d.x ∈ X ∧ d.x 0 ∈ d.interval)
  left : Real.log (1 + |d.lo|) ≲[subp] 1
  right_log : Real.log (1 + |d.hi|) ≲[subp] 1
  freq : d.freq ≐[subp] 1
  through : Ev (∀ q ∈ d.interval, Through (met d.g) X (d.x 0) (sp d.x, d.p) q)
  radius {q : Hy ℝ} : Ev (q ∈ d.interval) → rad (d.center q) ≐[subp] 1 + |q|
  size : rad d.x ≐[subp] 1
  speed {q : Hy ℝ} : Ev (q ∈ d.interval) → ‖d.covector q‖ * rad (d.center q) ≐[subp] 1
  flow {q : Hy ℝ} : Ev (q ∈ d.interval) → ∀ w : Hy Phase,
    Flight.phaseNorm (d.center q)
      (phaseD (ray (met d.g)) (d.x 0) (sp d.x, d.p) q w) ≲[subp] ‖w‖
  axis {y : Hy (V 4)} : Ev (y ∈ d.tube (width r)) → Grade 1 1 d.L y
  trans {q : Hy ℝ} : Ev (q ∈ d.interval) →
    (d.covector q ⬝ᵥ d.L (d.center q)) * rad (d.center q) ≐[subp] 1
  pol : Ev (cx (einSymbol (d.g d.x) (d.covector (d.x 0))) *ᵥ d.H = 0 ∧
    cx (axial (d.L d.x)) *ᵥ d.H = 0)
  pol_size : ‖d.H‖ ≲[subp] 1

/-! ## Raw beam -/

def realHess (d : BeamPath) (φ : V 4 → ℂ) : Prop :=
  ∀ v w : V 4,
    (fderiv ℝ (fderiv ℝ φ) d.x v w).re =
      d.covector (d.x 0) ⬝ᵥ Coord.christApply (met d.g) d.x v w

structure PhaseSpec (d : Hy BeamPath) (φ : Hy (V 4 → ℂ)) : Prop where
  slow {y : Hy (V 4)} : Ev (y ∈ d.tube (width r)) → Grade 1 1 φ y
  ray : Ev (∀ q ∈ d.interval, φ (d.center q) = 0 ∧
    ∀ i, pd i φ (d.center q) = d.covector q i)
  hess : Ev (realHess d φ)
  pos : Ev (∀ y ∈ d.tube (width r), 0 ≤ (φ y).im)
  lower {y : Hy (V 4)} : Ev (y ∈ d.tube (width r)) →
    (dist y (d.center (y 0)) / rad y)^2 ≲[subp] (φ y).im

structure AmplitudeSpec (d : Hy BeamPath) (A : Hy CField) : Prop where
  slow {y : Hy (V 4)} : Ev (y ∈ d.tube (width r)) → Grade 1 (rad y)⁻¹ A y
  event : ‖A d.x - d.H‖ ≲[subp] r

structure BeamSpec (d : Hy BeamPath) (φ : Hy (V 4 → ℂ)) (A : Hy CField) : Prop where
  phase : PhaseSpec d φ
  amp : AmplitudeSpec d A
  eikonal {y : Hy (V 4)} : Ev (y ∈ d.tube (width r)) → TinyJet (eik d.g φ) y
  augmented {y : Hy (V 4)} : Ev (y ∈ d.tube (width r)) →
    TinyJet (wave r (-φ) (aug r d.g d.L (wave r φ A))) y

/-! ## Packet -/

def strip (d : BeamPath) (r : ℝ) : Set (V 4) :=
  d.tube (r ^ (0.49996 : ℝ)) ∩ {y | |y 0 - d.x 0| < r ^ (0.33 : ℝ)}

structure PacketInput (α : Hy ℝ) (d : Hy BeamPath) : Prop extends Input d where
  vac : Ev (Cap α (grav d.g))
  past (n : ℕ) : (1 + |d.lo|)⁻¹ ≲[subp] r^n
  /-- Either the upper endpoint also escapes, or it is macroscopic
  and we can cut the wave off above the cap. -/
  future : (∀ n : ℕ, (1 + |d.hi|)⁻¹ ≲[subp] r^n) ∨
    ((d.hi - d.x 0 ≐[subp] 1) ∧ ∃ ε : Hy ℝ, (ε ≐[subp] 1) ∧ Ev (0 < ε ∧
      ∀ y ∈ d.tube (width r), d.hi - ε < y 0 → y ∉ region α))

structure PacketSpec (α : Hy ℝ) (d : Hy BeamPath) (φ : Hy (V 4 → ℂ)) (A h : Hy CField) : Prop where
  phase : PhaseSpec d φ
  amp : AmplitudeSpec d A
  core : Ev (Set.EqOn h (wave r φ A) (strip d r))
  full {y : Hy (V 4)} : Ev (y ∈ d.tube (width r) ∧ |y 0 - d.x 0| < width r) →
    TinyJet (h - wave r φ A) y
  support : Ev (tsupport h ⊆ d.tube (r ^ (0.49995 : ℝ)))
  axial_zero : Ev (∀ y, cx (axial (d.L y)) *ᵥ h y = 0)
  profile {y : Hy (V 4)} : Ev (y ∈ X) → Grade (r ^ (0.5001 : ℝ)) 1 (demod r φ h) y
  box_profile {y : Hy (V 4)} : Ev (y ∈ X) →
    Grade (r ^ (0.5001 : ℝ)) r⁻¹ (demod r φ (box d.g h)) y
  jet {y : Hy (V 4)} : Ev (y ∈ X) → Grade r 1 h y
  residual {y : Hy (V 4)} : Ev (y ∈ region α) → TinyJet (gravC d.g h) y

end

class BeamAPI : Prop where
  make [Zoom] [Depth] [Early] [Slow] {d : Hy BeamPath} :
    Input d → ∃ (φ : Hy (V 4 → ℂ)) (A : Hy CField), BeamSpec d φ A

class PacketAPI : Prop where
  make [Zoom] [Depth] [Early] [Slow] {α : Hy ℝ} {d : Hy BeamPath} :
    PacketInput α d →
      ∃ (φ : Hy (V 4 → ℂ)) (A h : Hy CField), PacketSpec α d φ A h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
