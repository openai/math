module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.BeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.TransportAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Raw WKB beams

Single packets for IV.Mc. We need high-order approximate vacuum, including
through the rim, and phase-accurate amplitudes in the expanding chamber.
Start with the physical Gaussian beam construction from SmoothBranching.
Change gauge upon entry, then work in wave reduction for small shifts of
the background; use the same phase in the adjoint, forced.

All results here are on single tubes *before* any cutoff, periodization,
or global solve. In particular estimates are made after stripping off
the full complex phase.

This is our version of the raw packet propagation in IV.Mb2, and the
single-wave part of IV.Mb4. We only need Gaussian profiles; instead
of a linear phase and Schwartz amplitude we use an eikonal complex
phase (to high accuracy, not necessarily exact) and smooth slow amplitude.
Then the transverse paraxial evolution is absorbed into phase curvature
and a scalar half-density. For Mb3–4, instead of building the emitted
triple beam explicitly we build a test beam for the adjoint with forcing.
Also the shift is an actual change of background coefficients here,
not formal in a nilpotent variable; in particular the rule multiplying
the amplitude by a rotation applies directly.

`RawAPI` is the result used in other directories. Inputs: a ray and
background in physical Cartesian spacetime (`Physical`) and in the
expanding chart (`Base`); change of coordinates (`Chart`); and event
polarization (`Target`, desired leading amplitude modulo symbol gauge).
Output: physical and chamber beams, each specified by phase and
amplitude; `Raw` gives all-chamber properties (including access to
shifted and adjoint beams), `Bridge` gives physical properties and
matching. One way to think of it: put a physical beam (in axial
gauge to high accuracy) into chamber wave gauge upon entering. This
avoids having to perform a two-way transport construction in chamber
coordinates across the spacetime. We use the sharper decay of the
physical construction to bound this change of gauge.

Proof files:

* `Lift`: forced inversion, assuming a solver on the ray;
* `Wave`: demodulation for systems like our wave reduction;
* `Flow`: ray transport; forced beam construction from directional stability;
* `Scattering`: directional stability for the systems in use; beam shifts
  and adjoints;
* `Chart`: change of coordinates, compatibility of labels and polarizations;
* `Proof`: entry into gauge; link to physical Gaussian beam; assembly.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced
open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ### Operators -/

abbrev CF (I : Type) := V 4 → I → ℂ

section
variable {I J : Type}

def complexify (L : (V 4 → I → ℝ) → (V 4 → J → ℝ)) (u : CF I) : CF J :=
  fun x => packC (L (fun y => realPart (u y)) x, L (fun y => imagPart (u y)) x)

def osc (r : ℝ) (φ : V 4 → ℂ) (A : CF I) : CF I :=
  fun x => Complex.exp (Complex.I * φ x / r) • A x

variable [Fintype I]

def runC (L : V 4 → LC I ℝ) : CF I → CF I :=
  complexify fun v x => (L x).resid (j2 v x)

def conjugated (r : ℝ) (φ : V 4 → ℂ) (L : V 4 → LC I ℝ) (A : CF I) : CF I :=
  osc r (-φ) (runC L (osc r φ A))

def transposed [DecidableEq I] (L : V 4 → LC I ℝ) : V 4 → LC I ℝ :=
  (LC.formal fun t x => L (tx t x)).uncurry

end

/-! ### Geometry -/

/-- An entering geodesic in the full expanding chart. Use the open
interval (lo,hi). Apply the gauge correction across (gate₁,gate₂);
allow the background operator to change after pass. The beam is
normalised at the event. ξ is signed. -/
structure Lane where
  lo : ℝ
  gate₁ : ℝ
  gate₂ : ℝ
  pass : ℝ
  event : ℝ
  hi : ℝ
  z : ℝ → V 4
  ξ : ℝ → V 4
deriving Inhabited

def Lane.interval (l : Lane) := Ioo l.lo l.hi

def Lane.tube (l : Lane) (r : ℝ) : Set (V 4) :=
  {x | x 0 ∈ l.interval ∧ dist x (l.z (x 0)) < r ^ (0.36 : ℝ)}

/-- Encoded metric, parameters and damping data in chamber coordinates. -/
structure BackgroundE where
  u : V 4 → Ten ℝ
  p : V 4 → Param
  energies : V 4 → Energies
deriving Inhabited

def scaleE (x : V 4) : ℝ := 2 * x 0

namespace BackgroundE

variable (b : BackgroundE)

def jet (x : V 4) := (b.p x, j1 b.u x)

def data (x : V 4) := (b.jet x, j1 b.energies x)
def settings (x : V 4) := (b.p x).1.1
def metric (x : V 4) := mat (phys (scaleE x) (b.u x))
def L (x : V 4) : LC SymIx ℝ := form.lin (b.p x, j2 b.u x)
def dC : CField → CF Ix := complexify (dConstraint b.p b.u 0)

structure Point (b : BackgroundE) (x : V 4) : Prop where
  good : Good (b.u x)
  params_eq : b.p x = params b.settings scaleE 0 0 x
  gauge : C (b.jet x) = 0

structure Ray (b : BackgroundE) (l : Lane) (t : ℝ) : Prop where
  time : l.z t 0 = t
  null : RayNull (b.u (l.z t)) (l.ξ t)
  pos : HasDerivAt l.z (rayVel (body (b.u (l.z t))) (l.ξ t)) t
  cov : HasDerivAt l.ξ (rayDK (b.jet (l.z t)) (l.ξ t)) t

/-! ### Transport conventions -/

def a (x : V 4) := psym (b.u x)

def velocity (φ : V 4 → ℂ) (x : V 4) :=
  cx (b.a x) *ᵥ (j1 φ x).2

def divergence (φ : V 4 → ℂ) (x : V 4) : ℂ :=
  ∑ i, pd i (b.velocity φ) x i

variable (l : Lane)

def q (t : ℝ) : ℝ := (b.a (l.z t) *ᵥ l.ξ t) 0

def R (t : ℝ) := rayGen (b.jet (l.z t)) (l.ξ t)

/-- Half-density scalar. -/
def divRate (φ : V 4 → ℂ) (t : ℝ) : ℂ :=
  -b.divergence φ (l.z t) / (2 * b.q l t)

/-- Effect of adding r Δ to the principal matrix. -/
def Y (Δ : V 4 → Mat 4 4) (t : ℝ) : ℝ :=
  -bil (Δ (l.z t)) (l.ξ t) (l.ξ t) / (2 * b.q l t)

def rotation (Δ : V 4 → Mat 4 4) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (∫ s in l.gate₂..t, b.Y l Δ s : ℝ))

def scalar (φ : V 4 → ℂ) (Δ : V 4 → Mat 4 4) (t : ℝ) : ℂ :=
  b.divRate l φ t + Complex.I * b.Y l Δ t

def Lorenz (t : ℝ) (k : Ten ℂ) : Prop :=
  cx (sC (b.u (l.z t)) (l.ξ t)) *ᵥ k = 0

def Transport (φ : V 4 → ℂ) (Δ : V 4 → Mat 4 4) (a : ℝ → Ten ℂ) (t : ℝ) : Prop :=
  HasDerivAt a (cx (b.R l t) *ᵥ a t + b.scalar l φ Δ t • a t) t

def Backward (φ : V 4 → ℂ) (Δ : V 4 → Mat 4 4) (f a : ℝ → Ten ℂ) (t : ℝ) : Prop :=
  HasDerivAt a
    (-(cx ((b.R l t)ᵀ) *ᵥ a t) + b.scalar l φ Δ t • a t +
      (Complex.I / (2 * b.q l t)) • f t)
    t

end BackgroundE

/-! ### Decoding -/

def decodeC (u : Ten ℝ) (k : Ten ℂ) : Ten ℂ :=
  packC (vary 0 u (realPart k), vary 0 u (imagPart k))

/-- Metric variation in Cartesian components at ofF x. -/
def BackgroundE.here (b : BackgroundE) (x : V 4) (k : Ten ℂ) : Ten ℂ :=
  cx (pullMat (frameF x)⁻¹) *ᵥ decodeC (b.u x) k

def BackgroundE.away (b : BackgroundE) (A : CField) : CField :=
  fun y => b.here (toF y) (A (toF y))

/-! ### Grades -/

def decay (t : ℝ) : ℝ := Real.exp (-t / 2)

section
variable [Zoom] [Depth] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def OnTube (l : Hy Lane) (bound : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ ⦃x : Hy (V 4)⦄, Ev (x ∈ l.tube r) → AllJetAt subp bound f x

def Decays (l : Hy Lane) (f : Hy (V 4 → E)) : Prop :=
  ∀ ⦃x : Hy (V 4)⦄, Ev (x ∈ l.tube r) → AllJetAt subp (decay (x 0)) f x

def NullJet (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop :=
  ∀ n : ℕ, AllJetAt subp (r ^ n) f x

namespace NullJet

variable {x : Hy (V 4)} {f g : Hy (V 4 → E)}

lemma congr (h : NullJet f x) (e : Ev (g =ᶠ[𝓝 x] f)) : NullJet g x :=
  fun n => (h n).congr e

lemma zero : NullJet (E := E) 0 x := fun _ => .zero

lemma of_zero (h : Ev (f =ᶠ[𝓝 x] 0)) : NullJet f x := zero.congr h

lemma add (h : NullJet f x) (g' : NullJet g x) : NullJet (f + g) x :=
  fun n => (h n).add (g' n)

lemma neg (h : NullJet f x) : NullJet (-f) x := fun n => (h n).neg

lemma sub (h : NullJet f x) (g' : NullJet g x) : NullJet (f - g) x :=
  fun n => (h n).sub (g' n)

end NullJet

end

section

variable [Zoom] [Depth]

/-! ### Chamber input -/

structure Timing (l : Hy Lane) : Prop where
  final_eq : Ev (l.hi = 3 * T)
  order : Ev (l.lo < l.gate₁ ∧ l.gate₁ < l.gate₂ ∧ l.gate₂ < l.pass ∧ l.pass < l.event)
  lo : l.lo ≲[mac] 1
  gap : l.gate₂ - l.gate₁ ≐[subp] 1
  event : l.event ≲[mac] 1

structure Base (b : Hy BackgroundE) (l : Hy Lane) : Prop extends Timing l where
  point : Ev (∀ x ∈ l.tube r, b.Point x)
  compact :
    ∃ K : Hy (Set ((Param × Jet1 (Ten ℝ)) × Jet1 Energies)), Std 2 K ∧
      Ev (RayCompact K ∧ ∀ x ∈ l.tube r, b.data x ∈ K)
  u : OnTube l 1 b.u
  p : OnTube l 1 b.p
  energies : Ev (∀ x ∈ l.tube r, ContDiffAt ℝ 1 b.energies x)
  ray : Ev (∀ t ∈ l.interval, b.Ray l t)
  space {t : Hy ℝ} : Ev (t ∈ l.interval) → ‖sp (l.z t)‖ ≲[mac] 1
  freq {t : Hy ℝ} : Ev (t ∈ l.interval) → ‖l.ξ t‖ ≐[subp] 1

/-- Another local wave operator near b.L; the change (up to tiny)
starts after the pass. The leading principal perturbation r • Δ will
be felt even at order 1 in the beam. -/
structure Shift (b : Hy BackgroundE) (l : Hy Lane)
    (L : Hy (V 4 → LC SymIx ℝ)) (Δ : Hy (V 4 → Mat 4 4)) : Prop where
  close : OnTube l r (L - b.L)
  principal : OnTube l (r ^ 2) (fun x => (L x).a - b.a x - r • Δ x)
  leading : OnTube l 1 Δ
  early {x : Hy (V 4)} : Ev (x ∈ l.tube r ∧ x 0 < l.pass + r) →
    NullJet (L - b.L) x

structure Target (b : Hy BackgroundE) (l : Hy Lane) (k : Hy (Ten ℂ)) : Prop where
  lorenz : Ev (b.Lorenz l l.event k)
  size : ‖k‖ ≲[subp] 1

/-! ### Cartesian input -/

open SmoothBranching.Bichar in
/-- Geometric part of Gaussian.Input (the L and H fields are ignored here),
plus vacuum. -/
structure Physical (d : Hy BeamPath) : Prop where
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
  vacuum : Ev (Render.grav d.g = 0)

structure Chart (b : Hy BackgroundE) (l : Hy Lane) (d : Hy BeamPath) : Prop where
  metric : Ev (∀ x ∈ l.tube r, decode (b.u x) = geP d.g x)
  mapsTo : Ev (MapsTo ofF (l.tube r) (d.tube (width r)))
  center : Ev (∀ t ∈ l.interval, d.center (ofF (l.z t) 0) = ofF (l.z t))
  covector : Ev (∀ t ∈ l.interval,
    (jacmat ofF (l.z t))ᵀ *ᵥ d.covector (ofF (l.z t) 0) = l.ξ t)
  event : Ev (ofF (l.z l.event) = d.x)
  lower {x : Hy (V 4)} : Ev (x ∈ l.tube r) →
    dist x (l.z (x 0)) ≲[subp] dist (ofF x) (d.center (ofF x 0)) / rad (ofF x)

/-! ### Chamber output -/

structure Phase (b : Hy BackgroundE) (l : Hy Lane) (φ : Hy (V 4 → ℂ)) : Prop where
  slow : OnTube l 1 φ
  ray : Ev (∀ t ∈ l.interval, φ (l.z t) = 0 ∧ ∀ i, pd i φ (l.z t) = l.ξ t i)
  pos : Ev (∀ x ∈ l.tube r, 0 ≤ (φ x).im)
  lower {x : Hy (V 4)} : Ev (x ∈ l.tube r) →
    dist x (l.z (x 0)) ^ 2 ≲[subp] (φ x).im
  real : Ev (∀ v w,
    (fderiv ℝ (fderiv ℝ φ) (l.z l.event) v w).re =
      l.ξ l.event ⬝ᵥ Coord.christApply b.metric (l.z l.event) v w)

/-- Exact transport solution with exact polarization class (target k,
rotated due to Δ, modulo gauge) at the event. -/
structure Profile (b : Hy BackgroundE) (l : Hy Lane) (k : Hy (Ten ℂ)) (φ : Hy (V 4 → ℂ))
    (Δ : Hy (V 4 → Mat 4 4)) (a : Hy (ℝ → Ten ℂ)) : Prop where
  transport : Ev (∀ t ∈ Ico l.event l.hi, b.Transport l φ Δ a t)
  lorenz : Ev (∀ t ∈ Ico l.event l.hi, b.Lorenz l t (a t))
  event : Ev (∃ v, a l.event = b.rotation l Δ l.event • k +
    cx (sJ (b.u (l.z l.event)) (l.ξ l.event)) *ᵥ v)

structure Incident (b : Hy BackgroundE) (l : Hy Lane) (k : Hy (Ten ℂ)) (φ : Hy (V 4 → ℂ))
    (L : Hy (V 4 → LC SymIx ℝ)) (Δ : Hy (V 4 → Mat 4 4)) (A : Hy CField) : Prop where
  amp : Decays l A
  residual {x : Hy (V 4)} : Ev (x ∈ l.tube r ∧ l.gate₂ < x 0) →
    NullJet (conjugated r φ L A) x
  profile : ∃ a : Hy (ℝ → Ten ℂ), Profile b l k φ Δ a ∧
    ∀ ⦃t : Hy ℝ⦄, Ev (t ∈ Ico l.event l.hi) → ‖A (l.z t) - a t‖ ≲[subp] r

/-- Prescribed approximation of the source on the ray. -/
structure Source (l : Hy Lane) (F : Hy CField) (f : Hy (ℝ → Ten ℂ)) : Prop where
  cont : Ev (ContinuousOn f (Icc l.event (2 * T)))
  close {t : Hy ℝ} : Ev (t ∈ Icc l.event (2 * T)) → ‖F (l.z t) - f t‖ ≲[subp] r

structure ReturnBeam (b : Hy BackgroundE) (l : Hy Lane) (φ : Hy (V 4 → ℂ))
    (L : Hy (V 4 → LC SymIx ℝ)) (Δ : Hy (V 4 → Mat 4 4)) (F B : Hy CField) : Prop where
  amp : Decays l B
  residual {x : Hy (V 4)} : Ev (x ∈ l.tube r) →
    NullJet (r • conjugated r φ (transposed L) B - F) x
  profile {f : Hy (ℝ → Ten ℂ)} : Source l F f →
    ∃ a : Hy (ℝ → Ten ℂ),
      Ev (a (2 * T) = 0 ∧ ∀ t ∈ Icc l.event (2 * T), b.Backward l φ Δ f a t) ∧
      (‖B (l.z l.event) - a l.event‖ ≲[subp] r)

/-- Chamber beam, including response to shifts and availability
of forced adjoint beams with this phase. -/
structure Raw (b : Hy BackgroundE) (l : Hy Lane) (k : Hy (Ten ℂ)) (φ : Hy (V 4 → ℂ))
    (A : Hy CField) : Prop where
  phase : Phase b l φ
  base : Incident b l k φ b.L 0 A
  constraint {x : Hy (V 4)} : Ev (x ∈ l.tube r ∧ l.gate₂ < x 0) →
    NullJet (osc r (-φ) (b.dC (osc r φ A))) x
  shifted {L : Hy (V 4 → LC SymIx ℝ)} {Δ : Hy (V 4 → Mat 4 4)} : Shift b l L Δ →
    ∃ A' : Hy CField, Incident b l k φ L Δ A' ∧
      Ev (∀ x ∈ l.tube r, x 0 < l.pass → A' x = A x)
  backward {L : Hy (V 4 → LC SymIx ℝ)} {Δ : Hy (V 4 → Mat 4 4)} {F : Hy CField} :
    Shift b l L Δ → Decays l F →
      ∃ B : Hy CField, ReturnBeam b l φ L Δ F B

/-! ### Physical output -/

/-- The unshifted chamber beam matches a physical beam (ψ,H),
defined even on the full incoming tail. They agree before the first
gate. The decoded chamber beam keeps its physical vacuum residual
throughout. -/
structure Bridge (b : Hy BackgroundE) (l : Hy Lane) (d : Hy BeamPath)
    (φ : Hy (V 4 → ℂ)) (A : Hy CField)
    (ψ : Hy (V 4 → ℂ)) (H : Hy CField) : Prop where
  phase : PhaseSpec d ψ
  amp {y : Hy (V 4)} : Ev (y ∈ d.tube (width r)) → Grade 1 (rad y)⁻¹ H y
  vacuum {y : Hy (V 4)} : Ev (y ∈ d.tube (width r)) →
    TinyJet (osc r (-ψ) (gravC d.g (osc r ψ H))) y
  related : Ev (φ = ψ ∘ ofF)
  early : Ev (∀ x ∈ l.tube r, x 0 < l.gate₁ → b.away A (ofF x) = H (ofF x))
  away_amp {x : Hy (V 4)} : Ev (x ∈ l.tube r) →
    Grade 1 (decay (x 0)) (b.away A) (ofF x)
  away_vacuum : Ev (∀ x ∈ l.tube r,
    gravC d.g (osc r ψ (b.away A)) (ofF x) = gravC d.g (osc r ψ H) (ofF x))

end

class RawAPI : Prop where
  make [Zoom] [Depth] [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane} {d : Hy BeamPath}
      {k : Hy (Ten ℂ)} :
    Base b l → Physical d → Chart b l d → Target b l k →
    ∃ (φ : Hy (V 4 → ℂ)) (A : Hy CField) (ψ : Hy (V 4 → ℂ)) (H : Hy CField),
      Raw b l k φ A ∧ Bridge b l d φ A ψ H

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam
