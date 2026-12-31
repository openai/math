module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# Geometric inputs for aiming the optical quadratic response

In the compact exterior construction we use tones to aim the **effective
Hamiltonian** at a desired function on the nominal cone: see ADS breact,
especially the angular kernel construction near a covector on the cone.
The quadratic response to an oscillating waveform should recover the
desired discrepancy, modulo **quadratic polynomials** in the momentum and
small errors. It's important that the angular regularity works with very
sharp widths, not inflating the angular frequency by a large factor.

Here we specify the geometric input, including exponents and prices. No
equations yet. We work in the zoom field, one request (e.g., one wing
and a designated stamp) at a time.

* `Backdrop`: nominal Lorentzian metric and carrier-phase coordinates,
  shared across many requests.
* `Demand`: one goal on top of the backdrop. The goal is specified on
  the sphere in **Euclidean spatial momentum**; it can have sharp angular
  variation. There can be passive variables besides spacetime.
* `InBounds`, `Eligible`: legality of the data.

The speed vector used here is actually a covector: in the tiled case
the *normalized* tile-phase gradient at relevant points, paired with the
momentum via the inverse metric. It should not be confused with the
phase gradients derived from the backdrop: the tile is the faster clock.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom] {ρ : Type}

/-- Spectator variables followed by spacetime. -/
abbrev Base (ρ : Type) := (ρ → K) × K4

/-- Unit Euclidean spatial momenta. -/
def sphere : Set (KV 3) := {P | P ⬝ᵥ P = 1}

/-- Common data. -/
structure Backdrop (ρ : Type) where
  /-- Nominal covariant metric -/
  g : Base ρ → KMat 4 4
  /-- Phase coordinates for the tone carriers -/
  map : Base ρ → K4

/-- Spacetime Jacobian. -/
def Backdrop.jac (B : Backdrop ρ) (s : Base ρ) : KMat 4 4 :=
  Matrix.of fun i j => difZ (fun x => B.map (s.1, x)) s.2 (Pi.single j 1) i

/-- Future null covector. -/
def Backdrop.ray (B : Backdrop ρ) (s : Base ρ) (P : KV 3) : K4 :=
  ktx (-OpticK.root (B.g s) P) P

/-- The whole request. -/
structure Demand (ρ : Type) extends Backdrop ρ where
  /-- Price of the desired effective correction. -/
  d : ℝ
  /-- Spatial regularity width (also for spectator variables). -/
  w : ℝ
  /-- Angular regularity width. -/
  a : ℝ
  /-- Launch. One where needed; zero prevents emitting a waveform. -/
  η : Base ρ → K
  /-- Tile speed covector. Without a tile one can choose a
  temporal covector. -/
  u : Base ρ → K4
  /-- Tile-window variance (zero in the untiled case). -/
  noise : Base ρ → K
  /-- Desired correction, queried on the sphere. -/
  goal : Base ρ × KV 3 → K

namespace Demand

/-- Normalized tile speed against a momentum. -/
def speed (D : Demand ρ) (s : Base ρ) (p : K4) : K :=
  p ⬝ᵥ ((D.g s)⁻¹ *ᵥ D.u s)

/-- Collar for geometric data. -/
def halo (D : Demand ρ) : Set (Base ρ) :=
  {s | ∃ s' ∈ disc D.w s, D.η s' ≠ 0}

/-- Deck test: compare two points' data by an orthogonal map of
spatial coordinates. Does not compare the actual tone clock shifts:
`map` enters only via its differential. -/
structure Rotated (D : Demand ρ) (s t : Base ρ) (m : KMat 4 4) (r : KMat 3 3) : Prop where
  ortho : mᵀ * m = 1
  ortho_sp : rᵀ * r = 1
  block (z : K) (P : KV 3) : m *ᵥ ktx z P = ktx z (r *ᵥ P)
  g : D.g t = m * D.g s * mᵀ
  jac : D.jac t = D.jac s * mᵀ
  launch : D.η t = D.η s
  u : D.u t = m *ᵥ D.u s
  noise : D.noise t = D.noise s
  goal (P : KV 3) : P ∈ sphere → D.goal (t, r *ᵥ P) = D.goal (s, P)

end Demand

/-! ## Exponent ranges -/

variable [Request] [Design] [Forecast]

/--
The aperture exponent lies on this angular shelf. Crucially it is
slightly larger than the angular width being serviced.
-/
def shelf (y : Year) (j : Year.Rank) : Set ℝ :=
  Set.Icc (y.aim j 10000) (2 * y.aim j 10000)

/-- Fee available for coarse data. -/
abbrev fee (y : Year) (j : Year.Rank) : ℝ := y.aim j 20

/-- Backdrop assumptions. -/
structure InBounds (y : Year) (j : Year.Rank) (B : Backdrop ρ) : Prop where
  healthy (s) : Healthy (B.g s)
  g : UniformZ (fee y j) B.g
  map : UniformZ (fee y j) B.map
  jac (s) : Price (-fee y j) (B.jac s)

/-- Eligibility with aperture exponent `ℓ`. -/
structure Eligible (y : Year) (j : Year.Rank) (ℓ : ℝ) (D : Demand ρ) : Prop where
  backdrop : InBounds y j D.toBackdrop
  angle : D.a ∈ shelf y j
  aperture : ℓ ∈ shelf y j
  gap : ℓ ∈ Set.Icc (D.a + y.step / 8) (D.a + y.step / 4)
  width : D.w ∈ Set.Icc (y.aim j 150000) (2 * y.aim j 150000)
  launch : UniformZ D.w D.η
  launch_price (s) : Price (-fee y j) (D.η s)
  jac_reg (s) : s ∈ D.halo → (D.jac s).det ≠ 0
  jac_inv (s) : s ∈ D.halo → Price (-fee y j) ((D.jac s)⁻¹)
  u_lifts : LiftsOn D.u D.halo
  u_hol (s) : s ∈ D.halo → Hol D.u (disc D.w s)
  u_price (s) : s ∈ D.halo → Price (-fee y j) (D.u s)
  u_drift (s) : s ∈ D.halo → ∀ t ∈ disc D.w s, High (y.aim j 200) (D.u t - D.u s)
  noise_lifts : LiftsOn D.noise D.halo
  noise_hol (s) : s ∈ D.halo → Hol D.noise (disc D.w s)
  noise_price (s) : s ∈ D.halo → Price (-fee y j) (D.noise s)
  goal_lifts : LiftsOn D.goal (Set.univ ×ˢ sphere)
  goal_hol (s P) : P ∈ sphere →
    Hol D.goal (disc D.w s ×ˢ (disc D.a P ∩ sphere))
  goal_price (s P) : P ∈ sphere → Price D.d (D.goal (s, P))
  needs (s P) : P ∈ sphere → D.goal (s, P) ≠ 0 → D.η s = 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
