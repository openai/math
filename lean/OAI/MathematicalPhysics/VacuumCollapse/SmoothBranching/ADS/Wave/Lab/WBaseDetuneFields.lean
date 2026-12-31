module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin.WaveWBaseActionSkin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTTATF

/-!
# Torus equations: bulk, wall and work

ADS qecho (Legendre coordinate), qres (detuning and variational identities),
qscreen (inner boundary work). These are the common operators for calculations
on regular or screened fields. See also `Speed`, `Detune.Basic`, `Action.Core`,
`Action.FG`, `Action.Skin`.

Use lab components of the **compact** tensor. The metric is compactified
by `kZ`; background curvature is −1. The bulk operators use sampling via
`stamp` with the **actual** speed; in particular their only direct detuning
parameter is `ν`. (Wall frame conventions also bring in the tilt parameters.)

* `N B S`: compact Ricci defect, compact Einstein with cosmological term,
  density (including factor 2).
* `res`: contravariant residual, `z⁻⁴ S`. Thus it tests against variation
  of the compact lab tensor, integrating in coordinate volume.
* `drive`: variation at infinity from the fixed empty cylinder, in
  instantaneous inertial coframe, FG compactification.
* `mom`: Legendre momentum. Projection of
  `√|det γ| raise_γ(B − (tr_γ B)γ)`
  where `γ` is the wall metric and `B` the cubic coefficient *in the
  same coframe as for the drive*. Project onto the ATF plane, then onto
  time-odd (half-period) part. When FG constraints hold, the trace
  subtraction does nothing.
* `momIn`: physical momentum (with factor 2) at the screen.
* `dWork`: variation of the pairing of residual and inner momentum
  with a test field; integrated to a radial cutoff.

We include versions linearized in the metric; in all of these the speed
is held fixed.

`FitG`, `FitH`: regularity, symmetries and wall drive constraints on
metrics and variations. These include a collar with exact radial
gauge. We keep the higher FG conditions (`Clean`, `CleanVar`) separate;
work and momentum need only the weaker conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ext
open scoped Matrix

section
variable [Zoom]

/-- Conormal at an inner screen, pointing out of the shell.
Use also nearby as a closed conormal field. -/
def conormal (x : KV 4) : KV 4 :=
  ktx 0 (-(krad (space x))⁻¹ • space x)

/-! ## Wall momentum algebra -/

/-- Contravariant wall momentum density, without normalization or projection. -/
def wallDensity (γ B : KMat 3 3) : KMat 3 3 :=
  let u := γ⁻¹
  Cal.rt γ.det • (EE.raise u B - EE.pair u B • u)

def dWallDensity (γ B h b : KMat 3 3) : KMat 3 3 :=
  let u := γ⁻¹
  let v := EE.linInv u h
  let a := Cal.rt γ.det
  wallDensity γ b +
    EE.linVol a u h • (EE.raise u B - EE.pair u B • u) +
    a • (v * B * u + u * B * v - EE.pair v B • u - EE.pair u B • v)

end

variable [Request] [Design] [Block] [Loom]

/-! ## Tilt and wall fields -/

def co (σ : Speed) (x : KV 4) : KMat 4 4 :=
  Collar.tilt σ.d0 σ.Ω (space x)

def wCo (σ : Speed) (v : KS2) : KMat 3 3 :=
  Collar.wtilt σ.d0 σ.Ω v.1

/-- Inertial coframe components to lab components. -/
def pullT (σ : Speed) (g : LabTen) : LabTen :=
  fun θ x => (co σ x)ᵀ * g θ x * co σ x

def bgT (σ : Speed) : LabTen :=
  fun _ => Collar.shift σ.d0 σ.Ω

/-- FG coefficient, lab components. -/
def coef (n : ℕ) (g : LabTen) : WallTen :=
  fun θ x => FG.coef n (g θ) x.1 x.2.1

def inert (σ : Speed) (Λ : WallTen) : WallTen := fun θ x =>
  let A := (wCo σ x.2)⁻¹
  Aᵀ * Λ θ x * A

/-- Wall metric (or variation). -/
def dDrive (σ : Speed) (g : LabTen) : WallTen :=
  inert σ (coef 0 g)

def drive (σ : Speed) (g : LabTen) : WallTen :=
  fun θ x => dDrive σ g θ x - Collar.tang 0 x.2.1

def mom (σ : Speed) (g : LabTen) : WallTen :=
  oddW fun θ x =>
    atf x.2.1 (wallDensity (dDrive σ g θ x) (inert σ (coef 3 g) θ x))

def dmom (σ : Speed) (g h : LabTen) : WallTen :=
  oddW fun θ x =>
    atf x.2.1 (dWallDensity (dDrive σ g θ x) (inert σ (coef 3 g) θ x)
      (dDrive σ h θ x) (inert σ (coef 3 h) θ x))

/-! ## Fields on shells -/

def timelike (R : K) (g : LabTen) : Prop :=
  0 < R → ∀ θ x, x ∈ shell R R → 0 < conormal x ⬝ᵥ ((g θ x)⁻¹ *ᵥ conormal x)

def radial (g : LabTen) (u : K) : Prop :=
  ∀ θ x, x ∈ shell u 1 → FG.Radial (g θ) x

def radialVar (h : LabTen) (u : K) : Prop :=
  ∀ θ x, x ∈ shell u 1 → FG.RadialVar (h θ) x

structure FitG (σ : Speed) (R : K) (g : LabTen) : Prop extends SmoothT g (shell R 1) where
  radii : 0 ≤ R ∧ R < 1
  pos : 0 < 1 + σ.d0
  symm (θ x) (hx : x ∈ shell R 1) : (g θ x).IsSymm
  det (θ x) (hx : x ∈ shell R 1) : (g θ x).det ≠ 0
  timelike : Lab.timelike R g
  deck : DeckT g (shell R 1)
  invt : InvtT g (shell R 1)
  radial : ∃ u ∈ Set.Ioo R 1, Lab.radial g u
  coef1 : coef 1 g = 0
  atf : ATFW (drive σ g)
  odd : OddW (drive σ g)

structure FitH (σ : Speed) (R : K) (h : LabTen) : Prop extends SmoothT h (shell R 1) where
  radii : 0 ≤ R ∧ R < 1
  pos : 0 < 1 + σ.d0
  symm (θ x) (hx : x ∈ shell R 1) : (h θ x).IsSymm
  deck : DeckT h (shell R 1)
  invt : InvtT h (shell R 1)
  radial : ∃ u ∈ Set.Ioo R 1, radialVar h u
  coef1 : coef 1 h = 0
  atf : ATFW (dDrive σ h)
  odd : OddW (dDrive σ h)

def Clean (ν : Phase) (g : LabTen) : Prop :=
  ∀ θ t (v : KS2), FG.Clean (stamp ν g θ) t v.1

def CleanVar (ν : Phase) (g h : LabTen) : Prop :=
  ∀ θ t (v : KS2), FG.CleanVar (stamp ν g θ) (stamp ν h θ) t v.1

/-! ## Stamped operators -/

/-- Two-input counterpart of `stamped`. -/
def stamped₂ {A B C : Type} (ν : Phase)
    (T : (KV 4 → A) → (KV 4 → B) → KV 4 → C)
    (f : TField A) (g : TField B) : TField C :=
  unstamp ν (fun θ => T (stamp ν f θ) (stamp ν g θ))

/-- Stamped partial derivative. -/
def D {A : Type} [Sub A] [SMul K A] [Prices A]
    (ν : Phase) (i : Fin 4) (f : TField A) : TField A :=
  stamped ν (kDderiv i) f

def phys (g : LabTen) : LabTen :=
  fun θ => WAction.phys kZ (g θ)

def N (ν : Phase) : LabTen → LabTen :=
  stamped ν (WAction.N kZ)

def dN (ν : Phase) : LabTen → LabTen → LabTen :=
  stamped₂ ν (WAction.dN kZ)

def B (ν : Phase) : LabTen → LabTen :=
  stamped ν (WAction.B kZ)

def dB (ν : Phase) : LabTen → LabTen → LabTen :=
  stamped₂ ν (WAction.dB kZ)

def S (ν : Phase) : LabTen → LabTen :=
  stamped ν (fun g => WAction.S kZ (EE.Spot.vol g) g)

def dS (ν : Phase) : LabTen → LabTen → LabTen :=
  stamped₂ ν (fun g => WAction.dS kZ (EE.Spot.vol g) g)

def res (ν : Phase) : LabTen → LabTen :=
  stamped ν (fun g => FG.res (EE.Spot.vol g) g)

def linRes (ν : Phase) : LabTen → LabTen → LabTen :=
  stamped₂ ν (fun g => FG.dres (EE.Spot.vol g) g)

def divC (ν : Phase) : LabTen → LabTen → TField (KV 4) :=
  stamped₂ ν (WAction.divC kZ)

def divB (ν : Phase) : LabTen → LabTen → TField (KV 4) :=
  stamped₂ ν (WAction.divB kZ)

/-- Infinitesimal gauge change, for vector fields away from infinity. -/
def shift (ν : Phase) (g : LabTen) (Y : TField (KV 4)) : LabTen :=
  fun θ x => kZ x ^ 2 • stamped₂ ν EE.Spot.lieCov Y (phys g) θ x

def momIn (ν : Phase) (g : LabTen) : LabTen :=
  stamped ν (fun G => WAction.Skin.mom (EE.Spot.vol G) G conormal) (phys g)

def linMomIn (ν : Phase) (g h : LabTen) : LabTen :=
  stamped₂ ν (fun G => WAction.Skin.dMom (EE.Spot.vol G) G conormal) (phys g) (phys h)

/-! ## Work -/

/-- Work variation along `h`, pairing with `j`. -/
def dWork (R r : K) (ν : Phase) (g h j : LabTen) : K :=
  bulk R r (fun θ x => EE.pair (linRes ν g h θ x) (j θ x)) +
    skin R (fun θ x => EE.pair (linMomIn ν g h θ x) (phys j θ x))

def phasePair (R : K) (g f : LabTen) (b : Phase) : K :=
  bulk R 1 (fun θ x => EE.pair (f θ x) (dPhase b g θ x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
