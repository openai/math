module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields

/-!
# Ward and Green identities for the torus equations

See ADS qres, qecho and qscreen. For metrics with axial detuning and
phase deck, regular (through center) or screened:

* `green`: Reciprocity identity with the wall momentum as the Legendre
  coordinate. Flux at the inner boundary (if any) is included in `dWork`.
* `ward*`: pairing of the drive with derivatives of momentum by phase
  translations vanishes up to explicit bulk work (if there's no work to
  consider at the screen). There are companion identities for axial
  rotation generators and the stamped time generator, using only
  vanishing of residual at the wall. We also state the linearizations
  along a variation fixing momentum.
* `wardShell`: quadratic identity in a finite shell.

In the time identity the stamped generator is `wTime + dPhase σ.ν`.
Thus if we also have the phase identity for this direction with zero bulk
work, just the `wTime` pairing vanishes too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ext
open scoped Matrix

section
variable [Request] [Design] [Block] [Loom]

def axial (b : KV 3) (g : LabTen) : LabTen :=
  fun θ => EE.Spot.lieCov (fun x => ktx 0 (cross3 b (space x))) (g θ)

def quadS (ν : Phase) : LabTen → LabTen → LabTen :=
  stamped₂ ν (fun g l => WAction.d2S kZ (EE.Spot.vol g) g l l)

/-- A neutrality condition at the screen, if any. -/
def Neutral (R : K) (b : Phase) (g : LabTen) : Prop :=
  0 < R → ∀ θ, Set.EqOn (dPhase b g θ) 0 (shell R R)

/-- A vanishing condition on residual for torque conservation. -/
def Dry (f : LabTen) : Prop :=
  ∀ θ, Set.EqOn (f θ) 0 (shell 1 1)

def Rim (b : Phase) (s : K) (g l : LabTen) : Prop :=
  ∀ θ x, x ∈ shell s s →
    (∃ w, ∀ p ∈ kBall w (θ,x), l p.1 p.2 = 0) ∨
    (∃ w, ∀ p ∈ kBall w (θ,x),
      dPhase b g p.1 p.2 = 0 ∧ dPhase b l p.1 p.2 = 0)

/-- Through-shell regularity hypothesis for an analytic variation in a
fixed frame. We require analyticity of values only on the actual shell,
not in the extension; a common width and price suffice. -/
structure Pencil (σ : Speed) (R u : K) (g : K → LabTen) : Prop where
  collar : u ∈ Set.Ioo R 1
  fit {s} : s ∈ delta → FitG σ R (g s)
  radial {s} : s ∈ delta → Lab.radial (g s) u
  clean {s} : s ∈ delta → Clean σ.ν (g s)
  width : ∃ w, ∀ s ∈ delta, RegularZ w (Function.uncurry (g s)) (Set.univ ×ˢ shell R 1)
  price : ∃ v, ∀ s ∈ delta, ∀ θ x, x ∈ shell R 1 → Price v (g s θ x)
  arc (θ x) (hx : x ∈ shell R 1) : Arc (fun s => g s θ x)

def tangent (g : K → LabTen) : LabTen :=
  fun θ x => difZ (fun s => g s θ x) 0 1

structure PencilLaws (σ : Speed) (R u : K) (g : K → LabTen) : Prop where
  fit : FitH σ R (tangent g)
  radial : radialVar (tangent g) u
  clean : CleanVar σ.ν (g 0) (tangent g)
  drive (θ x) : HasDifZ (fun s => Lab.drive σ (g s) θ x) 0 1 (dDrive σ (tangent g) θ x)
  mom (θ x) : HasDifZ (fun s => Lab.mom σ (g s) θ x) 0 1 (dmom σ (g 0) (tangent g) θ x)
  res (θ x) (hx : x ∈ shell R 1) :
    HasDifZ (fun s => Lab.res σ.ν (g s) θ x) 0 1 (linRes σ.ν (g 0) (tangent g) θ x)
  momIn (hR : 0 < R) (θ x) (hx : x ∈ shell R R) :
    HasDifZ (fun s => Lab.momIn σ.ν (g s) θ x) 0 1 (linMomIn σ.ν (g 0) (tangent g) θ x)

/-- Field with the regularity and symmetries of a residual. -/
structure Output (R : K) (f : LabTen) : Prop extends SmoothT f (shell R 1) where
  symm (θ x) (hx : x ∈ shell R 1) : (f θ x).IsSymm
  deck : DeckT f (shell R 1)
  invt : InvtT f (shell R 1)
end

local macro "∀ˡ" ppSpace bs:bracketedBinder* ", " t:term : term =>
  `(∀ [Request] [Design] [Block] [Loom] $bs:bracketedBinder*, $t)

class DetuneTheory : Prop where

  drive_signal : ∀ˡ {σ R g}, FitG σ R g → SignalW (drive σ g)
  dDrive_signal : ∀ˡ {σ R h}, FitH σ R h → SignalW (dDrive σ h)
  mom_signal : ∀ˡ {σ R g}, FitG σ R g → SignalW (mom σ g)
  dmom_signal : ∀ˡ {σ R g h}, FitG σ R g → FitH σ R h → SignalW (dmom σ g h)

  output_res : ∀ˡ {σ R g}, FitG σ R g → Clean σ.ν g → Output R (res σ.ν g)
  output_linRes : ∀ˡ {σ R g h}, FitG σ R g → FitH σ R h →
    Clean σ.ν g → CleanVar σ.ν g h → Output R (linRes σ.ν g h)

  div_res : ∀ˡ {σ R g}, FitG σ R g → Clean σ.ν g →
    ∀ θ x, x ∈ shell R 1 → divB σ.ν g (res σ.ν g) θ x = 0
  div_linRes : ∀ˡ {σ R g h}, FitG σ R g → FitH σ R h →
    Clean σ.ν g → CleanVar σ.ν g h →
    ∀ θ x, x ∈ shell R 1 → res σ.ν g θ x = 0 → divB σ.ν g (linRes σ.ν g h) θ x = 0

  track : ∀ˡ {σ R u g}, Pencil σ R u g → PencilLaws σ R u g

  axial : ∀ˡ {σ g b}, FitG σ 0 g → Clean σ.ν g →
    (∀ θ x, x ∈ shell 0 1 → res σ.ν g θ x = 0) →
    cross3 b σ.Ω = 0 →
    FitH σ 0 (axial b g) ∧ CleanVar σ.ν g (axial b g) ∧
    (∀ θ x, x ∈ shell 0 1 → linRes σ.ν g (axial b g) θ x = 0) ∧
    dmom σ g (axial b g) = wAxle b (mom σ g) ∧
    ∀ θ t, ∀ r ∈ Set.Icc (0 : K) 1,
      (∀ x, krad x = r → FG.Radial (g θ) (ktx t x)) →
      ∀ x, krad x = r → FG.RadialVar (axial b g θ) (ktx t x)

  green : ∀ˡ {σ R g h j},
    FitG σ R g → FitH σ R h → FitH σ R j →
    Clean σ.ν g → CleanVar σ.ν g h → CleanVar σ.ν g j →
    dWork R 1 σ.ν g h j - dWork R 1 σ.ν g j h =
      3 * (1 + σ.d0) *
        (pairW (dmom σ g h) (dDrive σ j) - pairW (dmom σ g j) (dDrive σ h))

  ward : ∀ˡ {σ R g b}, FitG σ R g → Clean σ.ν g →
    Neutral R b g →
    3 * (1 + σ.d0) * pairW (dPhase b (mom σ g)) (drive σ g) =
      -phasePair R g (res σ.ν g) b

  wardAxle : ∀ˡ {σ R g c}, FitG σ R g → Clean σ.ν g →
    Dry (res σ.ν g) → cross3 c σ.Ω = 0 →
    pairW (wAxle c (mom σ g)) (drive σ g) = 0

  wardTime : ∀ˡ {σ R g}, FitG σ R g → Clean σ.ν g →
    Dry (res σ.ν g) →
    pairW (wTime (mom σ g)) (drive σ g) + pairW (dPhase σ.ν (mom σ g)) (drive σ g) = 0

  ward_var : ∀ˡ {σ R g h b}, FitG σ R g → FitH σ R h →
    Clean σ.ν g → CleanVar σ.ν g h → dmom σ g h = 0 →
    Neutral R b g → Neutral R b h →
    3 * (1 + σ.d0) * pairW (dPhase b (mom σ g)) (dDrive σ h) =
      -(phasePair R h (res σ.ν g) b + phasePair R g (linRes σ.ν g h) b)

  wardAxle_var : ∀ˡ {σ R g h c}, FitG σ R g → FitH σ R h →
    Clean σ.ν g → CleanVar σ.ν g h → dmom σ g h = 0 →
    Dry (res σ.ν g) → Dry (linRes σ.ν g h) → cross3 c σ.Ω = 0 →
    pairW (wAxle c (mom σ g)) (dDrive σ h) = 0

  wardTime_var : ∀ˡ {σ R g h}, FitG σ R g → FitH σ R h →
    Clean σ.ν g → CleanVar σ.ν g h → dmom σ g h = 0 →
    Dry (res σ.ν g) → Dry (linRes σ.ν g h) →
    pairW (wTime (mom σ g)) (dDrive σ h) + pairW (dPhase σ.ν (mom σ g)) (dDrive σ h) = 0

  wardShell : ∀ˡ {R r : K} {ν b : Phase} {g l : LabTen},
    0 ≤ R → R ≤ r → r < 1 →
    SmoothT g (shell R r) → SmoothT l (shell R r) →
    (∀ θ x, x ∈ shell R r → (g θ x).IsSymm) →
    (∀ θ x, x ∈ shell R r → (l θ x).IsSymm) →
    (∀ θ x, x ∈ shell R r → (g θ x).det ≠ 0) →
    (∀ θ x, x ∈ shell R r → B ν g θ x = 0) →
    (∀ θ x, x ∈ shell R r → dB ν g l θ x = 0) →
    (0 < R → Rim b R g l) → Rim b r g l →
    bulk R r (fun θ x => EE.pair ((kZ x ^ 4)⁻¹ • quadS ν g l θ x)
      (dPhase b g θ x)) = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
