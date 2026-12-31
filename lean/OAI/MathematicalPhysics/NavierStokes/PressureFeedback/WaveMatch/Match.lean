module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid
public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.Flow.Definition


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WaveMatch

open Analysis.AsymptoticField Asymptotic.Wind LaunchDepth Set
open scoped FastCol Matrix

variable [Scale]

/-!
## Pitch test at a gate

Input side for matching two Euler solutions on adjacent winding passes
with the same launch signal. Two test ingredients independent of evolution:

1. Descent geometry (`Address`): active material labels are assigned to
   one of two rooms, with address in that room's spool coordinates.
   Tested at **one** depth for the comparison.
2. The launch signal `P`, with a local phase description (`Pitched`).
   A planar copotential — one uses the curl of `P dz` at launch.

`d` is depth (square root of gearing) and `H` is horizontal rate for
the amplitudes (also for slow signals). Costs in valuation. For oscillatory components `F` is
horizontal label frequency **before** winding.
-/

/-- Amplitude widths. -/
def widths (d H : ℝ) : Set AsymptoticVector3 :=
  {v | ‖hor v‖ ≤ H⁻¹ ∧ ‖v 2‖ ≤ (d ^ 2)⁻¹}

def box (d H : ℝ) (p : AsymptoticVector3) : Set AsymptoticVector3 :=
  {x | x - p ∈ widths d H}

/-! ### Geometry -/

/-- An address map (material labels to spool labels). -/
structure Address where
  zone : Bool → Set AsymptoticVector3
  q : Bool → AsymptoticVector3 → AsymptoticVector3
  k : 𝓡

namespace Address

variable (a : Address)

/-- The map works at the indicated rates (for use with positive `G`).

* Geometry rates `H` (can be increased): boxes, jets.
  Foliation alignment at rate `G`. For matching take the signal
  rate between the two.
* `K`: allowed signal support. Covered by the two zones.
-/
structure Works (K : Set AsymptoticVector3) (d H G : ℝ) : Prop where
  hd : 1 ≤ d
  hh : 1 ≤ H
  openRep (b) : OpenRep (a.zone b)
  cover : MovingDomain.Inset (a.zone false ∪ a.zone true) K
  disjoint : Disjoint (a.zone false) (a.zone true)
  boxes (b) {p} : p ∈ a.zone b → box d H p ⊆ a.zone b
  inner (b) : MapsTo (a.q b) (a.zone b) (strip (1 / 2))
  reg (b) : RegularOn (a.q b) (a.zone b)
  inj (b) {p r} : p ∈ a.zone b → r ∈ a.zone b → Same (a.q b p) (a.q b r) → p = r
  jet (b) {p} : p ∈ a.zone b → JetBound (widths d H) (hor ∘ a.q b) p 1

  gearing : ‖a.k‖ = d ^ 2
  axial (b) {p r} : p ∈ a.zone b → r ∈ a.zone b →
    a.q b p 2 - a.q b r 2 = a.k * (p 2 - r 2)
  flat (b) {p r} : p ∈ a.zone b → r ∈ a.zone b → p 2 = r 2 →
    a.q b r - a.q b p = dirDerivWithin univ (r - p) (a.q b) p
  scale (b) {p} : p ∈ a.zone b → ∀ v : AsymptoticVector3, v 2 = 0 →
    ‖dirDerivWithin univ v (a.q b) p‖ = d⁻¹ * ‖v‖

  /-- Fly with a high accuracy in horizontal positions. Compared with
  shifting longitude alone. Needn't be exact through an earlier chart. -/
  leaf (b) : ∃ T : Leaf, T.Periodic ∧
    ∀ p ∈ a.zone b, ∀ t : 𝓡, ‖t‖ < 1 → shift (t / a.k) p ∈ a.zone b →
      ‖T.fly t (a.q b p) - a.q b (shift (t / a.k) p)‖ ≤ ‖t‖ / (d * G)

end Address

/-! ### Signal test -/

/-- Gradient test in one box.

Slow, or: horizontal frequency larger than amplitude rates, and after
folding, longitudinal frequency no higher than horizontal. `M` can
be arbitrarily large but is uniform. -/
def OkSlope (d H M : ℝ) (S : Set AsymptoticVector3)
    (g : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  let control := fun h z => ∀ p ∈ S,
    JetBound (widths d H) (hor ∘ g) p h ∧ JetBound (widths d H) (fun x => g x 2) p z
  control H (d ^ 2) ∨
    ∃ F ∈ Ioc H M, control F (F * d ^ 3) ∧ ∀ p ∈ S, ‖hor (g p)‖ = F

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Phase map and frequency budgets certified on the label patch. -/
structure Pitch (d H M : ℝ) (S : Set AsymptoticVector3) (φ : AsymptoticVector3 → ι → 𝓡)
    (Z : ι → AddSubgroup 𝓡) : Prop where
  reg : RegularOn φ S
  bounded (i) : ∃ A, ∀ x ∈ Z i, ‖x‖ ≤ A
  slope (k : ι → 𝓡) (hk : ∀ i, k i ∈ cInt) (hz : ∀ i, k i ∈ Z i) :
    OkSlope d H M S (cgrad univ fun p => k ⬝ᵥ φ p)

/-- Angular amplitude conditions. -/
structure InTune (d H : ℝ) (S : Set AsymptoticVector3)
    (Z : ι → AddSubgroup 𝓡) (f : AsymptoticVector3 × (ι → 𝓡) → 𝓡) : Prop where
  reg : RegularOn f (S ×ˢ univ)
  amp : ∃ A, ∀ p ∈ S, ∀ θ, JetBound (widths d H) (fun x => f (x, θ)) p A
  periodic : ∀ p ∈ S, ∀ (θ : ι → 𝓡) (i : ι), f (p, θ + Pi.single i 1) = f (p, θ)
  spectrum : ∀ p ∈ S, ∀ (θ : ι → 𝓡) (i : ι), ∀ k ∈ cInt, k ∉ Z i →
    pcf 1 (fun t => f (p, θ + (Pi.single i t : ι → 𝓡))) k = 0

end

/-- A phase description on one patch, with the purely slow special case. -/
inductive Tuned (d H M : ℝ) (S : Set AsymptoticVector3) (P : AsymptoticVector3 → 𝓡) : Prop where
  | slow (h : ∃ A, ∀ p ∈ S, JetBound (widths d H) P p A)
  | phase {ι : Type} [Fintype ι] [DecidableEq ι] {φ : AsymptoticVector3 → ι → 𝓡} {Z f}
      (pitch : Pitch d H M S φ Z)
      (tune : InTune d H S Z f)
      (read : ∀ p ∈ S, P p = f (p, φ p))

/-- Phase description on the whole box around each point with `P p ≠ 0`. -/
structure Pitched (K : Set AsymptoticVector3) (d H : ℝ) (P : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular P
  supp : Function.support P ⊆ K
  tuned : ∃ M, ∀ p, P p ≠ 0 → Tuned d H M (box d H p) P

/-! ## Matching guarantee -/

section

/-- Curl of the planar launch copotential, in material labels. -/
def spin (P : AsymptoticVector3 → 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  ccurl univ (fun p => P p • asymptoticUnitVec 2)

/-- Launch condition on physical vorticity at one time. Here `post`
positions **spool** labels at launch. The active material labels route
by address and post. -/
structure Sent (a : Address) (post : Bool → AsymptoticVector3 → AsymptoticVector3)
    (P : AsymptoticVector3 → 𝓡) (ω : AsymptoticVector3 → AsymptoticVector3) : Prop where
  value (b) {p} : p ∈ a.zone b → spin P p ≠ 0 →
    let J := jacobianWithin univ (post b ∘ a.q b) p
    ω (post b (a.q b p)) = J.det⁻¹ • (J *ᵥ spin P p)
  support {x} : ω x ≠ 0 → ∃ b, ∃ p ∈ a.zone b, spin P p ≠ 0 ∧ post b (a.q b p) = x

variable (c : LaunchDepth.Track)

/-- Position from spool at launch of short band. -/
def post (i : ℕ) (b : Bool) (x : AsymptoticVector3) : AsymptoticVector3 := c.base i • room b x

/-- Position from spool at launch of pair band. -/
def via (i : ℕ) (b : Bool) (x : AsymptoticVector3) : AsymptoticVector3 :=
  c.step i (post c (i + 1) b x)

/-- A cost bounding local geometry. -/
def cost := max (c.L.turns ^ 3) c.width⁻¹

variable [Params]

/-- Incident polynomial on path `i`. -/
def ambient (i : ℕ) (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  VJet.ceval ((Track.play c i).cmd t)

/-- Solution's velocity. -/
def wind (i : ℕ) : (𝓡 → AsymptoticVector3 → AsymptoticVector3) →
    𝓡 → AsymptoticVector3 → AsymptoticVector3 :=
  Raw.field (ambient c i) (fun _ => 1)

/-- Local solution, through a band `I`. -/
def Air (i : ℕ) (I : Set 𝓡) : (𝓡 → AsymptoticVector3 → AsymptoticVector3) → Prop :=
  Raw.Vort I (ambient c i) (fun _ => 1)

def Local (i : ℕ) (I : Set 𝓡) : Prop :=
  (i ≤ c.m ∧ I ⊆ (Track.shortBand c) i) ∨ (i < c.m ∧ I ⊆ (Track.pairBand c) i)

/-- Through pair band `i` and short band `i+1`, the solutions match
at a time. -/
structure Meet (i : ℕ) (ω η : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) : Prop where
  vort : ω t = η t
  velocity : wind c i ω t = wind c (i + 1) η t
  /-- Transport the coincidence of parcels from the gate. -/
  drift {y z} :
    CTraj (wind c i ω) y (Track.pairBand c i) →
    CTraj (wind c (i + 1) η) z (Track.shortBand c (i + 1)) →
    y (c.gate (i + 1)) = z (c.gate (i + 1)) →
    ‖y (c.gate (i + 1))‖ ≤ 1 → y t = z t
  /-- Corresponding parcels at launch coincide now. -/
  trajectory (b) {x y z} : x ∈ strip (5 / 8) →
    CTraj (wind c i ω) y (Track.pairBand c i) →
    CTraj (wind c (i + 1) η) z (Track.shortBand c (i + 1)) →
    y (c.start i) = via c i b x → z (c.start (i + 1)) = post c (i + 1) b x →
    y t = z t

/-- Matching and uniqueness guarantees on a track. -/
structure Concord : Prop where
  cost_gt : 1 < cost c

  /-- Local uniqueness only needs vorticity small at the comparison time.
  The stability propagation pays for cheap distortion through the entire
  local piece. -/
  same {i I ω η s} : IsOpen I → I.OrdConnected → Local c i I →
    Air c i I ω → Air c i I η → s ∈ I →
    ω s = η s → (∀ x, ‖ω s x‖ ≤ (cost c)⁻¹ ^ 8) →
    EqOn ω η I ∧ ∀ y z,
      CTraj (wind c i ω) y I → CTraj (wind c i η) z I →
      y s = z s → ‖y s‖ ≤ 1 → EqOn y z I

  /-- Different paths. The launch curl test is directly on material
  labels; smallness in physical space will follow. -/
  adjacent {i ω η} : i < c.m →
    Air c i (Track.pairBand c i) ω → Air c (i + 1) (Track.shortBand c (i + 1)) η →
    ∀ {a : Address} {K d h G H P},
    a.Works K d h G → h ≤ H → H ≤ G → Pitched K d H P →
    (∀ p, ‖spin P p‖ ≤ d / cost c ^ 32) →
    Sent a (via c i) P (ω (c.start i)) →
    Sent a (post c (i + 1)) P (η (c.start (i + 1))) →
    ∀ t, ‖t - c.gate (i + 1)‖ < Cadence.collar → Meet c i ω η t

/-- Guarantees for each of the two winding tracks. -/
class Both [HarmonicTransfer.BufferedCylinder.Day]
    [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act] : Prop where
  one : Concord Cadence.t1
  two : Concord Cadence.t2

end


open MovingDomain

local notation "ST" => 𝓡 × AsymptoticVector3

variable (S : Set ST) (Y : ST → AsymptoticVector3)

/-- Physical vorticity from a motion. -/
def vort (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  freeze (put2 S Y (curlY Y (MovingDomain.dot Y))) t

/-- Positioned on every label with nonzero launch curl. -/
structure Launches (t : 𝓡) (P : AsymptoticVector3 → 𝓡) : Prop where
  starts : Starts S Y (MovingDomain.dot Y) t (fun p => P p • asymptoticUnitVec 2)
  present : Function.support (spin P) ⊆ fibre S t

/-- A current in flight through a band, with actual programmed
incidence on this path there. -/
def Flight [Params] (c : LaunchDepth.Track) (i : ℕ) (I : Set 𝓡)
    (S : Set ST) (Y : ST → AsymptoticVector3) : Prop :=
  ∃ U K h f,
    Inlage U S K ∧ Euler S K Y h f ∧ I ⊆ U ∧
    ∀ p ∈ S, p.1 ∈ I →
      h p = ambient c i p.1 (Y p) ∧ f p = 0 ∧ ‖Y p‖ ≤ 1

end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
