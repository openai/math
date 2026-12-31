module

public import OAI.Analysis.AsymptoticField.CauchyInvariants
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Post


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

namespace ProbeBudget

variable (d : ProbeBudget)

/-! ## Driving -/

/-- Projection by putting a compact vector field into physical space. -/
abbrev light (m : Vec) (p : ST) :=
  NearlyInternal.cLeray (MovingDomain.freeze (MovingDomain.put2 d.D d.Y m) p.1) (d.Y p)

/-- Taper for velocity feedback. -/
structure Tone (χ : 𝓡 → 𝓡) : Prop where
  loan : MovingDomain.LineExtensionBound d.clock χ 1
  deriv : MovingDomain.LineExtensionBound d.clock (deriv χ) d.tier.G
  one : ∀ t ∈ d.U, t ≤ d.taperStart → χ t = 1
  zero : ∀ t ∈ d.U, d.done ≤ t → χ t = 0

/-- Momentum riding the drive with input `a`. -/
structure Rider (χ : 𝓡 → 𝓡) (m a : Vec) : Prop extends Ship d m where
  eqn : ∀ p ∈ d.D,
    MovingDomain.haul d.Y m p = a p + χ p.1 • (d.B p *ᵥ d.light m p)

/-- Full zero-start condition. -/
abbrev Unloaded (m : Vec) := EqOn (MovingDomain.freeze m d.launch) 0 d.era

/-- The default boundary conditions. These are mixed in the E tier. -/
structure Fastened (m : Vec) : Prop where
  zero : d.tier ≠ .E → d.Unloaded m
  launch : d.tier = .E → ∀ x ∈ d.era, ∀ i : Horiz, MovingDomain.oneForm d.Y m (d.launch, x) i = 0
  done : d.tier = .E → ∀ x ∈ d.era, MovingDomain.oneForm d.Y m (d.done, x) 2 = 0

/-- A posteriori test of an impulse on the desk workspace. -/
structure Check (χ : 𝓡 → 𝓡) (m a : Vec) (C : ℝ) : Prop where
  rider : d.Rider χ m a
  loan : MovingDomain.LineExtensionBound d.L a C
  /-- Early: source tiny modulo a feedback term (which transports
  affordably even if not itself tiny). -/
  early : d.tier ≠ .E → ∀ p ∈ d.D, p.1 ∉ d.late →
    ∃ v : AsymptoticVector3, ‖v‖ ≤ C ∧ (p.1 ≤ d.pier → v = 0) ∧
      ‖a p - χ p.1 • (d.B p *ᵥ v)‖ ≤ d.tier.tiny * C
  zero : d.tier ≠ .E → d.Unloaded m
  launch : d.tier = .E → ∀ x ∈ d.era, ∀ i : Horiz,
    ‖MovingDomain.oneForm d.Y m (d.launch, x) i‖ ≤ C / d.depth d.launch
  done : d.tier = .E → ∀ x ∈ d.era, ‖MovingDomain.oneForm d.Y m (d.done, x) 2‖ ≤ C

/-- Test for another workspace (through-depth, through
the pier only; for the E-tier circle credit). -/
structure Tour (I : Set 𝓡) (Δ D : Set AsymptoticVector3) (m : Vec) (C : ℝ) : Prop where
  times : Icc d.launch d.pier ⊆ I
  move : MovingDomain.Move (I ×ˢ Δ) d.Y
  cheap : ∀ t ∈ Icc d.launch d.pier, ∀ x ∈ Δ, d.Fine t x
  reg : RegularOn m (I ×ˢ Δ)
  inset : MovingDomain.Inset Δ D
  inside : ∀ t ∈ Icc d.launch d.pier, MovingDomain.Inside Δ D (MovingDomain.freeze m t)
  launch : ∀ x ∈ Δ, ∀ i : Horiz, MovingDomain.oneForm d.Y m (d.launch, x) i = 0
  price : 0 ≤ C
  end_bound : ∀ x ∈ Δ, ‖MovingDomain.oneForm d.Y m (d.pier, x) 2‖ ≤ C
  force : ∀ t ∈ Icc d.launch d.pier, ∀ x ∈ Δ,
    ‖MovingDomain.haul d.Y m (t, x) - d.B (t, x) *ᵥ
      NearlyInternal.cLeray (MovingDomain.put Δ (MovingDomain.freeze d.Y t)
        (MovingDomain.freeze m t)) (d.Y (t, x))‖ ≤ C / (d.depth t) ^ 2

/-- Driver abilities. -/
structure Driving (χ : 𝓡 → 𝓡) : Prop where
  /-- Existence, no prices. -/
  run {a} (ha : d.Ship a) :
    ∃ m, d.Rider χ m a ∧ d.Fastened m

  /-- Real estimates and upgrade on days imply ledger prices. -/
  check {m a C} (h : d.Check χ m a C) :
    Post d.L (1, 0) 1 m (d.tier.rate 1 * C)

  /-- Day prices now include the stretch (depth in tier E). -/
  aux {a C} (ha : d.Well a C) :
    ∃ m, d.Well m (d.tier.rate 1 * C) ∧ d.Rider χ m a ∧ d.Fastened m ∧
      ∀ t ∈ d.U, MovingDomain.LineExtensionBound (d.L.day t)
        (MovingDomain.dot m) (d.stretch t * (d.tier.rate 1 * C))

  /-- In tier E, vertical anchor moved from end of taper to launch.
  Pay by strengthening the real bound on the source. -/
  straight (hE : d.tier = .E) {a C} (ha : d.Ship a)
      (hl : MovingDomain.LineExtensionBound d.L a C) (hs : ∀ p ∈ d.D, ‖a p‖ ≤ C / (d.depth p.1) ^ 2) :
    ∃ m, d.Rider χ m a ∧ d.Unloaded m ∧
      Post d.L (1, 0) 1 m (d.tier.rate 1 * C)

  /-- Test the launch vertical against data through pier. -/
  tour (hE : d.tier = .E) {I Δ D m C} (h : d.Tour I Δ D m C) :
    ∀ x ∈ Δ, ‖MovingDomain.oneForm d.Y m (d.launch, x) 2‖ ≤ d.tier.rate 1 * C

/-!
## Renewal in K tier

The prefix itself needn't cross gates. With launch data in label
covector components and compact forcing on the whole clock, we
renew (`m` and thus `light m`) over the whole clock. No estimates in
this part. Two prefix tests identify the outputs even against
candidates solving on a shorter interval. These candidates don't
need to be illuminated or filed.
-/

/-- Workspace through `I`. -/
abbrev over (I : Set 𝓡) := d.D ∩ (I ×ˢ univ)

/-- Test the evolution from `launch` through `t`. -/
abbrev through (t : 𝓡) := d.over (uIcc d.launch t)

/-- Initial covector (blank it outside the launch workspace). -/
structure Seed (g : AsymptoticVector3 → AsymptoticVector3) : Prop where
  filed : MovingDomain.HasLineExtensionBound (space d.tier.H (d.z d.pier)) g
  support : Function.support g ⊆ MovingDomain.fibre d.K d.launch

/-- Launch data for label covector. -/
def Loaded (m : Vec) (g : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ x ∈ d.era, MovingDomain.oneForm d.Y m (d.launch, x) = g x

/-- Untapered drive. -/
def Drives (m f : Vec) (S : Set ST) : Prop :=
  ∀ p ∈ S, MovingDomain.haul d.Y m p = f p + d.B p *ᵥ d.light m p

/-- Global admissibility, but only imposing the drive through the
start of taper. -/
structure Renewal (m f : Vec) (g : AsymptoticVector3 → AsymptoticVector3) : Prop where
  ship : d.Ship m
  projected : MovingDomain.HasLineExtensionBound d.L (d.light m)
  starry : d.Starry (d.light m)
  loaded : d.Loaded m g
  drives : d.Drives m f (d.over (Iic d.taperStart))

/-- Prefix velocity comparison: starts with the prescribed covector
and evolves with the prescribed force (only the curl matters). -/
structure Tracks (v h : Vec) (f : Vec)
    (g : AsymptoticVector3 → AsymptoticVector3) (S : Set ST) : Prop where
  current : MovingDomain.Current d.D d.K d.Y v h
  start : MovingDomain.Starts d.D d.Y v d.launch g
  zero : EqOn h 0 S
  evolution : ∀ p ∈ S, MovingDomain.curlY d.Y
    (MovingDomain.recoil d.Y v) p = MovingDomain.curlY d.Y f p

/-- Renewal and prefix tests. -/
structure Renewable : Prop where
  renew {g f} (hg : d.Seed g) (hf : d.Ship f) :
    ∃ m, d.Renewal m f g
  impulse {m f g} (hm : d.Renewal m f g)
      {t} (ht : t ∈ d.U) (hle : t ≤ d.taperStart)
      {n I} (ho : OpenRep I) (hs : uIcc d.launch t ⊆ I)
      (hr : RegularOn n (d.over I)) (hi : MovingDomain.Inside (d.over I) d.K n)
      (hl : d.Loaded n g) (hd : d.Drives n f (d.through t)) :
    EqOn n m (d.through t) ∧ EqOn (d.light n) (d.light m) (d.through t)
  velocity {m f g} (hg : d.Seed g) (hf : d.Ship f) (hm : d.Renewal m f g)
      {t} (ht : t ∈ d.U) (hle : t ≤ d.taperStart)
      {v h} (hv : d.Tracks v h f g (d.through t)) :
    EqOn v (d.light m) (d.through t)
  light_up {f g} (hg : d.Seed g) (hf : d.Ship f) {v h}
      (hv : d.Tracks v h f g (d.through d.pier)) :
    d.Starry v

end ProbeBudget

class Driver : Prop where
  driving {d : ProbeBudget} (h : d.Climate) {χ} (hc : d.Tone χ) : d.Driving χ
  renewable {d : ProbeBudget} : d.Climate → d.tier = .K → d.Renewable

namespace ProbeBudget.Climate
export Driver (driving renewable)
end ProbeBudget.Climate

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
