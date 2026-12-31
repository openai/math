module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aria
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchFoundry

/-!
# Optical preparation at launch

Reflecting proof (ADS chapter G). Once prepayment has provided
good effective residuals, we still have to do an optical calculation
before the first activation. This includes conjugate prepayment
for the generating-function equation. It's important to still
have some slow widths at this point; we do not need to maintain
these widths after preparation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped FastInstances

variable [Request] [Design] [Block] [Foundry]

variable (t : Seed K) (w : Cache K KC) (c : Catalyst K)

/-- Edits to the optical fields. -/
structure Edit where
  face : TS K → K
  loft : TS K → K
  freq : K × K → K
  light : Label K → TS K → Bool → KC

def Edit.seed (d : Edit) : Seed K :=
  { t with face := d.face, loft := d.loft, freq := d.freq }

def Edit.cache (d : Edit) : Cache K KC :=
  { w with light := d.light }

/-- Output, using the edits as new fields. -/
structure Lit (r : ℝ) (k : ℕ) : Prop where
  ready : t.Ready (Check.softPrice true r) (Check.rate true r)
  close : t.CloseTo Foundry.model.seed (r * (k / (5 * HG)))
  light : StoredOn (c.labels t.beats).set (Check.wavePrice true r k) (Check.rate true r)
    t.optPer w.light
  single {l} (hl : l ∈ (c.labels t.beats).set) (i) :
    ∀ x ∈ t.Rink (-1/4), Price (Check.single true r k) (w.optLeg t l i x)
  a_off {l} (hl : l ∈ (c.labels t.beats).set) (i) :
    ∀ x ∈ t.Rink (-1/4), (¬ t.Here l i (Check.thin true) (t.seat x)) →
      Price (Check.single true r k) (w.da t.toTicks l i x)
  coarse : ∀ x ∈ t.Rink (-1/4), Price (Check.coarse true r k) (t.opt x)
  opt : ∀ x ∈ t.Rink (-1/4), Price (Check.mean true r k) (w.optMean t c x)
  guard : ∀ x ∈ t.Rink (-1/4), t.OptSafe (mon r) x

def ring : Set (KV 4) :=
  {x ∈ t.Lane (-0.5) | AxK.srad x ≤ 3.8 * t.m}

/-- Slow widths locally around the photon sphere. -/
def Mellow {A : Type} [Arcs A] (f : KV 4 → A) : Prop :=
  ∀ x ∈ ring t, Hol (fun a => f (Voice.path x a)) Aria.motion

/-- Input for the launch optical calculation. -/
structure Amber (r : ℝ) (k : ℕ) : Prop where
  catalyst : c.Good r
  fixed : t = { Foundry.model.seed with cloth := t.cloth, charge := t.charge
                                        ink := t.ink, pot := t.pot }
  ready : t.Ready (Check.softPrice true r) (Check.rate true r)
  close : t.CloseTo Foundry.model.seed (0.9 * k * r)
  slow : Mellow t t.g
  phase : StoredOn (c.labels t.beats).set (Check.phasePrice true r) (Check.rate true r)
    t.spacePer w.phase
  geom : StoredOn (c.labels t.beats).set (0.98 * k * r) (Check.rate true r)
    t.spacePer w.geom
  phase_slow {l} (hl : l ∈ (c.labels t.beats).set) : Mellow t (w.phase l)
  geom_slow {l} (hl : l ∈ (c.labels t.beats).set) : Mellow t (w.geom l)
  off {l} (hl : l ∈ (c.labels t.beats).set) (i) :
    ∀ x ∈ ring t, (¬ t.Here l i 0.5 x) → w.geom l x i = 0
  near {l} (hl : l ∈ (c.labels t.beats).set) (i) :
    ∀ x ∈ ring t, t.Here l i (Check.wide true) x →
      Price (Check.phaseGain true r - r) (w.phaseError t c r l i x)

class Theory : Prop where
  light : ∀ᶠ k in atTop, ∀ᶠ r in atTop, ∀ t w c, Amber t w c r k →
    ∃ d : Edit, Lit (d.seed t) (d.cache w) c r k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray
