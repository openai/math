module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SolveFees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDSlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveRig

/-!
# Emission polarization theorem

Produces a `Kit` of payment recipes for an emission layout, and a
shift of phase at the primary gliders, with a guarantee. If the
return stress law holds and if we launch scalar data conforming
to the recipes, we get the desired stresses up to a small fee.
A displacement of the primary-wave normalization in a small box
is allowed; the kit does not depend on that displacement.

Cf. ADS demit, real screen lead, and Geons F4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Spool Stress Glider

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- State of the scaled primary waves, with a small displacement. -/
structure Pin (q : Book f) (a : f.Glider → Rhythm) (y : Primes f) : Prop where
  lifts : Lifts (Function.uncurry a)
  beats (j) : Beats f.c (a j)
  flat (j v) : Price (f.c.ω * 1e-9) (a j v - 1)
  wave (j) : y true j = q.get false (.primary j 1) (0, f.c.primer • a j)
  neg (j) : y false j = star (y true j)

def productAt (launch : Launch f) (b : Bool) (τ : f.Txn) (z : Place) : KC :=
  ∏ i, launch b (τ, i) (z.1, (f.arrow (τ, i)).foot z.2)

abbrev testedD (q : Book f) (j : f.Glider) (z : Place) (S : KM) : KC :=
  contract (star (q.wave j z.2)) S

abbrev weakE (f : Gateway) (ℓ : f.register.Label) (z : Place) (S : KM) : KC :=
  EE.pair ((ED.gauge f.c false z).pols (ED.mom f.road ℓ z) 0) S

abbrev testedE (f : Gateway) (ℓ : f.register.Label) (z : Place) (S : KM) : PairC :=
  (ED.gauge f.c false z).ears (ED.mom f.road ℓ z) (ED.rad f.road ℓ z) S

/-- Radial and angular support of the detuning response. -/
def stripeD (f : Gateway) (j : f.Glider) (z : Place) : Prop :=
  Price 0 (f.across j.1 z.2.1) ∧
    ∃ i v, f.c.DeckY v ∧ Price f.c.bellWidth (z.2.2 - f.seat (.inl (j.1, i)) - v)

namespace Kit

/-- Recipe, just where the detuning transactions can contribute. -/
structure AskD (k : Kit f) (launch : Launch f) (j : f.Glider)
    (z : Place) (o : f.Detuner → K) : Prop where
  price : Price 0 o
  request (d : f.Detuner) (b) :
    j.1 = d.1 → active f z → Price 0 (f.across j.1 z.2.1) →
    f.Precise (.inl d) z.2.1 → market f (.inl d) z →
    Price (f.c.ω * 1e-10) (productAt launch b (.inl d) z - k.requestD d z.2.2 (o d))

structure ReturnD (k : Kit f) (q : Book f) (j : f.Glider)
    (z : Place) (o : f.Detuner → K) (S : KM) : Prop where
  leading : Price (rate f.c + f.c.ω * 1e-14)
    (testedD q j z S - k.profileD j z.2.1 z.2.2 o)
  tiny : ¬ stripeD f j z → Price (rate f.c + 10 * f.c.ω) (testedD q j z S)
  nil : ¬ stripeD f j z → k.profileD j z.2.1 z.2.2 o = 0

/-- Recipe at positive frequency, through the active half-belt.
The cells are selected as in `Foundry.Banners.cover`. -/
structure AskE (k : Kit f) (launch : Launch f) (j : f.Target) (n : Fin f.c.banner)
    (z : Place) (o : f.Cell → PairC) (s : Finset f.Cell) : Prop where
  act : active f z
  here : f.road.InHalf (f.half j) z.2.1
  inner : (f.front (f.carrier j)).Inner f.c (z.1.1, z.2.2)
  cells (a) : a ∈ s ↔ f.aim a = (j, n) ∧ f.bell (.inr (a, true)) z.2.2 ≠ 0
  price : Price 0 o
  request (d : f.Emit) :
    f.aim d.1 = (j, n) → Price 0 (f.across (f.port j).1 z.2.1) →
    f.Precise (.inr d) z.2.1 → market f (.inr d) z →
    Price (f.c.ω * 1e-10) (productAt launch true (.inr d) z - k.requestE d z.2.2 (o d.1))

structure ReturnE (k : Kit f) (j : f.Target) (n : Fin f.c.banner)
    (z : Place) (o : f.Cell → PairC) (s : Finset f.Cell) (S : KM) : Prop where
  price : Price (rate f.c - f.c.ω * 1e-6) S
  weak : Price (rate f.c + f.c.dWidth - f.c.ω * 1e-6)
    (weakE f (Ticket.emit j n).label z S)
  leading (i) : Price (rate f.c + f.c.ω + hue f.c i + f.c.ω * 1e-14)
    (testedE f (Ticket.emit j n).label z S i - k.profileE j z.2.1 z.2.2 o s i)
  tiny : ¬ Price 0 (f.across (f.port j).1 z.2.1) → Price (rate f.c + 10 * f.c.ω) S
  faint : ¬ Price 0 (f.across (f.port j).1 z.2.1) →
    Price (rate f.c + 10 * f.c.ω) (testedE f (Ticket.emit j n).label z S)
  nil : ¬ Price 0 (f.across (f.port j).1 z.2.1) → k.profileE j z.2.1 z.2.2 o s = 0

structure Lit (k : Kit f) (q : Book f) (g : Glass f) : Prop where
  det {v : Bid f} {j launch S z o} :
    v.Law g (.det j) launch S → k.AskD launch j z o → k.ReturnD q j z o (S z)
  emit {v : Bid f} {j n launch S z o s} :
    v.Law g (.emit j n) launch S → k.AskE launch j n z o s → k.ReturnE j n z o s (S z)

def Fires (k : Kit f) (q : Book f) : Prop :=
  ∀ {n : ℕ} {a y}, 0 < n → Pin q a y → ∃ g, Shield g n y ∧ k.Lit q g

end Kit

class Theory [Request] [Design] [Forecast] [Zoom] : Prop where
  kit {f : Gateway} {q : Book f} : f.Usable → q.Pilot → ∃ k : Kit f, k.Good ∧ k.Fires q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar
