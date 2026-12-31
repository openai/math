module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Offer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool

/-!
# D-return law

Input twist (Shield) and output stress (Bid.Law) of D returns
(Geons F4 and ADS emission). Signed momenta are normalized by brass.
The stress law prices errors in powers of brass: the momentum-tree
comparison will be sufficiently precise for these errors even with
many-many interactions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Spool RoadRates
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable (f : Gateway)

def priceKey (f : Gateway) : ℝ := f.c.ω * ADS.c 25

abbrev active (z : Place) := f.road.Act z.2.1

abbrev live (n : ℕ) (ℓ : f.register.Label) (z : Place) :=
  f.road.LiveAt n ℓ z.1.1 z.2.1 z.2.2

/-- Hard momentum normalized by brass (covariant). -/
def nail (a : Bool) (l : f.Leaf) (z : Place) : Fin 4 → K :=
  ((orient a : K) / f.c.brass) • f.c.momentum (f.arrow l).chirp z

/-- Contravariant. -/
def rod (a : Bool) (l : f.Leaf) (z : Place) : Fin 4 → K :=
  (f.c.gp z)⁻¹ *ᵥ nail f a l z

/-- Into KC. -/
def baton (a : Bool) (l : f.Leaf) (z : Place) :=
  KC.ofK ∘ rod f a l z

/-- Modulated directional derivative. -/
def along (a : Bool) (l : f.Leaf) (ℓ : f.register.Label) (B : Place → KC)
    (z : Place) : KC :=
  baton f a l z ⬝ᵥ fun i => f.c.der (f.road.momentum ℓ) i B z

structure Glass (f : Gateway) where
  /-- Solo twists at signed glider modes (Bool gives sign). -/
  solo : Bool → f.Leaf → f.Glider → Place → KC

variable {f}

def Glass.twist (g : Glass f) (b : Bool) (τ : f.Txn) (j : f.Glider) (z : Place) : KC :=
  ∑ i, g.solo b (τ, i) j z

def Glass.psi (g : Glass f) := g.twist true

abbrev noteOf (b : Bool) (j : f.Glider) : f.register.Label := .primary j (orient b)

abbrev Primes (f : Gateway) := Bool → f.Glider → Place → KM

/-- Twist input. `y` gives scaled primary waves, `n` the payload.
To pass the shield through a transaction we only need a bound on the
sum of solo twists at each primary wave number. -/
structure Shield (g : Glass f) (n : ℕ) (y : Primes f) : Prop where
  lifts (b l) :
    LiftsOn (Function.uncurry (g.solo b l))
      {p | active f p.2 ∧ portico f l p.2}
  hol {l z} : active f z → portico f l z → ∀ b j,
    Hol (g.solo b l j) (f.road.hood .regular z)
  price {l z} : active f z → portico f l z → ∀ b j, Price (-10 * f.c.ω) (g.solo b l j z)
  live {l z b j} : active f z → portico f l z → g.solo b l j z ≠ 0 →
    Stress.live f n (noteOf b j) z
  launch {l z} : active f z → portico f l z → f.c.DeckY (z.2.2 - f.start l) →
    ∀ b j, g.solo b l j z = 0

  shift {l z} : active f z → portico f l z → ∀ b j,
    Price (0.5 * priceKey f)
      (2 * along f true l (noteOf b j) (g.solo b l j) z -
        f.c.brass * (baton f true l z ⬝ᵥ (y b j z *ᵥ baton f true l z)))
  twist {τ z} : active f z → market f τ z → ∀ b j, Price 0 (g.twist b τ j z)

abbrev Launch (f : Gateway) := Bool → f.Leaf → Slice → KC

namespace Bid
variable (v : Bid f) (g : Glass f) (t : Ticket f)

/-- Leading stress as a normalized tensor (without the volume). -/
def stress (z : Place) : KM :=
  ∑ a, ∑ᶠ l,
    (v.B a l z) • Matrix.vecMulVec (baton f a l z) (baton f a l z)

structure Law (launch : Launch f) (S : Place → KM) : Prop where
  price {z} : active f z → ∀ a τ, Price 0 (v.amount a τ z)
  nil {z a τ} : active f z → v.amount a τ z ≠ 0 → market f τ z
  leading {z τ} : active f z → market f τ z → ∀ a, t.Matches a τ →
    Price (κ * f.c.ω) (v.amount a τ z - principal launch a τ z)
  hol {z} : active f z → ∀ a l, Hol (v.B a l) (f.road.hood .regular z)
  bound {z} : active f z → ∀ a l, Price (-0.1 * priceKey f) (v.B a l z)
  support {z a l} : active f z → v.B a l z ≠ 0 →
    portico f l z ∧ live f f.c.wall t.label z
  /-- Hard energy transport. We've kept only a bound on the
  local divergence coefficient r. -/
  div {z l} : active f z → t.here z.2.1 → portico f l z → live f f.c.wall t.label z →
    ∀ a, ∃ r : KC, Price (-0.11 * f.c.ω) r ∧
      Price (0.01 * priceKey f)
        (along f a l t.label (v.B a l) z + r * v.B a l z -
          KC.I * f.c.dSlope ^ 2 * v.amount a l.1 z * t.xi g.psi a l.1 z)
  return_law {z} : active f z → t.here z.2.1 →
    Price (-2.99 * priceKey f)
      (S z - (f.c.volume z * f.c.brass ^ 3) • v.stress z)

end Bid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
