module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Origin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Sheet

/-!
# The D beam findings at the low emission station

In ADS demit, on the inspected wave sheet, the results here are
for the clean (bare) part. Complementary to general wave economics.
As in Geons F4, amplitudes are graded; analyses of different complete
transactions can use different normalizations.

* Static purity. Thus e.g. using a marker once can only get the D
  charge to zero if paid for by all the other legs.
* Sharp primary pricing. Fees for D waves in the presence of many
  glider launches would be damaging once the wave returns and must
  output a *priced* contribution. For waves with zero D charge
  we get sharp pricing, provided transaction twists behave nicely.
* Return law. Throw away the ordinary economics now; calculate
  a precise coefficient at ticket degree, in launch prices, down to
  common forcing in the energy divergence. This also uses transaction
  twists; among other things this computes the *power* of their total
  at a high emission.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Stress
open ZoomCalc
open Fees Spool Wave
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {σ : Type}

/-- Scaled primary waves. -/
def core (q : Glider.Book f) (a : Rail f) : Primes f :=
  fun b j =>
    let y := q.get false (.primary j 1) (0, mon (-f.c.p0) • a.pin j)
    if b then y else star y

/-- Controlled twists. -/
structure Focused (q : Glider.Book f) (a : Rail f) (g : Glass f) : Prop where
  price : Price (f.c.p0 + 0.995 * priceKey f) a.pin
  shield : Shield g (f.c.m.v 241.35) (core q a)

/-- Valuation by launch prices. -/
def total {c : Chance} [Finite σ] (w : Token c → ℝ) : Index c σ → ℝ :=
  MI.weight (Sum.elim w 0)

/-- Each D beam launched in the plus polarization. -/
structure Fired (a : Rail f) (w : Token f.c → ℝ) (launch : Launch f) : Prop where
  pin : w .pin = f.c.p0
  price : Price 0 launch
  neg : launch false = star (launch true)
  shoot (l z) : mon (-w (f.token l)) • a.shoot l z = ![launch true l z, 0]

variable [Finite σ]
variable (s : Sheet f σ) (cap : ℕ) (q : Glider.Book f) (a : Rail f)

/-- Static facts, independent of sharp prices. -/
structure Inspection : Prop where
  singleton (i) : f.onBench.EqOn (s.S (token i)) (s.issue (token i))
  sl_zero {i} : ¬ external i → ∀ ℓ, f.bench.EqOn (s.sl (token i) ℓ) 0
  origin {d : Index f.c σ} {ℓ} : d.size ≤ cap → Clean d → f.road.Tickets ℓ →
    ¬ Origin f d ℓ → f.bench.EqOn (s.sl d ℓ) 0 ∧ s.Silent d ℓ
  pin (j) : f.bench.EqOn (s.yl (token .pin) (.primary j 1))
    (q.get false (.primary j 1) (0, a.pin j))
  pin_neg (j) : f.bench.EqOn (s.yl (token .pin) (.primary j (-1)))
    (star (q.get false (.primary j 1) (0, a.pin j)))
  tail (j) : s.tail (token .pin) j = q.ring (.primary j 1) (0, a.pin j)

/-- Sharp prices on D-free responses. -/
structure Secured (s : Sheet f σ) (d : Index f.c σ) : Prop where
  earns {ℓ} : f.road.Tickets ℓ → ℓ.D = 0 → s.Earns d ℓ (sharp d)
  sl {ℓ} : f.road.Tickets ℓ → ℓ.D = 0 → ∀ z ∈ f.bench, Price (sharp d) (s.sl d ℓ z)
  tail : Price (sharp d) (s.tail d)
  knot : Price (sharp d) (s.knot d)

/-- D beam findings. -/
structure Findings : Prop extends Inspection s cap q a where
  secure {g} : Focused q a g → ∀ {d : Index f.c σ}, d.size ≤ cap → Clean d → Secured s d
  bid {g w launch} : Focused q a g → Fired a w launch → ∀ t : Ticket f,
    (t.degree (σ := σ)).size ≤ cap →
    ∃ v : Bid f, v.Law g t launch
      (mon (-total w (t.degree (σ := σ))) • s.sl t.degree t.label)

/-- Return stress theory. -/
class Badge [Request] [Design] [Forecast] [Zoom] : Prop where
  findings {f : Gateway} {σ : Type} [Finite σ] {s : Sheet f σ} {cap Λp q a} :
    s.Ready cap Λp q a → Findings s cap q a

end Stress
end

namespace Wave.Sheet.Ready

export Stress.Badge (findings)

end Wave.Sheet.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
