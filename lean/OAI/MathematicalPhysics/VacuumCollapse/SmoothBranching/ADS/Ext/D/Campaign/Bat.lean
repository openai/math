module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinString
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesWatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Sending an initial discrepancy to the chamber solver

For the solve with G profiles on a GE-aperture in the join construction (ADS `dann`).
The two input metrics are
* `h`, warm (pre-activation; exactly axisymmetric in the shallow zone),
* `g`, a splice to the ordinary activated metric as one goes to the deeper zone.

We record a jet `j` as **optical target**. This is a chamber angular jet
(of a normalized graph, implicit via the aperture trick), not a spacetime jet.
The solve should bring the optical jet of the effective equations close to `j`,
while bringing the vacuum error also close to zero. `Light` asks that the
starting errors are already sufficiently small to drive the solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide G E
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

structure Bat (i : G.Issue) where
  h : Sky → MF
  g : Sky → MF
  /-- The jet target, indexed in **pocket coordinates**. -/
  j : Sky → K4 → Ark.Spot (Ark.length i.y) → KC

namespace Bat

abbrev Goal (i : G.Issue) := Sky → K4 → Ark.Spot (Ark.length i.y) → KC

variable (i : G.Issue)

/-- Zone where we regulate the target. -/
def track : Set K4 :=
  {u | u ∈ i.ann.pocketBand ∧ u 2 ∈ Wx.field i.y}

/-- For earnings, a depth range with adjustable lower boundary. -/
def belt (φ : K) : Set K4 :=
  {X | Fuzzy φ (i.h.level X) ∧ Fuzzy (i.h.level X) (2 * i.d.Hdiam)}

abbrev floor : K := 1e-19 * i.d.Ldiam

def main : Set K4 :=
  {X | X ∈ belt i (floor i) ∧ i.d.Admit i.ann 550 X}

/-- Where we must come in at high accuracy. -/
def hold : Set K4 :=
  {X | X ∈ main i ∧
    (Fuzzy (1e-5 * i.d.W) (i.h.level X) ∨ ¬ i.d.Admit i.ann 970 X)}

structure Fit (z : Slip) (venue f : Sky → MF) : Prop where
  joint : UniformZ (i.y.f * db i.y.page * c 13.55)
    (fun q : Sky × K4 => f q.1 q.2)
  price (a) : Price (z.x * z.page.v 225) (f a - venue a)
  real (a X s t) : conj (f a X s t) = f a X s t
  symm (a X) : (f a X).IsSymm
  beat {r} : Beat .entered i.y.time i.h.mz r → ∀ a, f (r+a) = f a
  shift {r : Sky} : r 2 = 0 → ∀ a, f (r+a) = r.turn.pull (f a)

variable {i} (b : Bat i)

/-- Conditions on the inputs. We pass a roof for the active scopes
(the initial, not enlarged, roof). -/
structure Charged (z : Slip) (venue : Sky → MF) (down : Wx.Roof i.y) : Prop where
  h_fit : Fit i z venue b.h
  g_fit : Fit i z venue b.g
  h_test : Wx.Test i.ann (Wx.warm i.y) b.h
  g_test : Wx.Test i.ann (Wx.active i.y down) b.g
  h_axis {X} : i.h.level X ∈ Wx.field i.y →
    ∀ t s s' v, b.h ![t,s,v] X = b.h ![t,s',v] X
  price (a) : Price (i.y.f * i.y.page.v 234) (b.g a - b.h a)
  same {X} : Fuzzy (i.h.level X) (3e-6 * i.d.W) ∨
      (i.h.level X ∈ Wx.field i.y ∧ ¬ i.d.Admit i.ann 900 X) →
    ∀ a, b.g a X = b.h a X
  j_real {u} : u ∈ track i → ∀ a s, conj (b.j a u s) = b.j a u s
  j_beat {u r} : u ∈ track i → Beat .entered i.y.time i.h.mz r →
    ∀ a, b.j (r+a) u = b.j a u
  j_shift {u u'} {r : Sky} : u ∈ track i → u' ∈ track i → r 2 = 0 →
    r.turn.pos (i.ann.pocketChart u) = i.ann.pocketChart u' →
    ∀ a, b.j (r+a) u = b.j a u'
  j_axis {u} : u ∈ track i → Fuzzy (u 2) (3e-6 * i.d.W) →
    ∀ t s s' v, b.j ![t,s,v] u = b.j ![t,s',v] u
  j_lifts : LiftsOn (fun q : Sky × K4 => b.j q.1 q.2) (Set.univ ×ˢ track i)
  j_arc {s} : s ∈ Wx.active i.y down → ∀ ⦃a u⦄,
    Wx.Probe i.ann s a u → Set.MapsTo u delta (track i) →
    Arc (fun t => b.j (a t) (u t))

theorem Charged.j_deck {b : Bat i} {z venue down} (h : b.Charged z venue down)
    {u u'} (hu : u ∈ track i) (hu' : u' ∈ track i)
    (eq : i.ann.pocketChart u = i.ann.pocketChart u') (a) :
    b.j a u = b.j a u' := by
  simpa only [zero_add] using h.j_shift (r := 0) hu hu' rfl (by simpa using eq) a

/-- Small error for a vacuum field and an optical reading
(in the same coordinates as the jet target). -/
structure Dim (F : Sky → MF) (J : Goal i) (U : Set K4) (p : ℝ) : Prop where
  vac (a) {X} : X ∈ U → Price p (F a X)
  optic (a) {u} : u ∈ i.ann.pocketBand → i.ann.pocketChart u ∈ U →
    Price p (J a u - b.j a u)

structure Light (z : Slip) (F : Sky → MF) (J : Goal i) : Prop where
  main : b.Dim F J (main i) (i.y.f * i.y.page.v 233.99)
  hold : b.Dim F J (hold i) (9.9 * z.year.P 2)

end Bat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
