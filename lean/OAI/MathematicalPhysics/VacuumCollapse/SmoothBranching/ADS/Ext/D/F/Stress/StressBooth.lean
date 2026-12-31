module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Brazier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pit

/-!
# Interaction at a booth

At a crossing we show the focused recursion agrees with a plane one,
to high accuracy. This is the single-point part of D returns (Geons F4
and ADS emission).

* `Booth`: transaction at a point, measured in a boosted frame.
  Given its singleton TT coordinates it has an interaction amount
  (rescaled action). No rank stability of the full equations is needed:
  the amount can be estimated to a lesser precision at a planar seed.
* `Form`: hypotheses for comparison to the plane interaction. They
  concern the hard channels and their singleton and soft inputs.
* `Result`: in particular we may go all the way to the coatom
  (complement of a singleton) and identify its source in pairing,
  with its full twist factor.

Dedicated contract: `BoothTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open RoadRates Finset Bare
open scoped Matrix

section
variable [Request] [Design] [Forecast] [Zoom]

/-- What is lost to each hard derivative. -/
abbrev hurt (c : Chance) : ℝ := c.ω * ADS.c 25

structure Booth (f : Gateway) where
  a : Bool
  τ : f.Txn
  u : KV 4
  tt : f.Leg → Fin 2 → KC

namespace Booth
variable {f : Gateway} (w : Booth f)

def P (f : Gateway) (a : Bool) (l : f.Leaf) (u : KV 4) : Tree.V KC :=
  KC.ofK ∘ (((orient a : K) / f.c.brass) • (f.arrow l).chirp.momentum f.c u)

def g : KM := (f.c.b.gPocket w.u).map KC.ofK
def E : KM := (Geo.frame (f.c.b.gPocket w.u) true).map KC.ofK
def r (i : f.Leg) : Tree.V KC := P f w.a (w.τ, i) w.u

def h (i : f.Leg) : KM := Pit.write w.g w.E (w.r i) (w.tt i)

structure Safe : Prop where
  pos : 0 < f.c.ω
  large : 1000 * f.c.ω ≤ hurt f.c
  seed : f.Seed
  planar (i) : f.PlanarAt w.τ w.u i
  gram : Pit.Gram w.g w.g⁻¹ w.E
  g : Price 0 w.g
  inv : Price 0 w.g⁻¹
  E : Price 0 w.E
  null (i) : Tree.sq w.g (w.r i) = 0
  r : Price 0 w.r
  total : Price (0.9 * hurt f.c) (∑ i, w.r i)
  tt : Price 0 w.tt

def length : KC := ((f.stretch w.τ * f.c.dSlope : K) : KC)

def node : KC := (orient w.a : KC) * f.size w.τ * w.length

/-- Stretch-boost and null shear, and screen swap. -/
def jac : KM :=
  let s : KC := f.shift w.τ
  let v := w.length • w.E.col 1
  (Matrix.of ![v, w.E.col 3 - s • v, w.E.col 2,
    w.length⁻¹ • w.E.col 0 - s • w.E.col 3 + (s ^ 2 / 2) • v])ᵀ

def p (i : f.Leg) : Tree.V KC := w.node⁻¹ • (w.jacᵀ *ᵥ w.r i)
def hp (i : f.Leg) : KM := w.jacᵀ * w.h i * w.jac

def action : KC :=
  let y := Tree.build (SW.Rosen.metric 1) w.p w.hp
    (Tree.channel univ) (Tree.ray w.p (Pi.single 0 1))
  Tree.action w.p y univ

/-- Scaled action in the boosted frame. -/
def amount : KC :=
  -w.action / 2 * (f.stretch w.τ * f.size w.τ : KC) ^ 2

structure Facts : Prop where
  price : Price 0 w.amount
  nil (i) : w.tt i = 0 → w.amount = 0
  planar {c : f.Leg → KC} (hc : Price 0 c)
      (ht : ∀ i, Price (κ * f.c.ω) (w.tt i - ![c i, 0])) :
    Price (κ * f.c.ω) (w.amount - t0 f.toFoundry w.τ * ∏ i, c i)

variable {σ : Type} [Finite σ] {pin : σ}

def quick (s : Finset f.Leg) : Tree.V KC :=
  (f.c.brass : KC) • ∑ i ∈ s, w.r i

abbrev ride := haul (r := f.register) w.a w.τ

variable (phase : f.Leg → KC)
  (b : Brazier f.register pin) (e : Pattern f.register pin) (d : MI σ)

/-- Data for comparison up to an index. In the middle equations
the low-multiplicity terms just have to fit in the error. -/
structure Form : Prop where
  exact_phase (i) : ExactPrice 0 (phase i)
  head : b.g.1 = w.g
  solid : b.Solid (hurt f.c)
  vol : ExactPrice 0 b.vol
  cosmo : Price (0.6 * hurt f.c - 2 * hurt f.c) b.Λ
  slow : Count (hurt f.c) (0.6 * hurt f.c) (b.g - constant b.g.1)
  stop : d.size ≤ b.stop
  warm : b.Warm
  has : b.Has e d
  beta (s) : Price 0 (b.beta w.a w.τ s)
  soft {c} : c ≤ d → e.legs c = ∅ →
    Count (hurt f.c) (0.7 * hurt f.c) (b.fuel 0 c)
  planes {c s} : c ≤ d → e.legs c = s → s.Nonempty → Thin s →
    let y := b.fuel (w.ride s) c
    SW.Slice (Pit.back w.E) y.1 ∧
    Price (-0.02 * hurt f.c) y.1 ∧
    Count (hurt f.c) (0.6 * hurt f.c) (y - ray (w.quick s) y.1)
  single {c i} : c ≤ d → e.legs c = {i} →
    Price (0.2 * hurt f.c)
      ((b.fuel (w.ride {i}) c).1 - if c pin = 0 then phase i • w.h i else 0)

  middle {c s} : c ≤ d → e.legs c = s → Middle s →
    ∃ (err : KM), Price (-1.5 * hurt f.c) err ∧
      ∀ x, SW.Slice (Pit.back w.E) x →
        EE.pair x (linear b.Λ b.vol b.g (b.fuel (w.ride s) c) +
          (b.many (w.ride s) c + err)) = 0

/-- Sharp comparison results. -/
structure Result : Prop where
  price {s} : e.legs d = s → Thin s → Count (hurt f.c) 0 (b.fuel (w.ride s) d)
  tip {s i} : e.legs d = s → s = {i}ᶜ →
    Price (-1.87 * hurt f.c)
      (EE.pair (w.h i) (b.many (w.ride s) d) -
        b.vol * f.c.brass ^ 2 * f.c.dSlope ^ 2 * (-2) * w.amount *
          (∏ j ∈ s, phase j) * divided (d pin) (-b.beta w.a w.τ s))

end Booth
end

class BoothTheory : Prop where
  facts [Request] [Design] [Forecast] [Zoom] {f : Gateway} {w : Booth f}
    (hw : w.Safe) : w.Facts
  interaction [Request] [Design] [Forecast] [Zoom] {f : Gateway} {w : Booth f}
    {σ : Type} [Finite σ] {pin : σ} {phase} {b : Brazier f.register pin} {e d}
    (hw : w.Safe) (h : w.Form phase b e d) :
    w.Result phase b e d

namespace Booth.Safe
export BoothTheory (facts interaction)
end Booth.Safe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
