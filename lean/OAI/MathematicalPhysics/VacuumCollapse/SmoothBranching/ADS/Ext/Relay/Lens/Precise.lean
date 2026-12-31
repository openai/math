module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.API

/-!
# Arc tests with control of screen stability

An auxiliary criterion for `Shot.Along`. It doesn't require any
information about the polarization angle, but assumes stronger
screen conditioning *along the ruling*. The endpoint exact
prices will be used to deduce relative steadiness by successively
proving arc properties.

Also: `Shot.Along.separation`, not requiring any stronger assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open DSL Stave Wing ZoomCalc

namespace Shot
variable [Zoom]

/-- The thickened arc criterion at a prefix, without screen conditions. -/
structure Follows' (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop where
  hit {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (f t).hit μ (a t+d) - (f t).hit 0 (a t))
  g {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (f t).g ((f t).hit μ (a t+d)))

/-- Stability budget at a prefix. When the first four conditions
hold at budget zero, the rest follow automatically by subtraction. -/
structure Stable (w : ℝ) (f : K → Shot K) (a : K → Coord K)
    (u : K → K) : Prop where
  weight : ∀ t ∈ delta, Price (-w) (u t)
  screen : ∀ t ∈ delta, Price (-w) ((f t).screen 0 (a t))
  inv : ∀ t ∈ delta, Price (-w) (((f t).screen 0 (a t))⁻¹)
  rate : ∀ t ∈ delta, Price (-w) (difZ ((f t).screen 0) (a t) (0,1))
  diff_weight : ∀ t ∈ delta, Price (100*w) (u t - u 0)
  diff_screen : ∀ t ∈ delta, Price (100*w) ((f t).screen 0 (a t) - (f 0).screen 0 (a 0))
  diff_rate : ∀ t ∈ delta, Price (100*w)
    (difZ ((f t).screen 0) (a t) (0,1) - difZ ((f 0).screen 0) (a 0) (0,1))

/-- `Along` criterion with screen stability at the prefixes. -/
structure Precise (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop where
  tau {t} : t ∈ delta → (f t).tau = (f 0).tau
  port {t} : t ∈ delta → (f t).port = (f 0).port
  ink {t} : t ∈ delta → 9/10 ≤ (f t).ink (a t)
  route : ∃ σ ds, Route a σ ds ∧ ∃ w ≥ 0, ∀ j ∈ Set.Icc 0 1,
    Follows' r f (fun t => ((a t).1, σ t j)) ∧
    Stable w f (fun t => ((a t).1, σ t j)) (fun t => ds t j)
  tile {d} : High (r.pitch/3) d →
    Arc (fun t => (f t).tile ((a t).1+d) - (f t).tile (a t).1)
  u {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (f t).u μ ((a t).1+d) - (f t).u 0 (a t).1)
  q : Arc (fun t => (f t).q (a t).1)
  p : Arc (fun t => (f t).p (a t).1)

  opt : ∃ p, ∀ t ∈ delta, ExactPrice p ((f t).opt 0 (a t) 0)
  core : ∃ p, ∀ t ∈ delta, ExactPrice p ((f t).core (a t)).det
  charge : ∃ p, ∀ t ∈ delta, ExactPrice p ((f t).charge (a t))
  rate : ∃ p, ∀ t ∈ delta, ExactPrice p ((f t).rate (a t))
  ratio :
    (r.cap = 0 ∧ ∀ t ∈ delta, ExactPrice 0 ((f t).ratio (a t))) ∨
    (Steady (fun t => (f t).ratio (a t)) ∧
     ∀ t ∈ delta, High r.cap ((f t).ratio (a t) - (f 0).ratio (a 0)))

end Shot

class PreciseTheory : Prop where
  along [Zoom] {r : Gear} {h} {f : K → Shot K} {a} :
    Shot.Precise r f a → (∀ t ∈ delta, Shot.Solo h r (f t)) → Shot.Along r f a
  separation [Zoom] {r : Gear} {h} {f : K → Shot K} {a} :
    Shot.Along r f a → (∀ t ∈ delta, Shot.Solo h r (f t)) →
    Arc (fun t => (f t).separation (a t))

namespace Shot.Precise
export PreciseTheory (along)
end Shot.Precise

namespace Shot.Along
export PreciseTheory (separation)
end Shot.Along

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
