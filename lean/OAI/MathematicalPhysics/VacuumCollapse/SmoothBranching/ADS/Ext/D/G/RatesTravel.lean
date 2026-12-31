module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesNative

/-!
# Travel

Motion within a chord sector and transfer rules for the rates of
activation in ADS `dann` (compare F.C on gliding rates).

There's a slight challenge near *both* endpoints of a chord, i.e.
where depth is very small. Suppose depth in units of chord diameter
is `h`. Everything is moving; in natural coordinates the motion
might even be much bigger than `h`. If we identify *slopes* of
neighboring chords by affine stretch **mapping endpoints to
endpoints**, we get a simple equivalence of motion criteria.
The extra smallness factor on the motion in either depth or (so
straightened) slope is like square root of `h`. This is expressed
here in terms of prices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Wx
open ZoomCalc DSL T.Glide D.Geo DSL.Geo

variable [Request] [Design] [Forecast] [Zoom]

structure Traction (y : Slip) (c : Coil) (i : Band y.page) : Prop where
  tuned : c.Tuned
  dial : c.d = y.nextDial
  fee : c.fee = y.f * i.scale
  roof : c.roof = true
  rev : c.rev = false
  hi : c.taper.hi ≤ 0
  gap : Low (2 * c.fee) (c.taper.hi - c.taper.lo)
  side (Y) : c.Center Y → c.ribbon.side Y = 0

variable (y : Slip) (c : Coil)

/-! ## A short chord in slope coordinates -/

abbrev ride (l : Launch K) := c.pocket ∘ here c l

/-- Also valid for a coil without the specific traction parameters. -/
structure Spin : Prop where
  slope {a} : c.Wavy a → Price 0 (c.wing.warp.slope a)
  wavy {l v} : c.Pure l → Price 0 v → c.Wavy (here c l v)
  band {a} : c.Wavy a → c.pocket a ∈ c.b.pocketBand
  pos {a} : c.Wavy a → c.wing.chart.pos a = c.cart a
  hol {l} : c.Pure l →
    Hol (here c l) {v | Price 0 v} ∧ Hol (ride c l) {v | Price 0 v}
  speed {l v} : c.Pure l → Price 0 v →
    let d := difZ (ride c l) v 1
    Price c.fee d ∧ ExactPrice c.fee (d 3) ∧ Price (2 * c.fee) (d 2)
  depth {a} : 0 < c.wing.chart.light a →
    |c.depth a| ≤ 3 * c.diam ∧ (c.roof = false → |c.depth a| ≤ 2 * c.diam)

/-! ## Consequences of sample motion -/

def depthPrice (x : K) := kappa y x - 2 * c.fee

def rate (g : Gauge) (x : K) := g.ang - c.fee + depthPrice y c x / 2

/-- Move inward in affine coordinates toward the hinge area. -/
def taxi (e u : K) (a : Coord K) : Coord K :=
  (a.1, (1 - u) * a.2 + u * e)

/-- Motion of a scalar field through delta. -/
structure Drift (r : ℝ) (f : K → K) : Prop where
  arc : Arc f
  delta {t} : t ∈ delta → High r (f t - f 0)

structure Lens (g : Gauge) (a : K → Coord K) : Prop where
  arc : Arc a
  sector : ∃ z, c.Center z ∧ ∀ t ∈ delta, c.wavy z (a t)
  lower : extra y ≤ g.time
  width : g.time + extra y ≤ g.ang
  upper : c.fee + extra y ≤ g.ang
  line : Set.MapsTo (Prod.fst ∘ a) delta (box (labelWidths c g) (a 0).1)
  slide : Drift g.ang (Prod.snd ∘ a)

abbrev chartJac (a : Coord K) : Geo.Mat K :=
  Matrix.of fun i j => difZ c.wing.chart.pos a (Wing.unit j) i

structure Trace (g : Gauge) (a : K → Coord K) : Prop where
  lens : Lens y c g a
  pocket : Arc (c.pocket ∘ a)
  box : Set.MapsTo (c.pocket ∘ a) delta (box ![g.time,g.time,c.fee+g.ang,g.ang] (c.pocket (a 0)))
  fee : 2 * c.fee ≤ kappa y (c.depth (a 0))
  level {t} : t ∈ delta → c.b.level (c.cart (a t)) = c.depth (a t)
  cart : Arc (c.cart ∘ a)
  aff : Drift g.ang (fun t => (a t).2)
  crest : Drift (g.ang - c.fee) (fun t => c.crest (a t).1)
  slope : Drift (g.ang - c.fee) (c.wing.warp.slope ∘ a)

  light : Drift 0 (c.wing.chart.light ∘ a)
  shine : Drift 0 (fun t => c.wing.shine (a t).1)
  canvas : Drift 0 (c.wing.canvas ∘ a)
  hinge : Drift 0 (c.wing.hinge ∘ a)
  plus : Drift 0 (c.wing.warp.plus ∘ c.wing.warp.bend ∘ a)
  minus : Drift 0 (c.wing.warp.minus ∘ c.wing.warp.bend ∘ a)
  g_bend : Drift (g.ang - c.fee) (c.wing.warp.g ∘ c.wing.warp.bend ∘ a)
  leg_bend : Drift (g.ang - c.fee) (c.wing.leg ∘ c.wing.warp.bend ∘ a)
  w : Arc (c.wing.w 0 ∘ a)
  jac : Arc (chartJac c ∘ a)
  jac_high : ∀ t ∈ delta, High (extra y / 2) (chartJac c (a t) - chartJac c (a 0))
  gSlope : Drift (g.ang - c.fee) (fun t =>
    difZ c.wing.warp.g (c.wing.warp.bend (a t)) (0,1))
  pol : Arc (c.wing.pol 0 ∘ a)

  nudge {a'} : Arc a' →
    (∀ t ∈ delta, High (10 * g.ang) (a' t - a t)) → Lens y c g a'

structure View (g : Gauge) (A : K → KV 3) (a : K → Coord K)
    : Prop extends Trace y c g a where
  slip : Slipstream c g A (fun t => (a t).1)
  kappa {t} : t ∈ delta → kappa y (c.depth (a t)) = kappa y (c.depth (a 0))
  taxi : Crown c 4 (a 0).1 → 0 < c.depth (a 0) → ∀ ⦃e⦄, High c.fee e →
    ∀ ⦃u⦄, u ∈ Set.Icc (0 : K) 1 →
      Sample y c g A (taxi e u ∘ a) ∧ Fuzzy (c.depth (a 0)) (c.depth (taxi e u (a 0)))

/-! ## Straightened slope -/

def lo (l : Launch K) : K :=
  Classical.epsilon fun v => Price 0 v ∧ v < 0 ∧ depth c l v = 0

def hi (l : Launch K) : K :=
  Classical.epsilon fun v => Price 0 v ∧ 0 < v ∧ depth c l v = 0

def fraction (l : Launch K) (v : K) : K :=
  (v - lo c l) / (hi c l - lo c l)

def step (l : Launch K) (w : K) : K :=
  lo c l + (hi c l - lo c l) * w

def mark (a : Coord K) : K :=
  fraction c a.1 (c.wing.warp.slope a)

structure Ends (l : Launch K) : Prop where
  price_lo : ExactPrice 0 (lo c l)
  price_hi : ExactPrice 0 (hi c l)
  left : lo c l < 0
  right : 0 < hi c l
  factor {v} : Price 0 v → ∃ u, 0 < u ∧ ExactPrice (2 * c.fee) u ∧
    depth c l v = u * (v - lo c l) * (hi c l - v)

structure Collision (q : Coord K) : Prop where
  depth : Price (2 * c.fee) (c.depth q)
  band : c.pocket q ∈ c.b.pocketBand
  level : c.b.level (c.cart q) = c.depth q
  slope : Price 0 (c.wing.warp.slope q)
  g : Price 0 (c.wing.warp.g (c.wing.warp.bend q))
  leg : Price 0 (c.wing.leg (c.wing.warp.bend q))
  pos : c.wing.chart.pos q = c.cart q

/-! ## Motion rules -/

structure Route : Prop where
  view {g A a} : Sample y c g A a → View y c g A a
  shine {l} : 0 < c.wing.shine l → Crown c 4 l
  light {q} : 0 < c.wing.chart.light q → c.Wavy q ∧ Crown c 4 q.1
  -- Enter from an arbitrary pocket lift
  enter {g A p q τ} : Probe c.b (scope y g Set.univ) A p →
    τ ∈ delta → p τ ∈ c.b.pocketBand →
    c.Wavy q → c.cart q = c.b.pocketChart (p τ) →
    Legit y g (p τ 2) →
    ∃ a, Sample y c g A a ∧ a τ = q ∧
      ∀ t ∈ delta, c.cart (a t) = c.b.pocketChart (p t)
  -- Or coarser depth motion, without resolving endpoints
  inspect {g p q τ} : Arc p → τ ∈ delta → p τ ∈ c.b.pocketBand →
    c.Wavy q → c.cart q = c.b.pocketChart (p τ) →
    extra y ≤ g.time → g.time + extra y ≤ g.ang → c.fee + extra y ≤ g.ang →
    Set.MapsTo p delta (box ![g.time,g.time,c.fee+g.ang,g.ang] (p 0)) →
    ∃ a, Lens y c g a ∧ a τ = q ∧ ∀ t ∈ delta, c.cart (a t) = c.b.pocketChart (p t)
  see {g a} : Lens y c g a → Trace y c g a
  ends {l} : Crown c 4 l → Ends c l
  collision {q} : c.Wavy q → Collision c q
  here {l v} : c.Pure l → Price 0 v → c.Wavy (here c l v)
  crown {g A l} : Slipstream c g A l → c.fee < g.ang →
    ∀ {τ r}, τ ∈ delta → (Crown c r (l τ) ↔ Crown c r (l 0))
  mark {g A a} : Sample y c g A a → Crown c 4 (a 0).1 →
    Drift (rate y c g (c.depth (a 0))) (mark c ∘ a)
  endpoints {g A l} : Slipstream c g A l → Crown c 4 (l 0) →
    c.fee < g.ang →
    Drift (g.ang - c.fee) (lo c ∘ l) ∧ Drift (g.ang - c.fee) (hi c ∘ l)
  step {g A l} : Slipstream c g A l → Crown c 4 (l 0) →
    ∀ w : K → K, Price 0 (w 0) →
      let a := fun t => Wx.here c (l t) (Wx.step c (l t) (w t))
      Legit y g (c.depth (a 0)) →
      Drift (rate y c g (c.depth (a 0))) w →
      Sample y c g A a
  via_slope {g A l} : Slipstream c g A l → Crown c 4 (l 0) →
    ∀ v : K → K, Price 0 (v 0) →
      let a := fun t => Wx.here c (l t) (v t)
      Legit y g (c.depth (a 0)) →
      Drift (rate y c g (c.depth (a 0))) (fun t => fraction c (l t) (v t)) →
      Sample y c g A a
  via_edge {g A l} : Slipstream c g A l → Crown c 4 (l 0) →
    ∀ e, High c.fee e → Legit y g (c.depth (l 0, e)) →
      Sample y c g A (fun t => (l t, e))

  -- Motion in unsheared slope arguments
  signature {p : ℝ} : extra y ≤ p →
    ∀ l : K → Launch K, Arc l → c.Pure (l 0) →
    (∀ t ∈ delta, High (2 * c.fee + p) (l t 2 - l 0 2)) →
    ∀ v : K → K, Price 0 (v 0) → Drift p v →
      Drift p (fun t => c.wing.warp.g (l t, v t)) ∧
      Drift p (fun t => c.wing.leg (l t, v t))

/-! ## Input helpers -/

variable (i : Band y.page)

structure Handoff : Prop where
  air {r f A l v} : Native y c i r f → r ≤ 4 →
    Slipstream c (activeGauge y i) A l →
    (∀ t ∈ delta, High (2 * c.fee + 4 * (y.f * i.gap)) (l t 2 - l 0 2)) →
    Drift (4 * (y.f * i.gap)) v →
      Arc (fun t => f (A t) (l t) (v t))
  native {r f} : Native y c i r f → r ≤ 4 →
    UniformZ (2.1 * y.nextDialPrices.δ)
      (fun p : KV 3 × Launch K × K => f p.1 p.2.1 p.2.2)
  stamp {r f} : Stamp y c i r f →
    UniformZ (2.1 * y.nextDialPrices.δ) (Function.uncurry f)
  day_native {T B} : Day y T B → ∀ {r f A l}, Native y c i r f → r ≤ 4 →
    Slipstream c (dayGauge y T B) A l →
    ∀ v : K → K, Drift (4 * (y.f * i.gap)) v → Arc (fun t => f (A t) (l t) (v t))
  day_stamp {T B} : Day y T B → ∀ {r f A l}, Stamp y c i r f →
    Slipstream c (dayGauge y T B) A l → Arc (fun t => f (A t) (l t))
  leg {l v r} : Bed y c i r l v → Legit y (activeGauge y i) (depth c l v)

end Wx

open ZoomCalc in
class Travel : Prop where
  spin [Zoom] {c : Geo.Coil} : c.Tuned → Wx.Spin c
  route [Request] [Design] [Forecast] [Zoom] {y c i} :
    Wx.Traction y c i → Wx.Route y c
  handoff [Request] [Design] [Forecast] [Zoom] {y c i} :
    Wx.Traction y c i → Wx.Handoff y c i

namespace Wx.Traction
export Travel (route handoff)
end Wx.Traction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
