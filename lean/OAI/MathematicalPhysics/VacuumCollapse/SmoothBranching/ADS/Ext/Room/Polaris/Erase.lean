module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Pier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT

/-!
# Erasing an effective equation error in the polar slab

This is the renewal at P, cf. ADS `rell`. The leading problem is to
match across the aperture a radial slot (inverse of the second
radial derivative), by setting its **two moments**, modulo
gauge. `Authority` abstracts the effective equation and the two
control powers (through the whole slab in swept angle), including
a preparation of both moments on the very first step.

This solver does not need the layer grammar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

abbrev Field4 := KV 4 → KMat 4 4

structure Weft (P : Pier) (f : Field4) : Prop where
  symm (x) : (f x).IsSymm
  time (x t) : f (AxK.shiftT t x) = f x
  lifts : Lifts f
  arcs : On P.lines.probes (fun z => f z.2)

/-- A collection of rates, geometry and seed data. -/
structure Port where
  P : Pier
  A : ℝ
  spin : ℝ
  G : ℝ
  boost : ℝ
  W : ℝ
  H : ℝ
  cap : ℝ
  a : K
  cosmo : K
  anchor : Field4
  seed : Field4

namespace Port

variable (e : Port)

def bg := KerrK.bl e.a
def gauge (g : Field4) := DeT.w g e.bg - DeT.w e.seed e.bg
def vacuum (g : Field4) := EE.Spot.density e.cosmo (EE.Spot.vol g) g

/-- Fixed geometry and the rate separations used by the solver.
`W` is a crude width on the seed (in all directions) and `anchor`
records that the seed nevertheless has very cheap low derivatives.
`G` is one step's improvement, `boost` the accuracy gain in the two
moment control problem. -/
structure Ready : Prop where
  A_pos : 0 < e.A
  T_room : 1000 * e.A ≤ e.P.T
  G_room : 1e20 * e.P.T ≤ e.G
  boost_room : 1e20 * e.G ≤ e.boost
  spin_room : 1e40 * e.boost ≤ e.spin
  W_room : 1e20 * e.spin ≤ e.W
  H_room : 1e20 * e.W ≤ e.H
  cap_room : e.H ≤ e.cap

  p_lo : ∃ c : ℝ, 0 < c ∧ K.real c ≤ e.P.p
  p_hi : e.P.p ≤ 1e-4
  ep_lo : ∃ c : ℝ, 0 < c ∧ K.real c ≤ e.P.ep
  ep_hi : e.P.ep ≤ 1e-4
  s_pos : 0 < e.P.s
  s_price : ExactPrice e.spin e.P.s
  δ_pos : 0 < e.P.δ
  δ_price : ExactPrice e.A e.P.δ
  hall : e.P.HallOK e.A
  depth : e.P.DepthOK e.A
  line : e.P.LineOK e.A
  a : Price e.spin e.a
  cosmo : Price 0 e.cosmo
  anchor_symm (x) : (e.anchor x).IsSymm
  anchor_time (x t) : e.anchor (AxK.shiftT t x) = e.anchor x
  anchor_lifts : Lifts e.anchor
  anchor_hol {x} : x ∈ e.P.slab → Hol e.anchor (disc 0 x)
  anchor {x} : x ∈ e.P.slab → ∀ y ∈ disc 0 x, Price e.spin (e.anchor y - e.bg y)
  seed : Weft e.P e.seed
  seed_hol (x) : Hol e.seed (disc e.W x)
  seed_gap : Price (100 * e.W) (e.seed - e.anchor)

structure Fit (g : Field4) : Prop extends Weft e.P g where
  hol (x) : Hol g (disc e.W x)
  gap : Price e.H (g - e.seed)
  broad (x) : Hol (g - e.seed) (e.P.box e.spin x)

structure Bridge (g F : Field4) : Prop extends e.Fit g where
  support : Function.support (g - e.seed) ⊆ e.P.behind 0.35
  equation : ∀ x ∈ e.P.hall 16, Price (200 * e.cap) (F x)
  arms : ∀ x ∈ e.P.hall 16, e.P.δ ≤ |e.P.R x - e.P.j| →
    Price (200 * e.cap) (e.gauge g x)

structure Whole (ρ : K) : Prop where
  lo : 0 ≤ ρ
  hi : ρ ≤ 0.27 * e.P.p
  cover (b) : ∀ x ∈ Two.disk ρ, ∀ r ∈ e.P.band,
    e.P.here b 0 x r ∈ e.P.hall 17

/-- Initial error prepared with both moments small.
A term already small on the slab is ignored. -/
structure Prepared (F : Field4) : Prop where
  bound : ∀ x ∈ e.P.hall 17, Price e.H (F x)
  moments : ∃ D : Field4, Lifts D ∧
    (∀ x ∈ e.P.hall 17, Price (e.H + e.boost) (F x - D x)) ∧
    ∀ ρ, e.Whole ρ → ∀ b, ∀ x ∈ Two.disk ρ,
      Price (e.H + e.boost) (e.P.moment b D 0 x) ∧
      Price (e.H + e.boost) (e.P.moment b D 1 x)

structure Joint (p : ℝ) (ρ : K) where
  M : KV 2 → KMat 3 3
  N : KV 2 → KMat 3 3
  total : Two.Stress e.P.T p M
  first : Two.Stress e.P.T p N
  compatible : Two.ApproxTT ρ (p + e.boost) M

def Balanced (p : ℝ) (ρ : K) (M N : KV 2 → KMat 3 3) : Prop :=
  (∀ x ∈ Two.disk ρ, Price (p + e.boost) (M x)) ∧
  ∃ X, ∃ c : KV 2 → K,
    Two.Regular e.P.T (p - e.G / 100) X ∧
    Two.Regular e.P.T (p - e.G / 100) c ∧
    ∀ x ∈ Two.disk ρ,
      Price (p + e.boost) (Two.lower x (N x) - (Two.lieCov X x + c x • Two.gamma x))

structure Response {p : ℝ} {ρ : K} (request : Bool → e.Joint p ρ) (change : Field4) :
    Prop where
  bound : ∀ x ∈ e.P.hall 17, Price (p - e.G / 100) (change x)
  moments (b) : e.Balanced p ρ
    ((request b).M + e.P.moment b change 0)
    ((request b).N + e.P.moment b change 1)

/-- Requirements on the effective equation with powers indexed by `I`. -/
structure Authority {I : Type} (F : I → Field4 → Field4) : Prop where
  start : ∃ i, e.Prepared (F i e.seed)
  reg (i) {g} : e.Fit g → Weft e.P (F i g)
  /-- Recovery, via the contracted Bianchi identity and accuracy assurances. -/
  recovery (i) {g a p} : e.Fit g → 16 ≤ a → a ≤ 17 → p ≤ 225 * e.cap →
    (∀ x ∈ e.P.hall a, Price p (F i g x)) →
    ∀ x ∈ e.P.hall a, Price (p + 1e20 * e.boost) (EE.Spot.divDen g (F i g) x)
  exterior (i) {g c c'} : e.Fit g →
    Function.support (g - e.seed) ⊆ e.P.behind c →
    0.33 ≤ c' → c' < c → 0.35 ≤ c → c ≤ 0.39 →
    ∀ x ∈ e.P.hall 17 ∩ e.P.cold c', Price (300 * e.cap) (F i g x)

  update (i) {g p ρ} : e.Fit g →
    e.H + e.G ≤ p → p ≤ 225 * e.cap → e.Whole ρ →
    ∀ request : Bool → e.Joint p ρ, ∃ i', e.Response request (F i' g - F i g)
  stability (i) {g g' p} : e.Fit g → e.Fit g' → p ≤ 225 * e.cap →
    Price p (g' - g) →
    Price (p + e.G) ((F i g' - e.vacuum g') - (F i g - e.vacuum g))

end Port

class EraseTheory : Prop where
  solve [Zoom] {e : Port} {I : Type} {F : I → Field4 → Field4} :
    e.Ready → e.Authority F → ∃ i g, e.Bridge g (F i g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris
