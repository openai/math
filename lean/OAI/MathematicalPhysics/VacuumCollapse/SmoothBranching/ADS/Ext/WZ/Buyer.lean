module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Coupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KBrokerMute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Porter

/-!
# Single coupons in the staged solver

Vacuum leading coefficient identities (ADS bchirp and breact).
After the hard and mask cuts, subtract the linearization of the
Einstein density applied to the coefficient of the metric. In the
degree of a single, and when isolated through that degree, we get
exactly the coupon formula. After all cuts, we get its slow mean;
the linearization has dropped out.

We use the distinguished polarity for linearity. For a muted pair,
the degree doesn't depend on that choice; so we can also use the
opposite polarity (with the first polarity held fixed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen Crown

/-- Any relation among programs of one polarity. -/
structure Relation [Zoom] (s : Staff) (book : Bool × Fin s.size) (neg : Bool)
    {I : Type} [Fintype I] (c : I → KC) (ink : I → Ink K KC) : Prop where
  sum (j) : s.batch j = book → ∀ e, ∑ i, c i • ink i j e neg = 0
  other : muted book = true → ∀ j, s.batch j = book → ∀ e i i', ink i j e (!neg) = ink i' j e (!neg)

variable [Request] [Design] [Forecast]

section
variable [Zoom] {p : Plan} {σ β ρ : Type}

structure Order {a : Agency p σ β ρ} (u : User a) where
  b : Score.Cases β ρ
  i : p.Leaf
  book : Bool × Fin (i.staff a.m).size
  neg : Bool

namespace Order
variable {a : Agency p σ β ρ} {u : User a} (o : Order u)

abbrev d := singleHead (a.stamps.pen o.i) o.book o.neg

/-- Program supplied for this order. -/
abbrev ink (k : Plays p σ β ρ) := (k o.b).pen o.i

abbrev venue (k : Plays p σ β ρ) := (k o.b).bed 0

variable [Press]

abbrev slip (k : Plays p σ β ρ) (θ : Clocks p.tune.key) : Slip (o.i.staff a.m) where
  k := o.i.key a.m
  snap := a.snap o.i o.b
  Λ := a.Λ
  venue := o.venue k
  solo := o.book.1
  batch := o.book.2
  neg := o.neg
  drum := (a.terrain.leaflet o.i).drum (o.i.menu a.m) o.i.cell
  ink := o.ink k θ
  ct := θ o.i.seat.tile 0

def Linearity {I : Type} [Fintype I] (c : I → KC) (k : I → Plays p σ β ρ)
    (θ : I → Clocks p.tune.key) : Prop :=
  Relation (o.i.staff a.m) o.book o.neg c (fun i => o.ink (k i) (θ i))

variable [Chief] [Finite σ] [Finite ρ]

def reaction (k : Plays p σ β ρ) :=
  (u.score o.b).reaction (u.ink 0 k o.b) (Set.Iio o.i.seat.tile) o.d

def finalE (k : Plays p σ β ρ) := (u.score o.b).e (u.ink 0 k o.b) Set.univ o.d

/-- The single is isolated in this play. -/
structure Isolated (k : Plays p σ β ρ) : Prop where
  use : u.Use k
  bed {m} : m ≤ o.d → m ≠ 0 → (k o.b).bed m = 0
  tone (h j) {m} : m ≤ o.d → (k o.b).tone h j m = 0

def TileOnly (k : Plays p σ β ρ) : Prop :=
  ∀ (θ η : Clocks p.tune.key), θ o.i.seat.tile = η o.i.seat.tile → o.ink k θ = o.ink k η

structure Sold : Prop where
  coupon {k} : o.Isolated k → ∀ θ, ∃ c : Coupon (o.slip k θ),
    c.Good ∧ freeze (o.reaction k) θ = c.vac
  wide {k} : o.Isolated k → ∃ w : ℝ, UniformZ w (o.reaction k)
  final {k} : o.Isolated k → o.finalE k = Clocks.before Set.univ (o.reaction k)
  tile {k} : o.Isolated k → o.TileOnly k →
    o.finalE k = Clocks.mean o.i.seat.tile (o.reaction k)
  untiled {k} : o.Isolated k → o.TileOnly k →
    (a.terrain.soil o.i).tiled = false → o.finalE k = o.reaction k
  linear {I : Type} [Fintype I] {c k θ} (h : ∀ i : I, o.Isolated (k i)) :
    (∀ i j, o.venue (k i) = o.venue (k j)) →
    (∀ i j, θ i o.i.seat.tile = θ j o.i.seat.tile) →
    o.Linearity c k θ → ∑ i, c i • freeze (o.reaction (k i)) (θ i) = 0
  linear_final {I : Type} [Fintype I] {c k} (h : ∀ i : I, o.Isolated (k i)) :
    (∀ i j, o.venue (k i) = o.venue (k j)) →
    (∀ θ, o.Linearity c k (fun _ => θ)) → ∑ i, c i • o.finalE (k i) = 0

end Order
end

variable [Press] [Chief]

class BuyerTheory : Prop where
  sold [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {a : Agency p σ β ρ} {u : User a} (o : Order u) :
    a.Licensed → u.Booking → o.d ∈ a.D → o.Sold

namespace Order
export BuyerTheory (sold)
end Order

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
