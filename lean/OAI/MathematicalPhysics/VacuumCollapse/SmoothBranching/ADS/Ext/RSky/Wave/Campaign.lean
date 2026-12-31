module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths

/-!
# The high optical task in a generation

Here is common vocabulary for pricing the normalizations:
inclination intervals, jet and Hessian conditions in a current gauge,
release credentials, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Request] [Design] [Forecast] [Zoom]

/-- High normalization parameters: legacy setting; current and next
year; selected limiting inclination. -/
structure Wave where
  p : Harbor.Port
  y : Slip
  z : Slip
  peak : K

namespace Wave
variable (a : Wave)

/-! ## Fees and prices -/

/-- Current aperture width. -/
abbrev δ : K := a.y.width.wide
abbrev δ' : K := a.z.width.wide
abbrev D (c : K) : K := a.peak - c

/-- Basic width fee ladder within `x * c 99.95` to `x * c 99.99`. -/
abbrev w (j : ℚ) : ℝ := a.y.x * c (99.95 + 0.0001*j)

/-- Large-edit budget (we keep this scale no matter how small a
fraction of it the current task requires). -/
abbrev E : ℝ := a.y.f * a.y.page.v 234.8

/-- Current freshness budget. -/
abbrev N : ℝ := a.y.x * c 130

/-! ## Bands

We always thicken the endpoints at a small fee to avoid erosion. -/

abbrev mist : ℝ := a.y.x * c 90

def pad (D : Set K) : Set K :=
  {x | ∃ u ∈ D, x ∈ disc a.mist u}

/-- Core of required normalization. -/
def core : Set K := a.pad (Icc (0.094 - a.y.X⁻¹) (0.2409 + a.y.X⁻¹))

/-- Where we additionally ask axial gauge in the core. -/
def axis : Set K := a.pad (Iic (0.105 + a.y.X⁻¹))

/-- Fresh solve. -/
def ridge : Set K := a.pad {c | |a.D c| ≤ 53 * a.δ}

/-- Forced solve. -/
def force : Set K := a.core ∩ a.pad {c | 52.1 * a.δ ≤ a.D c}

variable [Block]

/-- A power of the base scale. -/
abbrev d (q : ℚ) : K := a.p.pow (s q)

/-- A tube in which we buy graph regularity. -/
def tube : Set (Cylinder K) :=
  {z | ∃ x : Cylinder K, x.1.c ∈ Icc 0.093 0.24099 ∧ Cart.size x.2 ≤ a.d 520 ∧
    z ∈ disc a.mist x}

/-! ## Clock and symmetries -/

variable [Bell] [AlmanacTables]

def short : Prop := a.y.age.val ≤ 20

/-- Legacy period. -/
def τ : K := if a.y.age.val ≤ 20 then a.p.step else a.p.period

/-- Time shift from passive phase. -/
def shift (v : K) : K := if a.y.age = 0 then v / a.p.slow else 0

abbrev clock (x : Label K) := x.t + a.shift x.v

def note (b : Harbor.Lens K) : Note := fun x => b.freq (a.clock x,x.c)

def tune [Harbor.Legacy] : Note := a.note a.p.lens

/-- Regular deck and clock periods of this generation. -/
structure Loop (h : Label K) : Prop where
  c : h.c = 0
  θ : IntK (h.θ / (2 * K.pi))
  ψ : IntK (h.ψ / (2 * K.pi))
  round : Round a.y.time.inherited a.y.time.slow h.v h.t

/-- Legacy periods for this generation. -/
structure Turn (h : Label K) : Prop where
  c : h.c = 0
  θ : IntK (h.θ / (2 * K.pi))
  ψ : IntK (h.ψ / (2 * K.pi))
  v : h.v = 0
  t : IntK (h.t / a.τ)

/-! ## Calendar credentials -/

open Stage Desk

/-- Calendar slips behind these parameters. -/
def Fits : Prop :=
  Forecast.Ready ∧
  ∃ (_ : Desk) (_ : Compact) (_ : Calendar) (i : ℤ),
    Calendar.lane = .main ∧ Calendar.Run i ∧
    a.p = ⟨Calendar.world, Calendar.dw⟩ ∧
    a.y = Calendar.slip i ∧ a.z = Calendar.slip (i+1)

structure Valid [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] : Prop where
  fits : a.Fits
  peak : |a.peak - 0.24| ≤ a.d 292
  safe : a.p.Safe
  optic : a.p.OpticSafe

/-! ## Books and releases -/

def low (C : Gauge) (r : Note) (slack : K) (x : Label K) : Prop :=
  ∀ j ≤ 2, ∀ v, Cart.size v ≤ 1 →
    Cart.size (iterZ j C x v, iterZ j r x v) ≤ a.d 640 - slack

/-- Gauge and frequency correction at fee `w`. -/
structure Clear (C : Gauge) (r : Note) (w : ℝ) (slack : K) : Prop where
  paid : Paid w (slab a.core) C
  rent : Paid w (slab a.core) r
  low : ∀ x ∈ slab a.core, a.low C r slack x
  toric : ∀ x ∈ slab a.core, r.toric x
  loop : ∀ x ∈ slab a.core, ∀ h, a.Loop h → C (x+h) = C x ∧ r (x+h) = r x
  axis : ∀ x ∈ slab a.core, x.c ∈ a.axis → ∀ ψ, C (x.atAng x.θ ψ) = C x

def tame (g : Graph) (slack : K) (x : Label K) : Prop :=
  Cart.size (g.hess x - NM.diag) ≤ 1e-12 - slack

variable [Harbor.Legacy]

/-- A book: mixed normalization for a graph. This form includes
low, width, price and symmetry tests, but not geometric markings. -/
structure Book (g : Graph) (C : Gauge) (r : Note)
    (w e : ℝ) (slack : K) : Prop extends a.Clear C r w slack where
  jet : ∀ x ∈ slab a.core, Price e ((C.push g).jet x - (a.tune x + r x,0))
  tame : ∀ x ∈ slab a.core, tame (C.push g) slack x
  fresh : ∀ x ∈ slab a.ridge, Price a.N (C x,r x)
  anchor : ∀ x ∈ slab a.ridge, Price e (C.a x.anchor)

/-- Release invoice from the simultaneous normalization.
The free value defect `h` will be deposited as a change of graph;
we keep track of its support relative to an eligibility patch. -/
structure Release (patch : Note) (g : Graph) (C : Gauge) (r h : Note) : Prop
    extends a.Clear C r (a.w 240) (0.5 * a.y.X⁻¹) where
  jet : ∀ x ∈ slab a.core, (C.push g).jet x = (a.tune x + r x + h x,0)
  tame : ∀ x ∈ slab a.core, tame (C.push g) (0.5 * a.y.X⁻¹) x
  top : ∀ x ∈ slab a.core, a.D x.c ≤ -(0.001 * a.δ) → C x = 0 ∧ r x = 0
  freshness : ∀ x ∈ slab a.core, |a.D x.c| ≤ 0.001 * a.δ →
    Price (a.y.f * c 132) (C x,r x) ∧ C.anchored x
  fee : Paid (a.w 240) (slab a.core) h
  h_loop : ∀ x ∈ slab a.core, ∀ k, a.Loop k → h (x+k) = h x
  h_axis : ∀ x ∈ slab a.core, x.c ∈ a.axis → ∀ ψ, h (x.atAng x.θ ψ) = h x
  cost : ∀ x ∈ slab a.core, Price (a.E/1e5) (h x)
  eligible : ∀ x ∈ slab a.core, h x ≠ 0 → x.c ∈ a.force ∧
    ∃ θ ψ, patch (x.atAng θ ψ) ≠ 0 ∧ Cart.size ((θ,ψ) - x.ang) ≤ a.D x.c * a.d 639

/-- Staying very close on the axis. -/
def ahead (C₀ C : Gauge) : Prop :=
  ∀ x ∈ slab a.core, x.c ∈ a.axis → Price (a.y.x * c 120) (C x - C₀ x)

/-- Graph credentials. -/
structure Offered (g : Graph) : Prop where
  paid : Paid (a.w 10) a.tube g
  price : ∀ z ∈ a.tube, Price (-a.w 10) (g z)
  loop : ∀ z ∈ a.tube, ∀ h, a.Loop h → g (z.1+h,z.2) = g z

/-- Two graphs agree on the tube to high price. -/
def Related (g g₀ : Graph) : Prop :=
  ∀ z ∈ a.tube, Price (0.25 * a.E) (g z - g₀ z)

/-- Axial symmetry on marked source discs. -/
def OnAxis (g : Graph) (C : Gauge) : Prop :=
  ∀ x ∈ slab a.core, x.c ∈ a.axis →
    ∀ z ∈ disc (a.w 15) (C.source (x,0)), ∀ ψ,
      g (z.1.atAng z.1.θ ψ,z.2) = g z

/-- Stronger initial symmetry. -/
def LitAxis (g : Graph) : Prop :=
  ∀ z ∈ a.tube, z.1.c ≤ 0.106 → ∀ ψ,
    g (z.1.atAng z.1.θ ψ,z.2) = g z

/-- A good free jet at a label. -/
def Free (g : Graph) (x : Label K) : Prop :=
  Price (a.y.x * c 134) (g.jet x - (a.tune x,0)) ∧
    Cart.size (g.hess x - NM.diag) ≤ 1e-13

/-- Stationary initial graph offer. -/
structure Station (g : Graph) : Prop extends a.Offered g where
  fixed : ∀ z ∈ a.tube, ∀ h : Label K, h.c = 0 → h.θ = 0 → g (z.1+h,z.2) = g z
  jet : ∀ x ∈ slab a.core, a.Free g x

/-- Freshness on and beyond the ridge. -/
structure Fresh (g : Graph) : Prop where
  jet : ∀ x ∈ slab a.core, a.D x.c ≤ 53.1 * a.δ → a.Free g x
  tiny : ∀ x ∈ slab a.core, |a.D x.c| ≤ 0.001 * a.δ →
    Price (a.y.f * c 134) (g.jet x - (a.tune x,0))
  pure : ∀ x ∈ slab a.core, a.D x.c ≤ -(0.001 * a.δ) → g.toric a.tune x

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
