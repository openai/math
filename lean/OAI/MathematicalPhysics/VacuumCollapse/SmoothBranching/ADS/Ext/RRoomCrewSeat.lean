module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Pavilion

/-!
# Access to an effective field operator for the compact preparatory solves

We describe what's needed of the wave solver when **calling** the effective
Einstein operator in the stationary and sweep solves. Compare ADS
`rell` (averaged equations with wave load) and `rattach` (renewal).

In particular:

* A call need not choose canonical representatives relative to *prices*,
  and the targeted accuracy can change. But the call we use during
  correction must attain the analytic estimates (paying the right width
  and permitting the right probes), **not** just agree up to a price
  with something attaining them.
* For the width estimates the slow phase (when in use) is a spectator in
  the field equations, but alive in the estimates.
* Recovery from divergence, in particular, *is* to a price.
* Calls used in renewal tests need real renderers, without the full
  spectator or differentiation/recovery guarantees. It's important that
  we can actually call a prescribed operator on the real data; it's not
  necessary to characterize its results by equations on the real level.

Specific choices of exponents are for the year system. A whole call uses
specific waves presented by one or two years; `Agency.y` is the driving
year, i.e. the first of two in the latter case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

variable [Request] [Design] [Forecast]

namespace Year

variable (y : Year)

/-- Through this width eligible for calls (regularity). -/
abbrev crewWidth : ℝ := y.x * c 99.98

/-- From this price eligible for calls (agreement to pivot). -/
abbrev crewRadius : ℝ := y.f * y.menu.v 234.1

/-- A crude width allowed on the output. -/
abbrev crewTax : ℝ := y.f * y.menu.v 202

/-- Gain in recovery. -/
abbrev crewWin : ℝ := y.f * y.menu.v 207

/-- Price of the load itself. -/
abbrev crewFund : ℝ := y.f * y.menu.v 234.35

/-- A price ceiling (in particular in global Lipschitz claims). -/
abbrev crewCut : ℝ := y.f * y.menu.v 240.9

end Year

namespace Room.Crew

open Ultra ZoomCalc EE.Spot Radial

/-- An effective Einstein operator. Accepts a metric and returns effective
density, at fixed spectator. This includes the bare term, and we use
contravariant density with the factor two. -/
abbrev Seat (R : Type) := MetricSlice R → MetricSlice R

variable [Zoom]

/-- Families of bare terms. -/
def vacuum (lam : K) (g : Sheet) : Sheet :=
  fun x => ein lam (slice g x.1) x.2

structure Agency where
  y : Year
  lam : K
  /-- Center for eligibility. -/
  pivot : Sheet
  seat : K → Seat K

/-- Basic regularity and size for the inputs. -/
structure Fit (w : ℝ) (g : Sheet) : Prop where
  width : UniformZ w g
  symm : symmetric g
  bound : Price 0 g
  det_neg : ∀ x, (g x).det < 0
  det_price : ∀ x, ExactPrice 0 (g x).det

namespace Agency

variable (a b : Agency)

def eff (g : Sheet) : Sheet := fun x => a.seat x.1 (slice g x.1) x.2

def load (g : Sheet) : Sheet := a.eff g - vacuum a.lam g

/-- Basic eligibility. -/
structure Standing (g : Sheet) : Prop extends Fit a.y.crewWidth g where
  close : Price a.y.crewRadius (g - a.pivot)

/-- Basic properties of the operator. -/
structure OK : Prop where
  lam : Price 0 a.lam
  width {g} : a.Standing g → UniformZ a.y.crewTax (a.eff g)
  symm {g} : a.Standing g → symmetric (a.eff g)
  bound {g} : a.Standing g → Price a.y.crewFund (a.load g)

/-! Additional properties. -/

/-- Wage for premium width and chamber probes. -/
def Feels (u : ℝ) (P : Roger) (u' : ℝ) (Q : Roger) : Prop :=
  ∀ ⦃g⦄, a.Standing g → UniformZ u g → On P g →
    UniformZ u' (a.eff g) ∧ On Q (a.eff g)

/-- Symmetries include spectator action. -/
def Spin (group : Set Turn) : Prop :=
  ∀ ⦃g⦄, a.Standing g → invariant group g → invariant group (a.eff g)

/-- The real renderer succeeds wherever needed. -/
def Seal (v : K) (s : Hy (Seat ℝ)) (D : Set Point) : Prop :=
  ∀ ⦃g⦄, a.Standing g →
    ∀ ⦃r : Hy (MetricSlice ℝ)⦄, ModelsOn (slice g v) r Set.univ →
      ModelsOn (slice (a.eff g) v) (s r) D

/-- Divergence recovery on a disc, through a price. -/
def FreeAt (v : K) (x : Point) (top : ℝ) : Prop :=
  ∀ ⦃g p⦄, a.Standing g →
    (∀ y ∈ disc a.y.B0 x, Price p (a.eff g (v, y))) →
      Price (min top (p + a.y.crewWin)) (divDen (slice g v) (slice (a.eff g) v) x)

def Free (D : Set Spot) (top : ℝ) : Prop :=
  ∀ v x, (v, x) ∈ D → a.FreeAt v x top

/-- Compare loads through a price. -/
def Cross (v v' : K) (U : Set Point) (top gain : ℝ) : Prop :=
  ∀ ⦃g g' p⦄, a.Standing g → b.Standing g' →
    (∀ x ∈ U, Price p (g (v, x) - g' (v', x))) →
      ∀ x ∈ U, Price (min top (p + gain)) (a.load g (v, x) - b.load g' (v', x))

def Match (D : Set Spot) (top gain : ℝ) : Prop :=
  ∀ v, a.Cross b v v {x | (v, x) ∈ D} top gain

/-- Load itself pricey in a region. -/
def Cheap (D : Set Spot) (top : ℝ) : Prop :=
  ∀ ⦃g⦄, a.Standing g → ∀ x ∈ D, Price top (a.load g x)

structure Strong : Prop extends a.OK where
  lip (v) : a.Cross a v v Set.univ a.y.crewCut a.y.crewWin

end Agency

end Room.Crew

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
