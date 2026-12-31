module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# Vouchers for quiet-side station calculations

In the glider clearance and junction stages of ADS (`dann`, `demit`),
there are restrictions on angular frequencies considerably sharper
than those required by the general iteration. Important in particular
is a fine bound in **time**, even in the leftovers of calculations.

A `Pass` specifies some periodicities, and also widths, in the glider
chart and the rotating coordinates (`Sky`). We want such properties
after *any* eligible calculation on station data, within an indicated
budget (`Pass.stop`). We communicate this by a `Pass.Voucher`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Zoom]

/-- A pass through a depth zone. The `turn` width applies to time,
longitude and all sky coordinates; `angle`, along the glider;
and `depth` is used for the across-glider coordinate, with an extra
allowance for variation faster than the local depth scale by `tilt`.
As usual a larger exponent means a narrower disc. -/
structure Pass where
  stop : ℕ
  turn : ℝ
  angle : ℝ
  depth : ℝ
  tilt : ℝ
  zone : Set K
  even : Sky → Prop

namespace Pass

variable (P : Pass)

/-- Width exponents in glider coordinates, given local depth exponent `X`. -/
def width (X : ℝ) : Fin 4 → ℝ :=
  ![P.turn, P.turn, max P.depth (X + P.tilt), P.angle]

/-- Sky × glider-coordinate discs. -/
def box (X : ℝ) (ω : Sky) (q : K4) : Set (Sky × K4) :=
  disc P.turn ω ×ˢ ZoomCalc.box (P.width X) q

/-- Test periodicities and widths, within the zone. The depth scale
uses an inner cutoff `a`. -/
def Line (b : Ann K) (a : K) (f : Sky × K4 → KC) : Prop :=
  ∀ (q : K4), b.x (q 2) ∈ P.zone →
    (∀ ω α, P.even α → f (ω + α, b.chart q) = f (ω, b.chart q)) ∧
    ∀ X, ExactPrice X (max (b.x (q 2)) a) →
      ∀ ω, Hol (fun z : Sky × K4 => f (z.1, b.chart z.2)) (P.box X ω q)

/-- Own the wind on a ledger; every eligible calculation passes the test. -/
structure Voucher (b : Ann K) (a : K) (π : Sky → Sky) {s : Studio}
    (w : Wind s) (l : Ledger) : Prop extends Ledger.Owns l w π P.stop where
  line {d : MI Unit} {f} : d.size ≤ P.stop → l d f → P.Line b a (f ())

open Hull in
/-- It suffices to do line tests on hull atoms.
We assume chart regularity in the indicated boxes. -/
theorem line_hull [HullTheory] {b : Ann K} {a : K}
    (chart : ∀ q : K4, b.x (q 2) ∈ P.zone →
      ∀ X, ExactPrice X (max (b.x (q 2)) a) → Hol b.chart (ZoomCalc.box (P.width X) q))
    {β : Type} {f : β → Sky × K4 → KC} {Q} (i : β)
    (h : Hull Q f) (test : ∀ g, Q g → Good g → P.Line b a (g i)) :
    P.Line b a (f i) := by
  intro q hq
  constructor
  · intro ω α ha
    exact (h.elim (stable_eqAt i (ω+α,b.chart q) i (ω,b.chart q))
      fun g hg gg => ⟨gg,(test g hg gg q hq).1 _ _ ha⟩).2
  · intro X hx ω c hc hcd
    have arc : Arc (fun t => ((c t).1, b.chart (c t).2)) :=
      ⟨hc.1, chart q hq X hx (g := fun t => (c t).2) hc.2 (fun _ ht => (hcd ht).2)⟩
    exact (h.elim (stable_arc i arc) fun g hg gg =>
      ⟨gg,(test g hg gg q hq).2 X hx ω hc hcd⟩).2

variable [Request] [Design] [Forecast]

/-- Boarding the junction. Use with rotations and spectator (`π = id`).
Periodicity: axial, and time at frequency `c`, twisted by a slow
frequency `μ`. -/
def board (p : J.Params) (a c μ : K) : Pass :=
  ⟨p.m.v 241.40, p.fy p.b', p.fy p.b', p.fy (p.β + 0.09 * p.w), p.fy ((p.v 240)⁻¹),
    Set.Icc (-0.001 * a) (mon (p.fy (0.32 * p.w))),
    fun α => Round c μ (α 2) (α 0)⟩

/-- Leaving the junction. Use after freezing the spectator (`π = still`).
Takes an additional depth threshold `e`. -/
def leave (p : J.Params) (a e : K) : Pass :=
  ⟨p.m.v 241.30, p.fy (10 * p.b'), p.fy (p.β + 0.02 * p.w), p.fy (p.β + 0.10 * p.w),
    p.fy (1.5 / p.v 240),
    Set.Icc (-0.0009 * a) (4 * e),
    fun α => α 0 = 0 ∧ α 2 = 0⟩

end Pass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
