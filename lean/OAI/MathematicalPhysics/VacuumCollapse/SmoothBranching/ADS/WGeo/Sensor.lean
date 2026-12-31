module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore

/-!
# The cone sensor: mapping properties

ADS return observation and radial echo lemma. We deal here with the
exact graphs in K. See `Glass` for their normalization. In particular
the *cuts* (arrival times at the wall) are neutral; the legs of the
graphs themselves need not be. To control their localization along
the way we use `Cool`, the channel condition also used in the
high-frequency construction.

The speed and the metric here are in actual spacetime normalization,
not the rescaling useful for station mechanics. For the Echo solver
case the input to the sensor is always the **regular** filling (in
particular, never a filling with an inner hole!). For simplicity we
use solver conventions on all inputs here; some of the hypotheses,
such as wall gauge and deck properties, aren't needed just for
computing the sensor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open Echo.Rays (Dir)

variable [Request] [Design] [Block] [Loom]

namespace Sensor

abbrev size : ℝ := (s 600 : ℝ)/2 - c 153

/-- Input to the sensor. At ordinary tier and with primary mark 0,
in a cold configuration. -/
structure Chord (P : Echo.Plan) (k : ℝ) (σ : Speed) (g : LabTen) : Prop where
  valid : P.Valid k
  upper : k ≤ c 130
  cold : P.heat = none
  ordinary : P.ext = false
  center : P.g.q 0 = 0
  present : P.g.u 0 ≠ 0
  speed : Price size σ
  metric : P.Metric k σ size g

/-- Good inputs, without specifying palettes. -/
def Good (σ : Speed) (g : LabTen) : Prop :=
  ∃ P k, Chord P k σ g

/-- Through-band neighborhood. -/
def tube : Set K := kThick (c 160) Glass.band

/-- Properties of the two graphs shared also after splicing. -/
structure Nice (P : Echo.Plan) (G : Glass) : Prop extends G.Close where
  cool (d) : Screen.Channel.Cool P d (c 160) (G.face d)
  even (d θ χ n) : χ ∈ tube → G.face d θ χ (-n) = G.face d θ χ n
  cut (d) : RegularZ P.p (G.cut d) Set.univ
  cut_even (d n) : G.cut d (-n) = G.cut d n

/-- Imperfect eikonal bounds used after splicing. -/
structure Mended (P : Echo.Plan) (ν : Phase) (g : LabTen) (G : Glass) : Prop
    extends Nice P G where
  residual (d θ χ n) : χ ∈ Glass.band → χ ≠ 0 →
    Price (10 * (s 800 : ℝ)) (G.residual ν g d θ χ n)
  exact_near (d θ χ n) : χ ∈ Set.Ioo 0 1 → G.residual ν g d θ χ n = 0

/-- Comparison with a second glass. -/
structure Near (w : ℝ) (G G' : Glass) : Prop where
  vertex : Price w (G.vertex - G'.vertex)
  cut (d n) : Price w (G.cut d n - G'.cut d n)
  face (d θ χ n) : χ ∈ tube → Price w (G.face d θ χ n - G'.face d θ χ n)

/-- Joint lifting for a family. -/
structure Joint {X R : Type} [Reps X R] (G : X → Glass) (U : Set X) : Prop where
  vertex : LiftsOn (fun x => (G x).vertex) U
  cut (d) : LiftsOn (fun p => (G p.1).cut d p.2) (U ×ˢ Set.univ)
  face (d) : LiftsOn (fun p => (G p.1).face d p.2.1 p.2.2.1 p.2.2.2)
    (U ×ˢ Set.univ ×ˢ tube ×ˢ Set.univ)

/-- A family of metric inputs moving along arcs, in possibly moving
coordinates (`f` on both null coordinates). Need not be jointly
liftable; in particular the analytic path can use entirely separate
choices of palettes. -/
structure Move (σ : K → Speed) (g : K → LabTen) (f : K → K → K) : Prop where
  good (z) (hz : z ∈ delta) : Good (σ z) (g z)
  slide : Box.StepArc f
  center (z) (hz : z ∈ delta) : f z 0 = 0
  speed : Arc σ
  arc (θ x) (hx : x ∈ kTube) : Arc (fun z => g z θ (Box.turnT (f z) x))

/-- Infinitesimal pull by a rotation; ordinary Lie derivative
of a compact lab metric. Since rotation doesn't change time,
this also works for stamp variations. -/
def axle (b : KV 3) (g : LabTen) : LabTen :=
  fun θ => Ext.EE.Spot.lieCov (fun x => ktx 0 (cross3 b (space x))) (g θ)

theorem Chord.good {P : Echo.Plan} {k : ℝ} {σ : Speed} {g : LabTen}
    (h : Chord P k σ g) : Good σ g := ⟨P, k, h⟩

end Sensor

open Sensor

/-- Mapping properties of the exact cone graphs in K. -/
class SensorTheory : Prop where
  /-- Successful normalization and eikonal solution. -/
  adjusted {σ : Speed} {g : LabTen} :
    Good σ g → (glass σ.ν g).Adjusted σ.ν g
  nice {P : Echo.Plan} {k : ℝ} {σ : Speed} {g : LabTen} :
    Chord P k σ g → Nice P (glass σ.ν g)
  /-- Splicing to a fixed cut with very small change. -/
  mended {P : Echo.Plan} {k : ℝ} {σ : Speed} {g : LabTen} {t : KS2 → K} :
    Chord P k σ g → Lifts t → (∀ n, Hol t (kBall P.p n)) →
    (∀ n, t (-n) = t n) →
    (∀ d n, Price (20 * (s 800 : ℝ)) ((glass σ.ν g).cut d n - t n)) →
    Mended P σ.ν g (splice (glass σ.ν g) t)

  /-- If a stamp matches, so do both graphs along that stamp. -/
  orb {σ σ' : Speed} {g g' : LabTen} {θ θ' : Phase} :
    Good σ g → Good σ' g' →
    (∀ x, x ∈ kTube → stamp σ.ν g θ x = stamp σ'.ν g' θ' x) →
    (glass σ.ν g).vertex = (glass σ'.ν g').vertex ∧
    (glass σ.ν g).cut = (glass σ'.ν g').cut ∧
    ∀ d χ n, χ ∈ tube →
      (glass σ.ν g).face d θ χ n = (glass σ'.ν g').face d θ' χ n

  lip {σ σ' : Speed} {g g' : LabTen} {w : ℝ} :
    Good σ g → Good σ' g' →
    Price w (σ - σ') → PriceT w (g - g') →
    Near (w - c 160) (glass σ.ν g) (glass σ'.ν g')

  joint {X R : Type} [Reps X R] {σ : X → Speed} {g : X → LabTen} {U : Set X} :
    (∀ x ∈ U, Good (σ x) (g x)) →
    LiftsOn σ U → JointT g U kTube →
    Joint (fun x => glass (σ x).ν (g x)) U

  /-- Cuts move analytically along arcs in moving coordinates. -/
  arc_cut {σ : K → Speed} {g : K → LabTen} {f : K → K → K} :
    Move σ g f → ∀ d n, Arc (fun z => (glass (σ z).ν (g z)).cut d n)
  /-- Arc motion of the whole graphs (fixed coordinates). -/
  arc_face {σ : K → Speed} {g : K → LabTen} :
    (∀ z ∈ delta, Good (σ z) (g z)) → Arc σ →
    (∀ θ x, x ∈ kTube → Arc (fun z => g z θ x)) →
    ∀ d θ χ n, χ ∈ tube → Arc (fun z => (glass (σ z).ν (g z)).face d θ χ n)

  /-- Infinitesimal gauge principle for the sensor.

If the infinitesimal change of the metric is rotation plus a
coordinate change by a vector field Y preserving the center
line and vanishing on the wall, the change seen on the sensor
is simply rotation. -/
  gauge {σ : Speed} {g : K → LabTen}
      (Y : TField (KV 4)) (b : KV 3) :
    (∀ z ∈ delta, Good σ (g z)) →
    (∀ θ x, x ∈ kTube → Arc (fun z => g z θ x)) →
    RegularZ (c 159) (Function.uncurry Y) (Set.univ ×ˢ kTube) →
    (∀ θ x, x ∈ kTube → kZ x = 0 → Y θ x = 0) →
    (∀ θ t, space (Y θ (ktx t 0)) = 0) →
    (∀ θ x, x ∈ kTube →
      difZ (fun z => g z θ x) 0 1 =
        shift σ.ν (g 0) Y θ x + axle b (g 0) θ x) →
    ∀ n : KS2, difZ (fun z => sensor σ.ν (g z) n) 0 1 =
      KS2.grad (sensor σ.ν (g 0)) n ⬝ᵥ cross3 b n.val

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
