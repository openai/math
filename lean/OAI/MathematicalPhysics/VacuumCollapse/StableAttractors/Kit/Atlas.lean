module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Route
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch

/-!
# Nominal kit: internal geometry

Basic properties before passing to residues. `Kit.atlas` (in `AtlasAPI`) produces an `Atlas`:
an ordinary positive `C` controlling this geometry, in the sense that
the internal claims below hold eventually, with margins of order `1/C`
(or a fraction of rim thickness in one place).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

set_option autoImplicit false

open Ep Ray Passage Set
open Cyl hiding radial

variable [Epoch] [Cur]

/-- Interior knot bases. `escape` is in all directions. -/
structure Knot.Local (k : Knot) (C : ℝ) : Prop where
  ok : k.Ok
  region : k.pt ∈ district.region
  inside : gap (station.H .inner) k.pt ≤ -C⁻¹
  axis : C⁻¹ ≤ dist k.pt (station.orbit.ray k.t)
  fir (x : X 4) : x ∈ readPatch → C⁻¹ ≤ dist k.pt x
  escape {z : Phase 3} : freq z = 1 → z.1 = X.tail k.pt →
    Exits station.wide k.t z ∧ endTime station.wide k.t z ≤ k.t + design.B

namespace Cast

/-- Work-level exit. The field `work_iff` refers to all times,
using the global station extension. -/
structure Exit (c : Cast) (a C : ℝ) : Prop where
  radial_eq : radial (c.pt (c.stop a)) = a * rimDelta
  work_iff (t : ℝ) : c.pt t ∈ work a ↔ t ≤ c.stop a
  start : c.u + C⁻¹ ≤ c.stop a
  finish : c.stop a + C⁻¹ ≤ c.finish
  has (t : ℝ) : t ≤ c.stop a + C⁻¹ →
    (c.Stem → c.u - design.τ / 3 ≤ t) → c.Has t

/-- These casts have short forward runs through the
inner horizon crossing: stems, probes, rulings. (Not needed
for the general fan.) -/
def Quick (c : Cast) : Prop :=
  c.Stem ∨ (∃ a j, c = probe a j) ∨ c.Rule

/-- Inner ray description. The domains matter:
* full line (wide);
* `t ≤ c.finish`: through the overlap;
* `t ≤ c.stop a`: through a work level;
* `c.Has t`: through overlap for rulers; through small gaps for
  other rays, also capping backward extent for stems. -/
structure Flight (c : Cast) (C : ℝ) : Prop where
  ok : c.Ok
  knot : c.knot.Local C
  launch : event c.u c.z = c.knot.pt
  base : c.pt c.u = c.knot.pt
  unit : freq c.z = 1
  has : c.Has c.u
  guide : ¬ c.Rule → ¬ c.Printing → design.Guide c.knot.pt c.z.2
  rule : c.Rule → design.Rule c.knot.pt c.z.2
  brief : c.Quick → Brief station.wide (station.H .inner) design c.u c.z
  run : ¬ c.Printing → Run station.wide (station.H .inner) station.wideZoom design c.u c.z
  exit {a : ℝ} : a ∈ Icc 0.1 100 → c.Exit a C
  past (t : ℝ) : t ≤ c.u → gap (station.H .inner) (c.pt t) ≤ 0
  fir {t : ℝ} : c.Has t → ∀ x ∈ readPatch, C⁻¹ ≤ dist (c.pt t) x
  axis {t : ℝ} : ¬ c.Printing → t ≤ c.finish → c.u - design.τ ≤ t →
    C⁻¹ ≤ dist (c.pt t) (station.orbit.ray t)
  compact {t : ℝ} : ¬ c.Printing → t ≤ c.finish →
    ‖c.sample t‖ ≤ C ∧
    (gap (station.H .inner) (c.pt t) ≤ design.δ / 2 →
      (c.sample t).2 0 ≤ -C⁻¹)
  lip (t s : ℝ) :
    dist (c.pt t) (c.pt s) ≤ C * dist t s ∧ dist (c.dir t) (c.dir s) ≤ C * dist t s

/-- Printed incidence, including a subpower travel buffer past it to exit. -/
structure Arrival (c : Cast) (x : X 4) (C : ℝ) : Prop where
  printing : c.Printing
  axis : x = station.orbit.ray (x 0)
  hit : c.pt (x 0) = x
  short : x 0 - c.u ∈ Icc C⁻¹ (design.τ / 4)
  buffer {a : ℝ} : a ∈ Icc 0.1 100 → x 0 + rimDelta / C ≤ c.stop a
  ink : Ink station.wideZoom design c.u c.z

structure Echo (c : Cast) (j : ℤ) : Prop where
  ok : (c.shift j).Ok
  u : (c.shift j).u = c.u + mark j
  z : (c.shift j).z = c.z
  pose (t) : (c.shift j).pose (t + mark j) = c.pose t
  sample (t) : (c.shift j).sample (t + mark j) = c.sample t
  finish : (c.shift j).finish = c.finish + mark j
  stop {a : ℝ} : a ∈ Icc 0.1 100 → (c.shift j).stop a = c.stop a + mark j
  has (t) : (c.shift j).Has (t + mark j) ↔ c.Has t
  y : ¬ c.Printing → (c.shift j).y = c.y

end Cast

namespace Lens

structure Echo (l : Lens) (j : ℤ) : Prop where
  ok : (l.shift j).Ok
  leg : (l.shift j).leg = l.leg.shift (mark j)
  pt : (l.shift j).pt = l.pt + X.cons (mark j) 0
  entry : (l.shift j).entry = l.entry - mark j
  stop : (l.shift j).stop = l.stop - mark j
  line (t : ℝ) : (l.shift j).line .outer (t - mark j) = l.line .outer t

/-- Ruling trace in one region, with weak timing buffers independently of
any exact choice of the domain in that region. -/
structure Trace (l : Lens) (s : Side) (C : ℝ) : Prop where
  ne (t : ℝ) : (l.line s t).2 ≠ 0
  flow (a t : ℝ) : flow (station.wide s) 0 a t (l.line s a) = l.line s t
  lip (a t : ℝ) : dist (dir (l.line s t)) (dir (l.line s a)) ≤ C * dist t a
  room {t : ℝ} : t ∈ l.lineTimes s →
    len (l.line s t).1 ≤ 0.999 →
    (s = .outer → -(design.δ / 4) ≤ gap (station.H s) (event t (l.line s t))) →
    Icc (t - C⁻¹) (t + C⁻¹) ⊆ l.lineTimes s

/-- Ruler timing conventions:
* inner launch at `l.t`, finish at overlap end;
* outer entry at overlap start, stop at a negative horizon gap. -/
structure Placed (l : Lens) (C : ℝ) : Prop where
  ok : l.Ok
  leg : l.leg.Short stationI district maxSpan
  remaining : 0 < l.remaining
  sep {θ : ℝ} : θ ∈ Icc 0 1 →
    C⁻¹ ≤ dist l.z.2 (Cast.fan l θ).z.2
  trace (s : Side) : l.Trace s C
  aimed : ∃ t', l.stop ≤ t' ∧
    Aimed cfg.count station.wide station.H station.wideZoom design l.t l.z t'
  after : l.entry < l.stop
  gap : gapOut station.wide station.H l.t l.z l.stop = -(design.δ / 2)
  annulus {t : ℝ} : t ≤ l.finish →
    0.1 * rimDelta ≤ radial (event t (l.line .inner t)) → l.t < t

end Lens

/-- A short edge joining two knots; following either
of the two casts gives this edge. -/
structure Link.Join (r : Link) (C : ℝ) : Prop where
  ok : r.Ok
  left : r.left.Ok
  right : r.right.Ok
  src : r.left.knot = r.src
  dst : r.right.knot = r.dst
  start : dir r.start = r.left.z
  stop : dir r.stop = r.right.z
  step : r.dst.t - r.src.t ∈ Icc C⁻¹ (design.τ / 4)
  join : flow stationI 0 r.src.t r.dst.t r.start = r.stop
  has {t : ℝ} : t ∈ Icc r.src.t r.dst.t → r.left.Has t ∧ r.right.Has t

/-- Internal properties with ordinary bound C. -/
structure Atlas (C : ℝ) : Prop where
  pos : 0 < C
  span : maxSpan = design.τ / 100
  board : Ep.board.WF
  knot {k : Knot} : k.Ok → k.Local C
  knot_echo {k : Knot} : k.Ok → ∀ j : ℤ, (k.shift j).pt = k.pt + X.cons (mark j) 0
  lens {l : Lens} : l.Ok → l.Placed C
  lens_echo {l : Lens} : l.Ok → ∀ j : ℤ, l.Echo j
  flight {c : Cast} : c.Ok → c.Flight C
  echo {c : Cast} : c.Ok → ∀ j : ℤ, c.Echo j
  arrival {p : Port} {late : Bool} : Ep.board.Prints p late → ∀ i,
    (Cast.stem p i).Arrival (nominal (.print late) i) C
  link {r : Link} : r.Ok → r.Join C
  track {p : Port} {i : ℤ} {c : Cast} {t : ℝ} :
    OnTrack p i c t → c.Ok ∧ c.Has t ∧ |t - c.u| ≤ design.τ / 3

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
