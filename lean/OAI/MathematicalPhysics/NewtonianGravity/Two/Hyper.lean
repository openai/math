module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EscapeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Center

/-!
# Hyperbolic end apocenter charts

Paper III §T.1. The reduced orbital labels of an elliptic-hyperbolic
trajectory, consisting of the outer limiting speed and the binary shape
(elements except size and phase). On suitably remote apocenters these
together with a phase (outer distance) label the reduced section.

These labels go between the installations of Paper II and their deployment
in Paper I via Paper III. Here are the labels and the chart conditions.
Absolute longitude, when wanted, is read off using the yaw of the escaping
end relative to the chart frame.

The ellipse must be neither circular nor rectilinear. We also use the chart
to propagate to the mid-flight cut in Paper I §K, so we include remoteness
conditions. The coordinates here are those of the isolated triple of energy
−1/2 and total mass 1.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Triple Final NC

variable {d : ℕ}

/-- Binary limiting Kepler action in an elliptical-hyperbolic end.
The speed parameter is for a triple of energy −1/2. -/
def endAction (s : Split) (m : M) (w : ℝ) : ℝ :=
  s.k m / Real.sqrt (1 + w^2)

namespace OrbitLabel

/-- Spin in units of binary limiting Kepler action. -/
def ratio (s : Split) (p : Param) (o : OrbitLabel d) : ℝ :=
  p.1 / endAction s p.mass o.1

/-- Shape with momentum back in triple units. -/
def unscale (s : Split) (m : M) (o : OrbitLabel d) : Center d :=
  Center.scaleP d (endAction s m o.1) o.2

/-- Ray pair, in triple units. -/
def rays (s : Split) (p : Param) (θ : ℝ) (o : OrbitLabel d) :=
  Geographic.reduced θ p.1 (o.unscale s p.mass)

/-- Regular orbital label in a longitude frame (also assume valid parameters). -/
structure Fit (s : Split) (p : Param) (o : OrbitLabel d) : Prop where
  speed : 0 < o.1
  area : |Center.area d o.2| < o.ratio s p
  nonrect : 0 < ‖(Geographic.stereo o.2).2‖
  noncirc : ‖(Geographic.stereo o.2).2‖ < 1

end OrbitLabel

/-- A local hyperbolic apocenter chart, on an epoch cut. Labels the cut
by reduced orbital data and a phase (outer distance, in the mass metric).
Inverse labels to epoch cut coordinates at each parameter. Also gives
the longitude of the escaping end as a function of the cut coordinates
(in the epoch frame).
-/
structure HyperChart (d : ℕ) where
  cut : EpochCut
  side : Side
  source : Set (Loc d)
  target : Set (Param × HyperLabel d)
  label : Loc d → HyperLabel d
  coord : Param × HyperLabel d → PC d
  yaw : Loc d → ℝ
  open_source : IsOpen source
  open_target : IsOpen target
  to_target {x} (hx : x ∈ source) : (x.1, label x) ∈ target
  to_source {y} (hy : y ∈ target) : (y.1, coord y) ∈ source
  left {x} (hx : x ∈ source) : coord (x.1, label x) = x.2
  right {y} (hy : y ∈ target) : label (y.1, coord y) = y.2
  nc_label {x} (hx : x ∈ source) : NCAt label x
  nc_coord {y} (hy : y ∈ target) : NCAt coord y
  nc_yaw {x} (hx : x ∈ source) : NCAt yaw x
  at_cut {x} (hx : x ∈ source) : cut.At x
  fit {x} (hx : x ∈ source) : (label x).1.Fit cut.split x.1
  escape {x} (hx : x ∈ source) :
    Escape cut.split x.1.mass (-1 / 2) (cut.station x) side
      (label x).1.1 ((label x).1.rays cut.split x.1 (yaw x))
  phase {x} (hx : x ∈ source) :
    (label x).2 = ‖(cut.pt (-1 / 2, x)).1.1‖

/-- A remote state with positive outer escaping radial velocity and
binary size, angular momenta and velocities in a good range. To be used
on apocenters. The `rad` condition guarantees Kepler apocenter transversality. -/
structure EndRange (s : Split) (m : M) (side : Side)
    (K R : ℝ) (z : Pt d) : Prop where
  radius : R < ‖z.1.1‖
  positive : 0 < ‖z.1.1‖
  radial : 1 / K < side.time (outerRad z).2
  binary_lo : 1 / K < ‖z.1.2‖
  binary_hi : ‖z.1.2‖ < K
  vx : ‖z.2.1‖ < K
  vy : ‖z.2.2‖ < K
  outer : ‖wedge z.1.1 z.2.1‖ < K
  inner : 1 / K < ‖wedge z.1.2 z.2.2‖
  rad : ‖z.1.2‖ * ‖z.2.2‖^2 < s.k m - 1 / K

/-- The charts can be requested remote enough as a function of their bounds. -/
def HyperChart.Far (C : HyperChart d) (rule : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 1 < K ∧ ∀ x ∈ C.source,
    EndRange C.cut.split x.1.mass C.side K (rule K) (C.cut.pt (-1 / 2, x))

/-! Empty defaults for total choices. -/

instance : Inhabited EpochCut := ⟨⟨.A, 0, 1⟩⟩

instance : Inhabited (HyperChart d) := ⟨{
  cut := default
  side := .future
  source := ∅
  target := ∅
  label := fun _ => 0
  coord := fun _ => 0
  yaw := fun _ => 0
  open_source := isOpen_empty
  open_target := isOpen_empty
  to_target h := False.elim h
  to_source h := False.elim h
  left h := False.elim h
  right h := False.elim h
  nc_label h := False.elim h
  nc_coord h := False.elim h
  nc_yaw h := False.elim h
  at_cut h := False.elim h
  fit h := False.elim h
  escape h := False.elim h
  phase h := False.elim h
}⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two
