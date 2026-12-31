module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Reel
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Spool
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Exterior
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Statement


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Filter Set FiberEquations
open scoped Matrix Topology

variable [Scale]

/-!
## Reading at pins

For the physical folded layer, we use a single vertical label in
the wide band. `Spot` is the coordinate for the unrolled chart (see
`PhysicalLayer`); this includes a stress parameter. For reading a reel at a
specific pin, the point is converted back to local coordinates (`probe`).
Also vector components stored in cells can be read in the wide chart.
-/

/-- A point `((t, σ), x)` (stress `σ`) in chart variables
(meridian, angle, wide label). -/
abbrev Spot := PhysicalLayer.Spot

/-- Project onto base coordinates. -/
def node (s : Spot) : Node := .ofVec s.1.1 s.2

/-- Zoom in vertically: at a pin, recover local coordinates from the wide label. -/
def probe (p : StripGridPoint) (s : Spot) : Site := ((node s, p.y), p.localQ (s.2 2))

/-- Make vectors wide. -/
def stretch (i : Strip) (v : AsymptoticVector3) :
    AsymptoticVector3 := InteriorSeam.stretch (InteriorSeam.pitch i) v

namespace Patch

variable (f : Patch 𝓡)

/-- Drift, now with last component for the wide label. -/
def v (i : Strip) : AsymptoticVector3 := stretch i f.drift

/-- Likewise, the tie field. -/
def w (i : Strip) : AsymptoticVector3 := stretch i f.tie

end Patch

/-- String-force mask in the wide label. -/
def root [Skyline] : 𝓡 → 𝓡 := unroll fun p => Skyline.thread p.block p.strip
/-- Cutoff mask in the wide label. -/
def cut [Skyline] : 𝓡 → 𝓡 := unroll fun p => Skyline.hem p.block p.strip

namespace Reel

variable (f : Reel)

/-- Reading at a pin. Cell velocity components still local. -/
def patch (p : StripGridPoint) (s : Spot) : Patch 𝓡 :=
  (f s.1.2).cell p.block p.strip (probe p s)

/-- Unrolled height: can be defined even before ensuring seam agreement,
by just choosing a pin over each label. -/
def height (s : Spot) : 𝓡 := (f.patch (readPin (s.2 2)) s).h

/-- Reading a position at a pin. -/
def place (F : Frame) (p : StripGridPoint) (s : Spot) : AsymptoticVector3 :=
  F.place (node s) (f.patch p s).h

/-!
## The displayed layer

A `Trial` obtained by unrolling has specified values read at pins.
These relations include actual germ agreement. Thus derivatives may
also be read in a cell picture, even on a seam.

We include height, determinant and an integral formula for it.
-/

/-- Equality to cell values at a pin. -/
structure AtPin (F : Frame) (T : PhysicalLayer.Trial) (p : StripGridPoint) (s : Spot) : Prop where
  height : f.height s = (f.patch p s).h
  Y : T.Y s = f.place F p s
  J : T.J s = -(f.patch p s).film.m
  v : T.v s = (f.patch p s).v p.strip
  V : Trip.cyl (node s).a (T.V s) = (f.patch p s).vel
  w : T.w s = (f.patch p s).w p.strip
  pressure : T.p s = (f.patch p s).film.p

variable [Skyline] [Params]

/-- Operational output at the film. -/
structure Displays (F : Frame) (I : Set 𝓡) (k : 𝓡 → 𝓡) (T : PhysicalLayer.Trial) : Prop where
  base : T.base = ChamberSolution.base I
  levels : T.levels = wide.dom
  top : T.top = wide.hi
  period : T.period = F.per
  coeff : T.coeff = fun p => k p.2
  a : T.a = root
  cut : T.cut = ChamberSolution.cut
  pin {p : StripGridPoint} {s} : s ∈ T.full → p.Covers (s.2 2) →
    ∀ᶠ z in 𝓝 s, f.AtPin F T p z
  incident {s} : s ∈ T.world → T.H s = (f.inc s).2
  neg : ∀ s ∈ T.full, T.J s < 0
  /-- Integrate the negative Jacobian: result is outer minus inner
  value of an area coordinate. `A` can be any primitive of the volume
  Jacobian of `F` at the given node, as a function of height. -/
  integral {σ} {n : Node} : (n.t, σ) ∈ T.base →
    ∀ A : 𝓡 → 𝓡, Regular A → (∀ h, dirDerivWithin univ 1 A h = F.jac n h) →
      intervalIntegral 0 T.top (fun q => -T.J ((n.t, σ), n.atHeight q)) =
        A ((f σ).rim .outer n).h - A ((f σ).rim .inner n).h

end Reel

variable [par : Params]

/-- Cost allowance for physical readout. -/
abbrev tagCost : ℝ := Real.exp (par.B 256)

/-- What we keep of the trial (apart from its equations) for readout. -/
structure Reel.Reach [Skyline] (f : Reel) (F : Frame) (C : Gap.Collar) (ext : Gap.Water)
    (I : Set 𝓡) (R : 𝓡 → ℝ) (k : 𝓡 → 𝓡) (T : PhysicalLayer.Trial) : Prop
    extends f.Displays F I k T where
  inlay : ∃ vac, Gap.Inlay T C f.height (ext, f.branch) vac f.inc
  tag : ∀ a ∈ T.base, PhysicalLayer.SceneTag tagCost (max 1 (R a.1))⁻¹ T a
  duct : ∀ σ ∈ disk, wide.Duct I (fun s => T.v ((s.1, σ), s.2))
  ferries : ∀ σ ∈ disk, wide.Ferries I (fun t x => T.v ((t, σ), x)) tagCost

/-!
## Input for unrolling

One era of movie data with frame, collar geometry and a launch
set (in practice, interval). There we ask for axisymmetry without swirl,
angular ties, and launch matches in collars.
-/

open InteriorSeam
open PhysicalLayer (ax)

/-- Readings at one pin. -/
def studio (K : Set 𝓡) (p : StripGridPoint) : Set Spot :=
  base K ×ˢ {x | x 2 ∈ ribbon p}

/-- Launch symmetry and seam conditions. -/
structure Reel.Roll (f : Reel) (K : Set 𝓡) : Prop where
  tie (p) {s} : s ∈ studio K p → (f.patch p s).w p.strip = asymptoticUnitVec 1
  angle (p) {s} : s ∈ studio K p → (f.patch p s).vel.a = 0
  spin (p) {s} (a : 𝓡) : s ∈ studio K p →
    Patch.head (f.patch p (s + a • ax 1)) = Patch.head (f.patch p s)
  seams {p p'} {s : Spot} : p.Adj p' → s.1 ∈ base K →
    ‖s.2 2 - p'.offset‖ ≤ wide.margin →
    Patch.head (f.patch p s) = Patch.head (f.patch p' s)

/-- Data for an era. Essential times are `I`, launch set `K`, start time `start`.
`F` is the reference frame for the reel `f`, `C` the corresponding
collar for vacuum placement (`ext` exterior vacuum); `R`, `k` and
`cost` as in `Reel.Prints`. -/
structure Yarn where
  I : Set 𝓡
  run : Run I
  start : 𝓡
  start_mem : start ∈ I
  f : Reel
  F : Frame
  C : Gap.Collar
  ext : Gap.Water
  R : 𝓡 → ℝ
  k : 𝓡 → 𝓡
  K : Set 𝓡
  cost : ℝ

namespace Yarn

variable (y : Yarn)

abbrev room (p) := studio y.I p

/-- Input conditions for unrolling. -/
structure Good [Skyline] : Prop where
  bounded : ∀ t ∈ y.I, ‖t‖ ≤ Real.exp (par.B 242)
  -- Interior
  print : y.f.Prints y.F y.R y.I y.k y.cost
  cost : y.cost ≤ Real.exp (par.B 242)
  regular_k : Regular y.k
  zero : y.k 0 = 0
  dense : ∀ σ ∈ disk, (y.f σ).Dense y.I (Real.exp (par.B 242))
  -- Launch
  sub : y.K ⊆ y.I
  start : y.start ∈ y.K
  roll : y.f.Roll y.K
  -- Geometry
  valid : y.C.Valid
  base : y.C.base = ChamberSolution.base y.I
  period : y.F.per = y.C.per
  reg : Regular y.F.wall
  wall (x) : JetBound {d | ‖d‖ ≤ Real.exp (-par.B 240)} y.F.wall x fare
  place (s : Spot) (h) : y.F.place (node s) h = y.C.chart (setQ s h)
  jac {s h} : setQ s h ∈ y.C.tube → 0 < y.F.jac (node s) h
  tube (p) {s} : s ∈ y.room p → setQ s (y.f.patch p s).h ∈ y.C.tube
  clear : y.f.Clear y.C y.ext

/-! ## Output of the unrolling theorem -/

/-- What unrolling achieves. Compare `PhysicalLayer.Direct` and `PhysicalLayer.Dynamic`;
for either verification criterion, velocity matching and vanishing
vorticity at the faces still need specific inputs. -/
structure Outcome [Skyline] (T : PhysicalLayer.Trial) : Prop
    extends y.f.Reach y.F y.C y.ext y.I y.R y.k T where
  scene : PhysicalLayer.Scene T
  trace (s : Spot) (i) : s ∈ T.faces → s.2 2 = Gap.faceLevel T.toSlab i →
    T.Vvac (T.place s) = ((y.f s.1.2).total y.F i (node s)).2
  symmetry (s) : s ∈ T.full → s.1.1 ∈ y.K →
    T.w s = asymptoticUnitVec 1 ∧ dirDerivWithin univ (ax 1) T.J s = 0
  forward : ∃ F, T.HasForward y.start F
  kinematic : ∀ s ∈ T.faces, ∃ h : AsymptoticVector3, h 2 = 0 ∧
    T.V s - T.Vvac (T.place s) = dirDerivWithin univ (0, h) T.Y s
  dynamic : ∀ s ∈ T.faces, ∀ i ≠ 2,
    dirDerivWithin univ ((1, 0), T.Vvac (T.place s)) T.Vvac
      (T.place s) ⬝ᵥ dirDerivWithin univ (ax i) T.Y s +
      dirDerivWithin univ (ax i) T.p s = 0

end Yarn

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
