module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Duct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapCollar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
public import OAI.Analysis.AsymptoticField.DirectionalDerivative


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Set FiberEquations
open scoped Matrix

section
variable [Scale]

/-! ## Coordinates and pictures -/

/-- ((time, meridian), angle). -/
abbrev Node := (𝓡 × 𝓡) × 𝓡

namespace Node

abbrev t (n : Node) := n.1.1
abbrev x (n : Node) := n.1.2
abbrev a (n : Node) := n.2

def atHeight (n : Node) (h : 𝓡) : AsymptoticVector3 := ![n.x, n.a, h]

def ofVec (t : 𝓡) (z : AsymptoticVector3) : Node := ((t, z 0), z 1)

end Node

/-- ((node, repeat parameter), local vertical label). -/
abbrev Site := (Node × 𝓡) × 𝓡

namespace Site

abbrev node (s : Site) := s.1.1
abbrev y (s : Site) := s.1.2
abbrev q (s : Site) := s.2

abbrev t (s : Site) := s.node.t
abbrev x (s : Site) := s.node.x
abbrev a (s : Site) := s.node.a

end Site

def nodes (I : Set 𝓡) : Set Node := {n | n.t ∈ I}

/-- All meridian/angle coordinates and full extended cell domains
(in particular, repeat parameters aren't discretized here). -/
def sites (I : Set 𝓡) : Set Site :=
  {s | s.t ∈ I ∧ s.y ∈ yBand.dom ∧ s.q ∈ qBand.dom}

/-- Straight transverse chart; reference wall with its transversal. -/
structure Frame where
  per : 𝓡
  wall : 𝓡 × 𝓡 → Wall 𝓡

namespace Frame

variable (F : Frame)

/-- Revolve `rz ((t, x), h)` to get the spatial coordinates. -/
def rz (w : (𝓡 × 𝓡) × 𝓡) : 𝓡 × 𝓡 :=
  ((F.wall w.1).r w.2, (F.wall w.1).z w.2)

def place (n : Node) (h : 𝓡) : AsymptoticVector3 :=
  let (r, z) := F.rz (n.1, h)
  ![r * ccos n.a, r * csin n.a, z]

/-- Meridian Jacobian (height, meridian → radius, axial). -/
def g (n : Node) (h : 𝓡) : 𝓡 :=
  let d := dirDerivWithin univ ((0, 1), 0) F.rz (n.1, h)
  (F.wall n.1).nr * d.2 - (F.wall n.1).nz * d.1

/-- Volume Jacobian (determinant for meridian-angle-height order is its negative). -/
def jac (n : Node) (h : 𝓡) := (F.rz (n.1, h)).1 * F.g n h

end Frame

/-- Fields over a cell: film, thread, total velocity (in cylindrical coordinates). -/
abbrev Patch (A : Type) := (Film A × Thread A) × Trip A

namespace Patch

variable {A B : Type}

abbrev mk (f : Film A) (w : Thread A) (u : Trip A) : Patch A := ((f, w), u)

abbrev film (s : Patch A) := s.1.1
abbrev thread (s : Patch A) := s.1.2
abbrev vel (s : Patch A) := s.2
abbrev h (s : Patch A) := s.film.h

abbrev via (s : Patch A) (f : A → B) : Patch B :=
  .mk (s.film.via f) (s.thread.via f) (s.vel.via f)

end Patch

/-- A picture in one frame of units at one stress value.
Vacuum quantities are potential and (Cartesian) velocity.
* `inc` incident in world coordinates (extended at least regularly).
* `branch` the inner/outer branch vacuum in frame chart (height coordinate).
* `vac` the exterior vacuum (typically, defined off some cut). Can still
  change in physical verification (e.g., spacing/displacement).

`branch`, `vac` don't include the incident field.
-/
structure Pic where
  cell : Block → Strip → Site → Patch 𝓡
  inc : 𝓡 → AsymptoticVector3 → 𝓡 × AsymptoticVector3
  branch : Side → 𝓡 → AsymptoticVector3 → 𝓡 × AsymptoticVector3
  vac : 𝓡 → AsymptoticVector3 → 𝓡 × AsymptoticVector3

namespace Pic

variable (P : Pic)

/-- Rim values, as read off from the cells. -/
def rim (s : Side) (n : Node) : Patch 𝓡 :=
  match s with
  | .inner => P.cell .inner .lf ((n, 0), Strip.lf.start)
  | .outer => P.cell .outer .rf ((n, 0), Strip.rf.stop)

/-- Position at rim. -/
def bank (F : Frame) (s : Side) (n : Node) : AsymptoticVector3 := F.place n (P.rim s n).h

/-- Trace from the vacuum, adding incident. -/
def total (F : Frame) (s : Side) (n : Node) : 𝓡 × AsymptoticVector3 :=
  P.branch s n.t (n.atHeight (P.rim s n).h) + P.inc n.t (P.bank F s n)

/-- Switch between different pictures at different times. -/
def select (f : 𝓡 → Pic) : Pic where
  cell b i s := (f s.t).cell b i s
  inc t := (f t).inc t
  branch s t := (f t).branch s t
  vac t := (f t).vac t

end Pic

/-!
## The Reader interface

A way of reading a `FiberEquations.Page` in the variables of a `Pic`. Ultimately it
suffices to witness the equations through a local reader; the verification
doesn't need a single field algebra for an entire movie.
-/

def Node.axis : Axis → Node
  | .time => ((1, 0), 0)
  | .space => ((0, 1), 0)
  | .angle => ((0, 0), 1)

def Site.axis (k : Axis) : Site := ((.axis k, 0), 0)
def Site.vertical : Site := ((0, 0), 1)

section
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]

/-- A reader needs base points and a way to evaluate the fiber algebra.
Typical cases: `X` includes the angle, `E = 𝓒`; or `E` is a packet algebra
and we read by angular evaluation. Extra passive dimensions are possible. -/
structure Reader (p : Page X B L E) where
  point : Node → X
  read : Node → E →ₐ[𝓒] 𝓒

namespace Reader

variable {p : Page X B L E} (r : Reader p)

def base (n : Node) : B →+* 𝓒 :=
  (r.read n).toRingHom.comp (p.ev (r.point n))

def layer (b : Block) (i : Strip) (s : Site) : L →+* 𝓒 :=
  (r.read s.node).toRingHom.comp (p.lev (r.point s.node) b i s.y s.q)

/-- Pointwise reading commutes with differentiation. -/
structure Valid (I : Set 𝓡) : Prop where
  mem : MapsTo r.point (nodes I) p.dom
  dh (k f) {n} : n ∈ nodes I →
    HasRegularDerivAlongAt n (.axis k) (fun m => r.base m f) (r.base n (p.dh k f))
  dhL (b i k f) {s} : s ∈ sites I →
    HasRegularDerivAlongAt s (.axis k) (fun z => r.layer b i z f) (r.layer b i s (p.dhL k f))
  dq (b i f) {s} : s ∈ sites I →
    HasRegularDerivAlongAt s .vertical (fun z => r.layer b i z f) (r.layer b i s (p.dq f))

def patch (w : Wall B) (S : Story B L) (b : Block) (i : Strip) (s : Site) : Patch 𝓒 :=
  (.mk S.film S.thread (p.velocity w S.film) : Patch L).via (r.layer b i s)

/-- A page witnessing the equations with prescribed forcing weight `a`.
The pointwise readings match cell data and frame (`w`); at the rims
we impose vacuum pressure and kinematic conditions with the indicated
traces of the **total** potential `φ` and velocity `V`. All equations
are in the `FiberEquations` sense over the region `U`. -/
structure Tells (P : Pic) (F : Frame) (I : Set 𝓡) (a : Block → Strip → Site → 𝓡)
    (U : Set X) (w : Wall B) (A : L) (S : Story B L) (φ : Side → B)
    (V : Side → Trip B) : Prop where
  valid : r.Valid I
  maps : MapsTo r.point (nodes I) U
  laws : p.Laws U w A S
  meets (s) : p.Meets U w (S.rim s) (φ s) (V s)
  wall {n} : n ∈ nodes I → w.via (r.base n) = (F.wall n.1).via (algebraMap 𝓡 𝓒)
  weight (b i) {s} : s ∈ sites I → r.layer b i s A = ↑(a b i s)
  cell (b i) {s} : s ∈ sites I →
    r.patch w S b i s = (P.cell b i s).via (algebraMap 𝓡 𝓒)
  traceφ (s) {n} : n ∈ nodes I → r.base n (φ s) = ↑(P.total F s n).1
  traceV (s) {n} : n ∈ nodes I →
    (V s).via (r.base n) =
      (Trip.cyl n.a (P.total F s n).2).via (algebraMap 𝓡 𝓒)

end Reader

end

/-- Witness the equations by a Reader on *some* sound page. -/
inductive Pic.Auth (P : Pic) (F : Frame) (I : Set 𝓡) (a : Block → Strip → Site → 𝓡) :
    Prop where
  | of_tells {X B L E : Type} [TopologicalSpace X] [NormedCommRing B] [NormedAlgebra 𝓒 B]
      [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]
      {p : Page X B L E} [p.Sound] {r : Reader p} {U w A S φ V} :
      r.Tells P F I a U w A S φ V → P.Auth F I a

/-!
## A stamp at a fixed stress

This captures interior-layer information for an open interval of time.
No assumptions on vacuum here (except correct traces actually read at the
rims), no initial conditions, and no matching on seams beyond the
trace conditions in the `Page` equations.

The pressure can grow very large in the impulsive suffix. We include high
cost bounds on all fields and separately *coarse* bounds with a possibly
high temporal rate on fields excluding pressure.
-/

def Site.ofVec (t : 𝓡) (y : 𝓡) (x : AsymptoticVector3) : Site :=
  ((Node.ofVec t x, y), x 2)

theorem reg_ofVec (y) (S : Set (𝓡 × AsymptoticVector3)) :
    RegularOn (fun p => Site.ofVec p.1 y p.2) S :=
  let r := RegularOn.id (S := S)
  (((r.fst.prod (r.snd.apply 0)).prod (r.snd.apply 1)).prod (.const y)).prod (r.snd.apply 2)

namespace Patch

variable (f : Patch 𝓡)

/-- Chart velocity, last component in local coordinates. -/
def drift : AsymptoticVector3 := ![f.film.u, f.film.v, f.film.w]

/-- String tangent field, in cell coordinates. -/
def tie : AsymptoticVector3 := ![f.thread.wx, f.thread.wa, f.thread.wq]

/-- Drop the pressure, for coarse bounds. -/
def light : Patch 𝓡 := .mk
  (.mk f.film.u f.film.v f.film.w f.film.m f.h 0) f.thread f.vel

end Patch

/-- The velocity in cell coordinates. -/
def Pic.drift (P : Pic) (b : Block) (i : Strip) (y t : 𝓡)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  (P.cell b i (.ofVec t y x)).drift

/-- Force weight. Here `Skyline.thread` is a mask (not the tangent field). -/
def weight [Skyline] (k : 𝓡) (b : Block) (i : Strip) (s : Site) : 𝓡 :=
  k * Skyline.thread b i s.q ^ 2

variable [p : Params]

abbrev heavyCap : Set Site := {d | ‖d‖ ≤ Real.exp (-p.B 2000)}
abbrev lightCap (R : ℝ) : Set Site :=
  {d | ‖d‖ ≤ Real.exp (-p.B 240) ∧ R * ‖d.t‖ ≤ Real.exp (-p.B 240)}

/-- Cost (allowed trajectory amplification) for a single stage. -/
abbrev fare : ℝ := Real.exp (p.B 240)

namespace Pic

variable (P : Pic)

/-- Agreement on the cells. -/
def Alike (I : Set 𝓡) (P' : Pic) : Prop :=
  ∀ b i, EqOn (P.cell b i) (P'.cell b i) (sites I)

/-- Initial or propagated nondegeneracy, including thread normalization sign. -/
structure Dense (I : Set 𝓡) (C : ℝ) : Prop where
  positive (b i) {s} : s ∈ sites I → 0 < (P.cell b i s).film.m
  lower (b i) {s} : s ∈ sites I → ‖(P.cell b i s).film.m‖⁻¹ ≤ C
  sign (b i) {s} : s ∈ sites I → 0 < (P.cell b i s).thread.k

/-- Interior information. `I` will be an open interval; `C` is
a cost, `k` multiplies the string forcing, `R` is the temporal rate.

Besides the equations (witnessed locally in time), regularity and
the heavy/light jet bounds, there is periodicity in both meridian
and angle. There is no vertical label drift near strip ends (`quiet`)
or in a set useful for transport of the mask (`marker`). Finally we
include `Ferries` control for cell particle flow. -/
structure Stamp [Skyline] (F : Frame) (R : 𝓡 → ℝ) (I : Set 𝓡) (k : 𝓡)
    (C : ℝ) : Prop where
  auth : ∀ t ∈ I, ∃ J, IsOpen J ∧ t ∈ J ∧ P.Auth F J (weight k)
  reg (b i) : RegularOn (P.cell b i) (sites I)
  heavy (b i) {s} : s ∈ sites I → JetBound heavyCap (P.cell b i) s (Real.exp (p.B 2000))
  light (b i) {s} : s ∈ sites I →
    JetBound (lightCap (R s.t)) (Patch.light ∘ P.cell b i) s (Real.exp (p.B 240))
  meridian (b i) {s} : s ∈ sites I →
    P.cell b i (s + ((((0, F.per), 0), 0), 0)) = P.cell b i s
  angle (b i) {s} : s ∈ sites I →
    P.cell b i (s + (((0, 2 * cpi), 0), 0)) = P.cell b i s
  quiet (b i) {s} : s ∈ sites I → s.q ∈ qBand.rims → (P.cell b i s).film.w = 0
  marker (b i) {s} : s ∈ sites I →
    Skyline.night b i s.q = 1 → Skyline.gamma b i s.q = 0 → (P.cell b i s).film.w = 0
  ferries (b i) {y} : y ∈ yBand.dom → qBand.Ferries I (P.drift b i y) C

end Pic

/-- An open time interval. -/
structure Run (I : Set 𝓡) : Prop where
  isOpen : IsOpen I
  ord : I.OrdConnected

end

/-!
## Families of pictures

For physical verification the output will be on the working stress disk,
`ChamberSolution.base I`. Cell data uses some room in stress; stamps are requested
on a loose disk.
-/

variable [Scale]

open scoped Topology
open Filter

/-- A picture at each stress. -/
abbrev Reel := 𝓡 → Pic

variable [Params]

namespace Reel

variable (f : Reel)

/-- Stamped on every slice; analytic on stress disks.

The extra analyticity gives joint regularity and bounds.
`k` gives the string force coefficient (including stress).
-/
structure Prints [Skyline] (F : Frame) (R : 𝓡 → ℝ) (I : Set 𝓡)
    (k : 𝓡 → 𝓡) (C : ℝ) : Prop where
  stamp : ∀ σ ∈ loose, (f σ).Stamp F R I (k σ) C
  rig (b i) {s} : s ∈ sites I → RigOn (fun σ => (f σ).cell b i s) loose

def inc : Gap.Water := fun s => (f s.1.2).inc s.1.1 s.2
def branch (i : Side) : Gap.Water := fun s => (f s.1.2).branch i s.1.1 s.2
def vac : Gap.Water := fun s => (f s.1.2).vac s.1.1 s.2

/-- Vacuum requirement, given also an exterior field. Normally this
will be `f.vac`, but in A46 we use a revised one. -/
structure Clear (C : Gap.Collar) (exterior : Gap.Water) : Prop where
  reg : RegularOn f.inc (C.base ×ˢ univ)
  harmonic : Gap.Fluid Prod.snd (C.move '' C.tube) f.inc
  good : C.Good (exterior, f.branch)
  decay : ∀ p ∈ C.base,
    Tendsto (fun x => (exterior (p, x)).2) (Bornology.cobounded _) (𝓝 0)

end Reel

/-!
## The terminal stages

In A14–A17, archiving on the stationary rail (terminal units).
Spatial coordinates **not** boosted.
-/

variable [EmissionCurve]

def rail : Frame where
  per := EmissionCurve.per
  wall z := (EmissionCurve.pos z.2, EmissionCurve.nu z.2)

/-- Tube domain in rail coordinates. -/
def tube : Set AsymptoticVector3 := {y | |y 2| < EmissionCurve.width}

/-- Exterior domain in (terminal) physical coordinates. -/
def outside : Set AsymptoticVector3 := {x | ∀ z, EmissionCurve.chart (Gap.coord z 0) ≠ x}

/-- Height falls strictly in the tube on the rail. -/
def Pic.Within (P : Pic) (I : Set 𝓡) : Prop :=
  ∀ b i, ∀ s ∈ sites I, |(P.cell b i s).h| < EmissionCurve.width

/-- Exact agreement between two pictures on a set of times. -/
structure Pic.Sync (P : Pic) (I : Set 𝓡) (P' : Pic) : Prop where
  alike : P.Alike I P'
  inc {t} : t ∈ I → P.inc t = P'.inc t
  branch (s) {t} : t ∈ I → EqOn (P.branch s t) (P'.branch s t) tube
  vac {t} : t ∈ I → EqOn (P.vac t) (P'.vac t) outside

def terminalRate (t : 𝓡) : ℝ := Slot.rapid (Slot.slot t)

def crispCap : Set Site :=
  {d | ‖d‖ ≤ scalePowerNorm (-10000) ∧ d.t = 0 ∧ d.y = 0 ∧ d.q = 0}

def Patch.head (u : Patch 𝓡) := (u.vel, u.h, u.film.m)

/-- Additional sharp horizontal jet bounds. -/
def Pic.Crisp (P : Pic) (I : Set 𝓡) : Prop :=
  ∀ b i, ∀ s ∈ sites I,
    JetBound crispCap (Patch.head ∘ P.cell b i) s (scalePowerNorm 10000)

namespace Reel

def Sync (f : Reel) (I : Set 𝓡) (g : Reel) : Prop :=
  ∀ σ ∈ loose, (f σ).Sync I (g σ)

/-- A certified terminal reel on the time set `I`. For a single stage
one can put `C := fare`. Includes joint vacuum regularity. -/
structure Phase [Skyline] (f : Reel) (I : Set 𝓡) (C : ℝ) : Prop
    extends f.Prints rail terminalRate I terminalCoeff C where
  crisp : ∀ σ ∈ loose, (f σ).Crisp I
  narrow : ∀ σ ∈ loose, ∀ b i, ∀ s ∈ sites I, ‖((f σ).cell b i s).h‖ < ‖EmissionCurve.width‖
  clear : f.Clear (EmissionCurve.collar (base I)) f.vac

lemma Phase.within [Skyline] {f : Reel} {I C} (h : f.Phase I C) (σ) (hσ : σ ∈ loose) :
    (f σ).Within I :=
  fun b i s hs => col_abs_lt (cpowN_pos _).le (h.narrow σ hσ b i s hs)

/-- Switch reels at `c`. -/
def splice (f : Reel) (c : 𝓡) (g : Reel) : Reel := fun σ =>
  Pic.select fun t => if t ≤ c then f σ else g σ

end Reel

/-! ## Records of incident fields on terminal stages -/

/-- Potential and associated velocity. -/
def spate (φ : 𝓡 → AsymptoticVector3 → 𝓡) (t : 𝓡) (x : AsymptoticVector3) : 𝓡 × AsymptoticVector3 :=
  (φ t x, cgrad Set.univ (φ t) x)

abbrev swell (φ : 𝓡 → AsymptoticVector3 → 𝓡) : Gap.Water := fun s => spate φ s.1.1 s.2

/-- Regular and, near the rail, harmonic. -/
structure Stream (I : Set 𝓡) (φ : 𝓡 → AsymptoticVector3 → 𝓡) : Prop where
  reg : RegularOn (swell φ) (base I ×ˢ Set.univ)
  fluid : Gap.Fluid Prod.snd
    ((EmissionCurve.collar (base I)).move '' (EmissionCurve.collar (base I)).tube) (swell φ)

/-!
## Following across the quiet overlap

From A46 to a terminal reel in the long-flight overlap.
The new meridian coordinate maps into the old one by `ξ`,
with derivative `dj`; unscaling height involves also a shift.
Coordinates use `Slot.slot` of terminal time.
-/

open Slot

def Node.old (n : Node) (ξ : 𝓡 → 𝓡) : Node :=
  ((slot n.t, ξ n.x), n.a)

def Site.old (s : Site) (ξ : 𝓡 → 𝓡) : Site :=
  ((s.node.old ξ, s.y), s.q)

/-- The needed field relations, from old (`f`) to new (`g`).
Compare `FiberEquations.UnitsOf`. -/
structure Patch.IceRel (d h₀ : 𝓡) (f g : Patch 𝓡) : Prop where
  h : f.h = rStar * g.h + h₀
  m : f.film.m = rStar ^ 3 * (d⁻¹ * g.film.m)
  thread : f.thread =
    .mk (d * g.thread.wx) g.thread.wa g.thread.wq (rStar⁻¹ * g.thread.k)
  vel : f.vel = vStar • g.vel

/-- `P` is in terminal units, `old` in slot units on frame `F`. `I` given
in **terminal** times. -/
structure Pic.Follows (P : Pic) (ξ dj shift : 𝓡 → 𝓡) (F : Frame)
    (old : Pic) (I : Set 𝓡) : Prop where
  cell (b i) {s} : s ∈ sites I →
    Patch.IceRel (dj s.x) (shift s.x) (old.cell b i (s.old ξ)) (P.cell b i s)
  vacuum (side) {n} : n ∈ nodes I →
    (old.total F side (n.old ξ)).2 = vStar • (P.total rail side n).2

/-- Two reels in the two systems of units. -/
def Reel.Follows (f : Reel) (ξ dj shift : 𝓡 → 𝓡) (F : Frame)
    (old : Reel) (I : Set 𝓡) : Prop :=
  ∀ σ ∈ loose, (f σ).Follows ξ dj shift F (old σ) I

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
