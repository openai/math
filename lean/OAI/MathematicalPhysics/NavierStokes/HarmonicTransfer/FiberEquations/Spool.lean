module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.OrderedFiberEquations


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

section Data
variable {B L : Type}

/-- Volume displacement of inner rim divided by reference radius;
departure of the meridian label velocity from prototype speed;
angular velocity times reference radius squared; layer density;
thread deviations (meridian and angle). -/
abbrev Spool (B L : Type) := (B × L × L) × L × L × L

namespace Spool

variable (y : Spool B L)

/-- How much the inner edge has moved. **Not** height $H$ of A14.4;
in that notation this variable is $y(H)/R$. -/
abbrev H := y.1.1
/-- Not strip-coordinate speed (`Film.w`, zero in this phase); this is departure
of `Film.u` from free speed. -/
abbrev w := y.1.2.1
abbrev ell := y.1.2.2
abbrev m := y.2.1
abbrev X := y.2.2.1
abbrev A := y.2.2.2

abbrev mk (H : B) (w ell m X A : L) : Spool B L := ((H, w, ell), m, X, A)

abbrev via {B' L' : Type} (f : B → B') (g : L → L') : Spool B' L' :=
  .mk (f y.H) (g y.w) (g y.ell) (g y.m) (g y.X) (g y.A)

theorem ext {x y : Spool B L} (H : x.H = y.H) (w : x.w = y.w)
    (ell : x.ell = y.ell) (m : x.m = y.m) (X : x.X = y.X) (A : x.A = y.A) : x = y :=
  Prod.ext (Prod.ext H (Prod.ext w ell)) (Prod.ext m (Prod.ext X A))

end Spool

/-- Data for setting up the drive. Besides the fixed reference meridian
and prototype speed we supply inverse geometry factors. -/
structure Reel [Scale] (B L : Type) where
  wall : Wall B
  ri : B
  gi : B
  invsq : 𝓒
  free : L

end Data

variable [Scale] {T B L E : Type}
  [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L]
  [NormedCommRing E]

namespace Page

variable (p : Page T B L E) (s : Set T)

structure SpoolEq (x y : Spool B L) : Prop where
  H : p.Base s x.H y.H
  w : p.Layer s x.w y.w
  ell : p.Layer s x.ell y.ell
  m : p.Layer s x.m y.m
  X : p.Layer s x.X y.X
  A : p.Layer s x.A y.A

end Page

namespace Reel

variable (g : Reel B L) (p : Page T B L E)

/-- Geometric hypotheses for the drive identities. -/
structure Level : Prop where
  static : p.Static p.dom g.wall
  round : p.Round p.dom g.wall
  ri : g.wall.R * g.ri = 1
  gi : g.wall.g p.dx 0 * g.gi = 1
  invsq : g.invsq ≠ 0
  metric : g.invsq • (p.dx g.wall.R ^ 2 + p.dx g.wall.Z ^ 2) = 1
  free (d) : p.dhL d g.free = 0

/-- Lift of reference radius. -/
abbrev R := p.lift g.wall.R

def read (S : Story B L) : Spool B L :=
  .mk (g.ri * g.wall.area p.dx S.inner.h)
    (S.film.u - g.free) (g.R p ^ 2 * S.film.v) S.film.m
    S.thread.wx (S.thread.wa - 1)

/-- Free flow derivative. -/
def along (f : L) := p.dtL f + g.free * p.dxL f

def flow (y : Spool B L) : Spool B L := y.via p.dt (g.along p)

variable (a : L)

/-- Particle acceleration minus force. -/
def inert (S : Story B L) : Trip L :=
  p.accel g.wall S.film - p.tension g.wall a S.film.h S.thread

/-- Pressure residual component. -/
def push (S : Story B L) (d : L → L) :=
  d S.film.p + d (p.r g.wall S.film.h) * (g.inert p a S).r
    + d (p.z g.wall S.film.h) * (g.inert p a S).z

/-- Drive right hand side with inner flux `F` (volume per base coordinates).
Force coefficient `a` as in `Page.tension`. -/
def drive (S : Story B L) (F : B) : Spool B L :=
  let y := g.flow p (g.read p S)
  let l := S.film
  let t := S.thread
  .mk (g.ri * F)
    (y.w - g.invsq • g.push p a S p.dxL)
    (y.ell - (g.push p a S p.daL + p.r g.wall l.h * (g.inert p a S).a))
    (y.m - p.continuity l)
    (y.X - (p.D l t.wx - p.along t l.u))
    (y.A - (p.D l t.wa - p.along t l.v))

/-- Identities expected to hold as soon as we reconstruct a story,
even before solving the drive equations. Doesn't include rim conditions. -/
structure Ready (s : Set T) (S : Story B L) : Prop where
  w : p.Layer s S.film.w 0
  wq : p.Layer s S.thread.wq 0
  height : p.Joins s S.inner.h S.film.h S.outer.h
  pressure : p.Joins s S.inner.p S.film.p S.outer.p
  vol : p.Layer s ((p.wall g.wall).jac p.dxL S.film.h * p.dq S.film.h) (p.pitch * S.film.m)
  strip : p.Layer s (g.push p a S p.dq) 0
  norm : p.Layer s ((p.tangent g.wall S.film.h S.thread).square * S.thread.k ^ 2) 1

/-- Branch convention for reconstruction (in particular for k). -/
structure Branch (s : Set T) (S : Story B L) : Prop where
  base (b : Side) : ‖(S.rim b).h‖ < 1
  layer : ‖S.film.h‖ < 1
  k : ∀ x ∈ s, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    ‖p.lev x b i y q (g.R p * S.thread.k - 1)‖ < 1

section Expansion

/-! Drive expansion. To see the smallness in the meridian momentum drive,
$\partial_x\gamma \cdot D^2 (\gamma) = c^2 D w$ because of
constant arclength on the reference meridian $\gamma=(R,Z)$ (and
the prototype speed is constant along a particle).
In the angle drive we have
$r a_\theta = D \ell + D ((r^2-R^2) v)$
with angular coordinate speed $v$ and $a_\theta$ particle acceleration.

Here are the pieces of acceleration and the resulting formulas. Their
estimates will differ on different legs of the flight. -/

variable (S : Story B L)

/-- Displacements from reference. -/
def dr := S.film.h * p.lift g.wall.nr
def dz := S.film.h * p.lift g.wall.nz

/-- Radius and forcing. -/
abbrev r := p.r g.wall S.film.h

abbrev force := p.tension g.wall a S.film.h S.thread

/-- Terms in radial and axial acceleration other than second particle
derivatives of the reference position. -/
def ar := p.D S.film (p.D S.film (g.dr p S)) - g.r p S * S.film.v ^ 2
def az := p.D S.film (p.D S.film (g.dz p S))

def conv (f : L) := (g.read p S).w * p.dxL f + S.film.v * p.daL f

/-- Expanded source for meridian momentum, before convective correction. -/
def kick :=
  -(g.invsq • (p.dxL S.film.p
    + p.lift (p.dx g.wall.R) * (g.ar p S - (g.force p a S).r)
    + p.lift (p.dx g.wall.Z) * (g.az p S - (g.force p a S).z)
    + p.dxL (g.dr p S) * (g.inert p a S).r
    + p.dxL (g.dz p S) * (g.inert p a S).z))

/-- Expanded source for angular momentum. -/
def turn :=
  -(p.daL S.film.p
    + p.daL (g.dr p S) * (g.inert p a S).r
    + p.daL (g.dz p S) * (g.inert p a S).z)
  - p.D S.film ((g.r p S + g.R p) * g.dr p S * S.film.v)
  + g.r p S * (g.force p a S).a

end Expansion
end Reel

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
