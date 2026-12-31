module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.OrderedFiberEquations


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Impulse

open Analysis.AsymptoticField FiberEquations

variable [Scale]

/-- Field algebras. -/
structure Space where
  carrier : Type
  [ring : NormedCommRing carrier]
  [ultra : IsUltrametricDist carrier]
  [complete : CompleteSpace carrier]
  [real : NormedAlgebra 𝓡 carrier]
  [complex : NormedAlgebra 𝓒 carrier]
  [tower : IsScalarTower 𝓡 𝓒 carrier]
  [normOne : NormOneClass carrier]

attribute [instance] Space.ring Space.ultra Space.complete Space.real Space.complex Space.tower
  Space.normOne

instance : CoeSort Space Type := ⟨Space.carrier⟩

/-- The fixed parts of a solve, including geometry and linear operators
(time integration and extension into vacuum with given jumps). -/
structure Setup where
  X : Type
  [top : TopologicalSpace X]
  B : Space
  L : Space
  C : Space
  p : Page X B L 𝓒
  c : Column X B C 𝓒
  w : Wall B
  ri : B
  gi : B
  ei : B
  ret : B →L[𝓒] B
  retL : L →L[𝓒] L
  jump : B → B → B → Side → Air C

attribute [instance] Setup.top

/-- Reference geometry on each algebra. The reciprocals are of R,
the reference meridian Jacobian g, and the squared length of (dx R,dx Z),
respectively. -/
structure Sheet (A : Space) where
  w : Wall A
  ri : A
  gi : A
  ei : A
  dt : A →L[𝓒] A
  dx : A →L[𝓒] A
  da : A →L[𝓒] A

namespace Sheet

variable {A : Space} (s : Sheet A)

abbrev ex := s.dx s.w.R
abbrev ez := s.dx s.w.Z

def da' (f : A) := s.ri * s.da f
def div (x a : A) := s.dx x + s.ri * s.ex * x + s.da' a

variable (h : A)

def dc := h * s.w.nr * s.ri
/-- Normalized radius. -/
def c := 1 + s.dc h
def g := s.w.g s.dx h
/-- Normalized volume Jacobian. -/
def sig := s.c h * s.g h
/-- Its reciprocal. -/
def inv := Ring.inverse (s.sig h)
def area := s.ri * s.w.area s.dx h

variable (v : Trip A)

def fx := s.c h * (s.w.nr * v.z - s.w.nz * v.r)
def fa := s.g h * v.a

/-- Horizontal coordinate velocities (angular one multiplied by R). -/
def vx := s.inv h * s.fx h v
def va := s.inv h * s.fa h v

def tan := s.ex * v.r + s.ez * v.z
def perp := s.ez * v.r - s.ex * v.z

/-- Flux minus the leading term `perp`. -/
def defect :=
  s.dc h * s.perp v + s.c h * h * (s.dx s.w.nz * v.r - s.dx s.w.nr * v.z) -
    s.dx h * s.fx h v - s.da' h * s.fa h v

/-- Normalized graph flux. -/
def flux := s.perp v + s.defect h v

/-- Axial tangential pairing except for the leading term `tan`. -/
def slopeX :=
  h * (s.dx s.w.nr * v.r + s.dx s.w.nz * v.z) + s.dx h * s.w.normal v
def slopeA :=
  s.dc h * v.a + s.da' h * s.w.normal v

/-- Solve from meridian, angle and perpendicular projections. -/
def resolve (x a n : A) : Trip A :=
  (s.ei * (s.ex * x + s.ez * n), s.ei * (s.ez * x - s.ex * n), a)

end Sheet

namespace Setup
variable (s : Setup)

abbrev base : Sheet s.B :=
  ⟨s.w, s.ri, s.gi, s.ei, s.p.dt, s.p.dx, s.p.da⟩

abbrev layer : Sheet s.L :=
  ⟨s.p.wall s.w, s.p.lift s.ri, s.p.lift s.gi, s.p.lift s.ei,
    s.p.dtL, s.p.dxL, s.p.daL⟩

abbrev sky : Sheet s.C :=
  ⟨s.c.wall s.w, s.c.lift s.ri, s.c.lift s.gi, s.c.lift s.ei,
    s.c.dt, s.c.dx, s.c.da⟩

end Setup

/-- Instantiation at trial fields, together with the extra incident,
weight and drift. `m` is density divided by R; `k` is inverse length
multiplied by R. -/
structure Scene (s : Setup) where
  m : s.L
  h : s.L
  hi : s.B
  ho : s.B
  b : Trip s.L
  wx : s.L
  wa : s.L
  wq : s.L
  k : s.L
  weight : s.L
  drift : s.L
  air : Side → Air s.C
  inc : Air s.C

variable {s : Setup}

namespace Scene

variable (z : Scene s)

def height : Side → s.B
  | .inner => z.hi
  | .outer => z.ho

/-- Total velocity on layer (see `edge` for vacuum side at interfaces). -/
def u : Trip s.L :=
  z.b + z.inc.v.via (s.c.evalL s.p z.h)

def full (i : Side) : Air s.C := z.air i + z.inc

def edge (i : Side) : Trip s.B :=
  (z.full i).v.via (s.c.eval (z.height i))

def induced (i : Side) : Trip s.B :=
  (z.air i).v.via (s.c.eval (z.height i))

def vx := s.layer.vx z.h z.u
/-- Normalized angular velocity. -/
def va := s.layer.va z.h z.u
/-- Coordinate angular velocity. -/
def spin := s.layer.ri * z.va

def adv (f : s.L) := z.vx * s.p.dxL f + z.spin * s.p.daL f + z.drift * s.p.dq f

def thread : Thread s.L := .mk z.wx z.wa z.wq (s.layer.ri * z.k)
def along (f : s.L) := z.wx * s.p.dxL f + z.wa * s.p.daL f + z.wq * s.p.dq f

/-- Strand tangent divided by R. -/
def tangent : Trip s.L :=
  (s.layer.ri * (z.wx * s.layer.w.er s.p.dxL z.h + s.layer.w.nr * z.along z.h),
    s.layer.ri * (z.wx * s.layer.w.ez s.p.dxL z.h + s.layer.w.nz * z.along z.h),
    s.layer.c z.h * z.wa)

def direction := z.tangent.via (z.k * ·)

def force : Trip s.L :=
  (z.weight * (z.along z.direction.r - z.direction.a * z.wa),
    z.weight * z.along z.direction.z,
    z.weight * (z.along z.direction.a + z.direction.r * z.wa))

/-- Height change contribution when differentiating the incident at h. -/
def change := z.inc.v.via (fun f => s.p.dtL z.h * s.c.evalL s.p z.h (s.c.dh f))

/-- Terms in reduced acceleration other than the time derivative of b. -/
def lower : Trip s.L :=
  z.change +
    (z.adv z.u.r - z.u.a * z.spin, z.adv z.u.z, z.adv z.u.a + z.u.r * z.spin)
  - z.force

/-- Reduced acceleration: force and extra incident time derivative subtracted off. -/
def acc : Trip s.L := z.b.via s.p.dtL + z.lower

/-- Rim pressure term. -/
def slip (i : Side) :=
  -s.c.prim (z.height i) (s.sky.w.normal ((z.air i).v.via s.c.dt))
    - (2⁻¹ : 𝓒) • (z.edge i).square

def pMass := z.m * s.layer.inv z.h * s.layer.w.normal z.acc
/-- Reduced pressure. -/
def P := s.p.lift (z.slip .inner) - s.p.mount z.pMass
def pOut := z.slip .inner - s.p.total z.pMass

def ref (i : Side) := s.c.tr (z.air i).φ
/-- Potential jump at zero height. -/
def j := z.ref .outer - z.ref .inner

/-- Inner potential contribution in horizontal pressure derivatives:
gradient of the time derivative at zero height is a pairing with this. -/
def lead := (z.air .inner).v.via (fun f => s.c.tr (s.c.dt f))

/-- Physical layer pressure. -/
def pressure :=
  z.P - s.p.lift (s.p.dt (z.ref .inner)) - s.c.evalL s.p z.h (s.c.dt z.inc.φ)

def pEdge (i : Side) :=
  z.slip i - s.p.dt (z.ref i) - s.c.eval (z.height i) (s.c.dt z.inc.φ)

def film : Film s.L :=
  .mk z.vx z.spin z.drift (s.layer.w.R * z.m) z.h z.pressure

/-- Chronicle output. -/
def story : Story s.B s.L :=
  .mk z.film z.thread (.mk z.hi (z.pEdge .inner)) (.mk z.ho (z.pEdge .outer))

def mx := z.m * s.layer.vx z.h z.b
def ma := z.m * s.layer.va z.h z.b

def cx (i : Side) := s.c.prim (z.height i) (s.sky.fx s.c.H (z.air i).v)
def ca (i : Side) := s.c.prim (z.height i) (s.sky.fa s.c.H (z.air i).v)

/-- Horizontal flux pair generating jump at zero height. -/
def lx := z.cx .outer - z.cx .inner - s.p.total z.mx
def la := z.ca .outer - z.ca .inner - s.p.total z.ma

def source := s.base.flux z.hi (z.edge .inner)

def rateM := -s.layer.div (z.m * z.vx) (z.m * z.va) - s.p.dq (z.m * z.drift)

def rateH := s.layer.inv z.h * (s.p.lift z.source + s.p.mount z.rateM)
def rateHi := s.base.inv z.hi * z.source
def rateHo := s.base.inv z.ho * (z.source + s.p.total z.rateM)

def rateWx := z.along z.vx - z.adv z.wx
def rateWa := z.along z.spin - z.adv z.wa
def rateWq := z.along z.drift - z.adv z.wq
def kCoeff := (z.k * z.k) * s.p.dtL z.tangent.square
def rateK := -(2⁻¹ : 𝓒) • (z.k * z.kCoeff)

def rateTan :=
  s.p.lift (s.base.tan z.lead) - s.p.dxL z.P -
    s.layer.slopeX z.h z.acc - s.layer.tan z.lower

def rateAng :=
  s.p.lift z.lead.a - s.layer.da' z.P -
    s.layer.slopeA z.h z.acc - z.lower.a

/-- Target for leading perpendicular projection of b. -/
def aim :=
  s.p.lift (s.base.flux z.hi (z.induced .inner)) -
    s.layer.div (s.p.mount z.mx) (s.p.mount z.ma) -
    s.layer.defect z.h z.b

def rateB := s.layer.resolve z.rateTan z.rateAng (s.p.dtL z.aim)

def rateJ := z.slip .outer - z.pOut

end Scene

/-- Baseline scene reconstructed from a Chronicle. -/
def baseline (q : Story s.B s.L) (weight : s.L) (air : Side → Air s.C) : Scene s where
  m := s.layer.ri * q.film.m
  h := q.film.h
  hi := q.inner.h
  ho := q.outer.h
  b := s.p.velocity s.w q.film
  wx := q.thread.wx
  wa := q.thread.wa
  wq := q.thread.wq
  k := s.layer.w.R * q.thread.k
  weight := weight
  drift := q.film.w
  air := air
  inc := 0

set_option backward.isDefEq.respectTransparency false in
/-- Register of a time derivative increment. -/
inductive Reg
  | m | h | hi | ho | br | bz | ba | wx | wa | wq | k | j | lx | la
  deriving DecidableEq, Fintype

abbrev Reg.algebra (s : Setup) : Reg → Space
  | .hi | .ho | .j | .lx | .la => s.B
  | _ => s.L

abbrev State (s : Setup) := (r : Reg) → r.algebra s

/-- Add time primitive of derivative increments. Jump operator
for perturbing the vacuum. -/
def Scene.adjust (z : Scene s) (inc : Air s.C) (a : State s) : Scene s where
  m := z.m + s.retL (a .m)
  h := z.h + s.retL (a .h)
  hi := z.hi + s.ret (a .hi)
  ho := z.ho + s.ret (a .ho)
  b := (z.b.r + s.retL (a .br), z.b.z + s.retL (a .bz), z.b.a + s.retL (a .ba))
  wx := z.wx + s.retL (a .wx)
  wa := z.wa + s.retL (a .wa)
  wq := z.wq + s.retL (a .wq)
  k := z.k + s.retL (a .k)
  weight := z.weight
  drift := z.drift
  air i := z.air i + s.jump (s.ret (a .j)) (s.ret (a .lx)) (s.ret (a .la)) i
  inc := inc

/-- Targets for the time derivatives, before differencing. -/
def Scene.rates (z : Scene s) : State s
  | .m => z.rateM
  | .h => z.rateH
  | .hi => z.rateHi
  | .ho => z.rateHo
  | .br => z.rateB.r
  | .bz => z.rateB.z
  | .ba => z.rateB.a
  | .wx => z.rateWx
  | .wa => z.rateWa
  | .wq => z.rateWq
  | .k => z.rateK
  | .j => z.rateJ
  | .lx => s.p.dt z.lx
  | .la => s.p.dt z.la

/-- Update all time derivative increments. -/
def update (z : Scene s) (inc : Air s.C) (a : State s) : State s :=
  (z.adjust inc a).rates - z.rates

theorem Scene.adjust_zero (z : Scene s) (h : ∀ i, s.jump 0 0 0 i = 0) :
    z.adjust z.inc 0 = z := by
  simp only [adjust, Pi.zero_apply]
  simp only [map_zero, add_zero, h]

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
