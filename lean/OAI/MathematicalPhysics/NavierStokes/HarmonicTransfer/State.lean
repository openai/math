module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.CurrentPump
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CellCaps
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.OrderedFiberEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField ExteriorPotential
open scoped FastPack

variable [Scale]

namespace ContinuationToEmission

/-!
## Wall

Interface graphs and reduced equations, used both in emission and
in focusing.

The wall solver uses only complete depth moments. In particular, even though
the layer in emission uses general fat phases in the wake, the inputs to vacuum
are still ordinary packets.

In addition to the cylinder's own harmonic fields (Neumann solution) we allow
incidents from earlier seams and the exterior construction. These are specified
as pairs of traces at the flat wall.

The prescribed base `b` specifies the formula for the interface graphs and
fluxes via total moments and the wall unknown `X`. Given suitable
data and layer continuity we then have kinematics; that won't require
feedback. We still need pressure compatibility; we keep track of its
residual, in a form suitable for later recovering the full potential
including gauge (see `gap` below).

All these quantities are packets in the standard cylinder conventions.
-/

section Wall

open Packet

inductive BaseVar
  | y
  | f (e : Side)
  | pot (e : Side)
  | normal (e : Side)
deriving Fintype

set_option backward.isDefEq.respectTransparency false in
inductive WallVar
  | X
  | N
  | J
  | G
  | inner
  | defect
deriving Fintype

/-- Prescribed data for the cylinder (see accessors below). -/
abbrev Base (τ : Tile 𝓡) := BaseVar → Sheet τ

/-- Wall variables and total moments. -/
abbrev Wall (τ : Tile 𝓡) := WallVar → Sheet τ

variable {τ σ : Tile 𝓡}

namespace Base

variable (b : Base τ)

/-- Prescribed part of outer area. -/
abbrev y := b .y

/-- Prescribed part of self flux, in primitive form. Includes an
adjustment for incident kinematics at the flat wall. -/
abbrev f (e : Side) := b (.f e)

/-- Incident potential (reduced) at the flat wall. -/
abbrev p (e : Side) := b (.pot e)

/-- Incident normal velocity at the flat wall. -/
abbrev W (e : Side) := b (.normal e)

/-- The base must be compatible for kinematics. We will require this error
to vanish in the physical region (on both sides: the formula for inner flux
already includes the current to compensate for `N`). -/
def kin (e : Side) := dt b.y + U • dz b.y - (red (b.f e) + b.W e)

abbrev mk (y : Sheet τ) (f p W : Side → Sheet τ) : Base τ
  | .y => y
  | .f e => f e
  | .pot e => p e
  | .normal e => W e

def Sync (s : Set 𝓡) (b : Base τ) (b' : Base σ) : Prop :=
  ∀ i, Packet.Sync s (b i) (b' i)

end Base

namespace Wall

variable (w : Wall τ) (b : Base τ)

/-- Wall displacement potential of A12. -/
abbrev X := w .X

/-- Integrated density. -/
abbrev N := w .N

/-- Integrated axial flux. -/
abbrev J := w .J

/-- Total pressure increment (unreduced). -/
abbrev G := w .G

/-- Inner pressure used in the layer (reduced). We allow this to differ
from the vacuum trace `pressure .inner`; for verification we need
recovered gradients to agree physically. -/
abbrev iPress := w .inner

/-- Pressure defect (unreduced). At the incoming seam we allow defects
in the equations outside the physical domain; in emission, packet
cancellations need only hold after setting the dummy phase to zero. -/
abbrev R := w .defect

abbrev mk (X N J G iPress R : Sheet τ) : Wall τ
  | .X => X
  | .N => N
  | .J => J
  | .G => G
  | .inner => iPress
  | .defect => R

def Sync (s : Set 𝓡) (w : Wall τ) (w' : Wall σ) : Prop :=
  ∀ i, Packet.Sync s (w i) (w' i)

/-- Absolute area of interface graph. -/
def y : Side → Sheet τ
  | .outer => b.y + red w.X
  | .inner => b.y + red w.X - w.N

/-- Self Neumann input, in primitive form. -/
def f (e : Side) : Sheet τ :=
  (b.f e + (dt w.X + U • dz w.X) +
    (if e = .inner then current w.N w.J else 0)) +
    incCorr (w.y b e) (b.p e) (b.W e)

def Valid : Prop := ∀ e, ExteriorPotential.Valid (w.y b e)

variable [Vacuum]

/-- Reduced potential at the graph. -/
def pot (e : Side) :=
  fullPot e (w.y b e) (w.f b e) (b.p e) (b.W e)

/-- Velocity contribution, in vacuum conventions (additional to `U`).
Includes both self and incident vacuum fields. -/
def vel (e : Side) :=
  fullVel e (w.y b e) (w.f b e) (b.p e) (b.W e)

/-- Reduced pressure at the graph. -/
def pressure (e : Side) :=
  fullPressure e (w.y b e) (w.f b e) (b.p e) (b.W e)

/-- Compatibility residual (reduced). Global equation:
`gap = red R`. -/
def gap := w.pressure b .inner + red w.G - w.pressure b .outer

end Wall

theorem current_single {N J : Sheet τ} (hN : Sole N) (h : Sole (J - U • N)) :
    current N J = J - U • N := by
  have s := hN.dt.add (hN.dz.smul U)
  simp only [current, h.mean_eq, h.gz_eq, s.pane_eq, sub_zero]

end Wall

/-!
## Coupled equations

Continuation of `Wall`. To describe a solution we add the layer variables,
in physical coordinates (with extra phase). Here `Y` is the area like
`Wall.y` but at each label in the layer; `Motion` has the velocity components and
density; and we include the transported tangent field of the string force,
its inverse length, and the force multiplier. Strip pressure is not a variable:
we derive its gradients from wall pressure and radial acceleration.

`State` consists of these fields and `Wall`. Our conventions for solving are:

* Structural equations posed globally, including moment identities,
  compatibility with defect.
* For verification, additional physical equations local to where the solution
  is to be used: continuity and momenta, tangent transport, and agreement
  with the vacuum pressures.
* We can also impose these equations exactly (including at all phases and with
  zero compatibility defect), on some time set. We will have this on the seam
  (Early times common to Pre and emission).

Elsewhere the defect allows:

* extending the Cauchy problem to the cylinder at handoff from long travel;
* needing to match pressure in the emitting solver only on the actual phase slice.
-/

open TrigonometricField

section Stress

variable {a b : Tile QSite}

open FiberEquations (Thread)
open Motion (da)

/-- Derivative along thread, in layer coordinates. -/
def along (t : Thread (TrigonometricField a)) (f : TrigonometricField a) : TrigonometricField a :=
  t.wx * dz f + t.wa * da f + t.wq * Motion.dq f

variable (l : Motion a) (t : Thread (TrigonometricField a)) (Y weight : TrigonometricField a)

/-- Squared length of the thread in the actual layer. -/
def square : TrigonometricField a :=
  (along t Y) ^ 2 * Ring.inverse (2 * Y) + t.wx ^ 2 + 2 * Y * t.wa ^ 2

/-- Residuals for tangent transport and inverse length identity. -/
def threadRes : Thread (TrigonometricField a) :=
  ((l.D t.wx - along t l.u, l.D t.wa - along t l.v),
    l.D t.wq - along t l.w, square t Y * t.k ^ 2 - 1)

/-- Stress force in radial (per radius), axial, and torque components. -/
def force : FiberEquations.Trip (TrigonometricField a) :=
  let v := along t Y * Ring.inverse (2 * Y)
  (weight * (along t (t.k * v) + t.k * v ^ 2 - t.k * t.wa ^ 2),
    weight * along t (t.k * t.wx), weight * along t (2 * Y * t.k * t.wa))

/-- Net radial acceleration per radius. -/
def net : TrigonometricField a :=
  l.rr Y - (force t Y weight).r

/-- Pressure increment density (raw). -/
def increment : TrigonometricField a :=
  -(l.m * net l t Y weight)

/-- Residuals for axial and angular momentum and continuity.
`pz,pa` differentiate the pressure in layer coordinates. -/
def residual (pz pa : TrigonometricField a) :
    TrigonometricField a × TrigonometricField a × TrigonometricField a :=
  (l.D l.u + pz + net l t Y weight * dz Y - (force t Y weight).z,
   l.D (2 * Y * l.v) + pa + net l t Y weight * da Y - (force t Y weight).a,
   dt l.m + dz l.j + da (l.m * l.v) + Motion.dq (l.m * l.w))

structure MotionSync (s : Set 𝓡) (l : Motion a) (l' : Motion b) : Prop where
  u : TrigonometricField.Sync s l.u l'.u
  v : TrigonometricField.Sync s l.v l'.v
  w : TrigonometricField.Sync s l.w l'.w
  m : TrigonometricField.Sync s l.m l'.m

structure ThreadSync (s : Set 𝓡) (t : Thread (TrigonometricField a))
    (t' : Thread (TrigonometricField b)) : Prop where
  wx : TrigonometricField.Sync s t.wx t'.wx
  wa : TrigonometricField.Sync s t.wa t'.wa
  wq : TrigonometricField.Sync s t.wq t'.wq
  k : TrigonometricField.Sync s t.k t'.k

end Stress

set_option backward.isDefEq.respectTransparency false in
inductive LayerVar
  | u
  | v
  | w
  | m
  | Y
  | wx
  | wa
  | wq
  | k
  | weight
deriving Fintype

variable (τ : Tile 𝓡) [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]

/-- Layer fields on a single strip. -/
abbrev StripFld := TrigonometricField τ.physS.qSlab

/-- Combined state on walls and in layer. -/
abbrev State := Wall τ × (LayerVar → τ.physS.FVol)

end ContinuationToEmission

namespace FastPack

open ContinuationToEmission
variable {τ : Tile 𝓡}

-- Disambiguate the short names (also used to generate instance names).
abbrev CylBase := Base τ
abbrev CylWall := Wall τ
fast_stage (CylBase (τ := τ))
fast_stage (CylWall (τ := τ))

variable [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]

fast_stage τ.physS.FVol
abbrev CylState := State τ
fast_stage (CylState (τ := τ))

end FastPack

namespace ContinuationToEmission

open TrigonometricField
open FiberEquations (Thread)

variable {τ σ : Tile 𝓡}
  [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]
  [FrameCap (σ.prod zTile)] [CellCap (σ.prod zTile)]

/-- Area profile by subtracting remaining density from outer wall. -/
def area (y : Sheet τ) (m : τ.physS.FVol) : τ.physS.FVol :=
  liftF (τ.deckS.play y - totalF m) + mountF m

namespace State

abbrev wall (c : State τ) := c.1

abbrev field (c : State τ) := c.2

variable (c : State τ)

abbrev Y := c.field .Y
abbrev m := c.field .m
/-- Stress force multiplier. -/
abbrev weight := c.field .weight

abbrev motion (b : Block) (i : Strip) : Motion τ.physS.qSlab :=
  ((c.field .u b i, c.field .v b i), c.field .w b i, c.field .m b i)

abbrev thread (b : Block) (i : Strip) : Thread (StripFld τ) :=
  ((c.field .wx b i, c.field .wa b i), c.field .wq b i, c.field .k b i)

abbrev mk (wall : Wall τ) (l : Block → Strip → Motion τ.physS.qSlab)
    (t : Block → Strip → Thread (StripFld τ)) (Y weight : τ.physS.FVol) : State τ :=
  (wall, fun j b i => match j with
    | .u => (l b i).u
    | .v => (l b i).v
    | .w => (l b i).w
    | .m => (l b i).m
    | .wx => (t b i).wx
    | .wa => (t b i).wa
    | .wq => (t b i).wq
    | .k => (t b i).k
    | .Y => Y b i
    | .weight => weight b i)

structure Sync (s : Set 𝓡) (c : State τ) (c' : State σ) : Prop where
  wall : Wall.Sync s c.wall c'.wall
  layer : ∀ j b i, TrigonometricField.Sync s (c.field j b i) (c'.field j b i)

/-- Axial current. -/
def j : τ.physS.FVol :=
  fun b i => (c.motion b i).j

/-- Pressure increment density (raw). -/
def g : τ.physS.FVol :=
  fun b i => increment (c.motion b i) (c.thread b i) (c.Y b i) (c.weight b i)

/-- Pressure gradients to use in the equations. Play the gradients from
`iPress` and add the gradients of the EM primitive (starting at the inner wall). -/
def pz (b : Block) (i : Strip) : StripFld τ :=
  liftF (τ.deckS.play (Packet.gz c.wall.iPress)) b i + dz (mountF c.g b i)

def pa (b : Block) (i : Strip) : StripFld τ :=
  liftF (τ.deckS.play (Packet.da c.wall.iPress)) b i + Motion.da (mountF c.g b i)

def res (b : Block) (i : Strip) :=
  residual (c.motion b i) (c.thread b i) (c.Y b i) (c.weight b i) (c.pz b i) (c.pa b i)

def stressRes (b : Block) (i : Strip) :=
  threadRes (c.motion b i) (c.thread b i) (c.Y b i)

variable (a : Base τ)

structure Valid : Prop where
  wall : c.wall.Valid a
  layer : ∀ b i, ‖2 * c.Y b i - 1‖ ≤ Real.exp (-0.20)

structure Moments : Prop where
  N : τ.deckS.play c.wall.N = totalF c.m
  J : τ.deckS.play c.wall.J = totalF c.j
  G : τ.deckS.play c.wall.G = totalF c.g

variable [Vacuum]

/-- Global equations for the layer and vacuum coupling. -/
structure Conforms : Prop where
  valid : c.Valid a
  moments : c.Moments
  Y : c.Y = area (c.wall.y a .outer) c.m
  gap : c.wall.gap a = Packet.red c.wall.R

/-- Undistorted equations at some times (in addition to `Conforms`). -/
structure Exact (s : Set 𝓡) : Prop where
  R : Packet.Sync s c.wall.R (0 : Sheet τ)
  inner : Packet.Sync s c.wall.iPress (c.wall.pressure a .inner)
  axial : ∀ b i, TrigonometricField.Sync s (c.res b i).1 (0 : StripFld τ)
  angular : ∀ b i, TrigonometricField.Sync s (c.res b i).2.1 (0 : StripFld τ)
  mass : ∀ b i, TrigonometricField.Sync s (c.res b i).2.2 (0 : StripFld τ)
  wx : ∀ b i, TrigonometricField.Sync s (c.stressRes b i).wx (0 : StripFld τ)
  wa : ∀ b i, TrigonometricField.Sync s (c.stressRes b i).wa (0 : StripFld τ)
  wq : ∀ b i, TrigonometricField.Sync s (c.stressRes b i).wq (0 : StripFld τ)
  unit : ∀ b i, TrigonometricField.Sync s (c.stressRes b i).k (0 : StripFld τ)

end State

/-- Played vanishing where ψ = 0. -/
def Invisible (s : Set (𝓡 × 𝓡)) (p : Sheet τ) : Prop :=
  ∀ x ∈ (τ.prod zTile).dom, x ∈ s → ∀ θ, τ.deckS.play p ((x, θ), 0) = 0

def Hidden (s : Set (𝓡 × 𝓡)) (p : StripFld τ) : Prop :=
  ∀ x ∈ (τ.prod zTile).dom, x ∈ s → ∀ θ, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    p ((((x, θ), 0), y), q) = 0

def Quiet (s : Set (𝓡 × 𝓡)) (p : StripFld τ) : Prop :=
  ∀ x ∈ (τ.prod zTile).dom, x ∈ s → ∀ θ, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    (‖q - qBand.lo‖ ≤ qBand.margin ∨ ‖q - qBand.hi‖ ≤ qBand.margin) →
      p ((((x, θ), 0), y), q) = 0

/-- Local equations in physical region (in addition to `Conforms`). -/
structure State.Local [Vacuum] (c : State τ) (a : Base τ) (s : Set (𝓡 × 𝓡)) : Prop where
  R : Invisible s c.wall.R
  pz : Invisible s (Packet.gz (c.wall.iPress - c.wall.pressure a .inner))
  pa : Invisible s (Packet.da (c.wall.iPress - c.wall.pressure a .inner))
  axial : ∀ b i, Hidden s (c.res b i).1
  angular : ∀ b i, Hidden s (c.res b i).2.1
  mass : ∀ b i, Hidden s (c.res b i).2.2
  wx : ∀ b i, Hidden s (c.stressRes b i).wx
  wa : ∀ b i, Hidden s (c.stressRes b i).wa
  wq : ∀ b i, Hidden s (c.stressRes b i).wq
  unit : ∀ b i, Hidden s (c.stressRes b i).k
  quiet : ∀ b i, Quiet s (c.motion b i).w

/-!
## Coarse estimates on cylinder-layer solutions

For continuing to the closed meridian and verifying the solution, we
can mostly afford very coarse rates. See also `Gauge` for corresponding
sheet estimates.

In emission the wake has oscillations in horizontal coordinates. But we
have slow rates where needed to stitch to the far-end evolution. Before
emission the velocities are so close to the design flow (with q fixed!)
that this gives flow stability; in emission we'll keep additional
trajectory data.
-/

/-- Cost relaxed in all stages. -/
abbrev loose := scalePowerNorm 0.000002

def farZ (z : 𝓡) : Prop := scalePowerNorm 0.09 ≤ ‖z‖

open Classical in
def width (t z : 𝓡) : ℝ :=
  if farZ z then max ‖physK‖⁻¹ (max ‖emissionTimescale‖ ‖t‖ / scalePowerNorm 0.000001) else ‖physK‖⁻¹

/-- Jet directions for coarse control, with especially wide t, z
increments far from the center (used to compare to the end solution). -/
def patch (x : QSite) : Set QSite :=
  let d := {v | ‖v‖ ≤ width (Frame.t x) (Frame.z x)}
  ((((d ×ˢ d) ×ˢ physAxis.cap) ×ˢ physAxis.cap) ×ˢ yBand.tile.cap) ×ˢ
    {v | ‖v‖ ≤ scalePowerNorm (-0.002)}

/-- The strip field goes round the axis. -/
abbrev Turns (f : StripFld τ) : Prop :=
  f.Periodic ((((0, 2 * cpi), 0), 0), 0)

namespace State

variable (c : State τ) [Layout]

/-- Control horizontal velocities relative to design. -/
def Glide (b : Block) (i : Strip) (x : QSite) (cost : ℝ) : Prop :=
  JetBound (patch x) (fun v => (c.motion b i).u v - design b i v.2) x cost ∧
    JetBound (patch x) (c.motion b i).v x cost

structure LayerRate : Prop where
  field : ∀ j b i, ∀ x ∈ τ.physS.qSlab.dom,
    JetBound (patch x) (c.field j b i) x loose
  glide : ∀ b i, ∀ x ∈ τ.physS.qSlab.dom,
    c.Glide b i x (loose / max ‖emissionTimescale‖ ‖Frame.t x‖)

/-- Common estimates. -/
structure LayerOK : Prop where
  real : ∀ j b i, star (c.field j b i) = c.field j b i
  turns : ∀ j b i, Turns (c.field j b i)
  size : ∀ j b i, ‖c.field j b i‖ ≤ loose
  detuned : ∀ b i, track b i ≠ .compact → (c.motion b i).w = 0
  positive : ∀ b i, ∀ x ∈ τ.physS.qSlab.dom, 0 < cre ((c.thread b i).k x)
  far : ∀ b i, ∀ x ∈ τ.physS.qSlab.dom, farZ (Frame.z x) →
    (c.motion b i).w x = 0 ∧ (c.thread b i).wq x = 0

/-- Further estimates before emission. -/
structure Before : Prop where
  w : ∀ b i, (c.motion b i).w = 0
  glide : ∀ b i, ∀ x ∈ τ.physS.qSlab.dom,
    c.Glide b i x (Real.exp (-11) / ‖Frame.t x‖)

/-- For the last stretch, an approximate back frame is enough to
control the flow. Note the E tile itself has a much tighter q cap on
derivative growth than our common estimate. -/
def Brake (e : State timeTile) : Prop :=
  ∀ b i, ∃ l : Motion, ∃ h : Motion.Back, h.Good l ∧ star h = h ∧
    ‖h‖ ≤ Real.exp 1e31 ∧ ‖e.motion b i - l‖ ≤ Real.exp (-1e37)

end State

end ContinuationToEmission

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
