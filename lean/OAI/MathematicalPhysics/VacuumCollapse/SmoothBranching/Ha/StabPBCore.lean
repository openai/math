module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq

/-!
# The two auxiliary wave equations (Ha2)

For a scene and field, we have two homogeneous linear wave operators
with delayed feedback (linearity and the interpretations apply under
regularity, timing and other hypotheses, not to arbitrary inputs).

* C equation, on covectors: divergence (`D`) of the constraint
  correction (`B`), normalized for acceleration. The local part is
  `Reduced.cw`; a sensor reads the constraint, its actuator contributes
  a stress, hence the normalized divergence of that stress enters the
  acceleration residual.
* X equation, on vectors: on gauge-fixed backgrounds (basic paint),
  linearized constraint (`dC`) on the diffeomorphism variation (`J`),
  normalized. The local part is `Reduced.xw`; a sensor reads the field
  variation, its actuator adds to the constraint target.

This file just defines them (`Scene.aux`) and related operators.
The definitions extend off-shell; in general the X interpretation has
to be modified (directional-derivative term; and we don't need that
interpretation for arbitrary paint).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WJ EAlg
open EAlg.Reduced (Param)
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

/-- Indexing the two auxiliary equations. -/
inductive Aux
  | c
  | x
  deriving DecidableEq

/-! ## Normalizers -/

/-- Multiply a metric wave residual by the stress normalizer. -/
def NE (u f : Ground G) : Ground G :=
  fun t x => Reduced.normE (u t x) *ᵥ f t x

/-- Inverse of `NE u` on good values. -/
def invNE (u f : Ground G) : Ground G :=
  fun t x => (Reduced.normE (u t x))⁻¹ *ᵥ f t x

def Aux.normal : Aux → G → Mat 4 4
  | .c => Reduced.normC
  | .x => Reduced.normX

def Aux.N (a : Aux) (u : Ground G) (w : Ground X) : Ground X :=
  fun t x => a.normal (u t x) *ᵥ w t x

def Aux.invN (a : Aux) (u : Ground G) (w : Ground X) : Ground X :=
  fun t x => (a.normal (u t x))⁻¹ *ᵥ w t x

abbrev NC := Aux.c.N
abbrev NX := Aux.x.N

/-! ## Wave coefficients from settings and a local state field

We split off dependence on the state field to allow regularization.
-/

namespace Aux

def wave : Aux → (Param × Jet1 G) → LC Ix ℝ
  | .c => Reduced.cw
  | .x => Reduced.xw

/-- X-sensor `q` as a functional on first jets of vectors, via `J`. -/
def xScan (z : Param × Jet1 G) (q : G) : Jet1 X :=
  (fun j => q ⬝ᵥ Reduced.J z (Pi.single j 1, 0),
    fun i j => q ⬝ᵥ Reduced.J z (0, Pi.single i (Pi.single j 1)))

/-- Sender after taking divergence (C). -/
def cSend (z : Param × Jet1 G) (q : Jet1 G) : X :=
  (Reduced.normC z.2.1)⁻¹ *ᵥ Reduced.D z q

def xSend (z : Param × Jet1 G) (q : X) : X :=
  (Reduced.normX z.2.1)⁻¹ *ᵥ q

def lc (a : Aux) (Z : Ground (Param × Jet1 G)) : Ground (LC Ix ℝ) :=
  fun t x => a.wave (Z t x)

def delay (a : Aux) (s : Setup) (Z : Ground (Param × Jet1 G)) : Delay Ix where
  span := s.span
  count := match a with
    | .c => s.nc
    | .x => s.nx
  sensor i t x := match a with
    | .c => (s.recvC i t x, 0)
    | .x => xScan (Z t x) (s.recvX i t x)
  sender i t x := match a with
    | .c => cSend (Z t x) ((s.sendC i).j1 t x)
    | .x => xSend (Z t x) (s.sendX i t x)

end Aux

/-! ## Operators -/

namespace Scene

variable (s : Scene)

def auxState (u : Ground G) : Ground (Param × Jet1 G) :=
  fun t x => (s.env u t x, u.j1 t x)

/-- Stress divergence. -/
def D (u f : Ground G) : Ground X :=
  fun t x => Reduced.D (s.auxState u t x) (f.j1 t x)

/-- Constraint correction, local part. -/
def localB (u : Ground G) (w : Ground X) : Ground G :=
  fun t x => Reduced.B (s.env u t x, u t x) (w.j1 t x)

/-- Full constraint correction, including C-channel stress. -/
def B (u : Ground G) (w : Ground X) : Ground G :=
  s.localB u w + push s.setup.span s.setup.nc s.setup.sendC (s.setup.readC w)

/-- Push allocator slots to a stress. -/
def alloc (y : Slots ℝ) : Ground G :=
  push s.setup.span s.setup.na s.setup.sendA y

/-- Infinitesimal diffeomorphism action. -/
def J (u : Ground G) (w : Ground X) : Ground G :=
  fun t x => Reduced.J (s.auxState u t x) (w.j1 t x)

def auxLC (a : Aux) (u : Ground G) : Ground (LC Ix ℝ) :=
  a.lc (s.auxState u)

def auxDelay (a : Aux) (u : Ground G) : Delay Ix :=
  a.delay s.setup (s.auxState u)

/-- Residual of the C or X auxiliary wave equation. -/
def aux (a : Aux) (u : Ground G) (w : Ground X) : Ground X :=
  fun t x => (s.auxLC a u t x).resid (w.j2 t x) + (s.auxDelay a u).act w t x

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
