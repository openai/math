module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Screw time

As used in the stationary feedback around private tori (ADS `tglide`),
one works with two coordinate systems: physical, and adjusted or
*computational* coordinates in which the waves have specified periods.
The adjustment in time is linear, but one must also change longitude.
This file fixes conventions for this change of frame.

* A `Screw` (a,b) specifies the map **from computational to physical**.
  In polar coordinates this map has the effect
  `(t,z) ↦ (a*t,z+b*t)`. We need a nonzero to invert it.
* In Cartesian coordinates this involves a rotation, so a small
  coefficient b need not translate to a small change uniformly in t.
  Fortunately, pulling back a *toric* tensor is a purely local algebraic
  operation (see `pullToro`) and allows uniform comparisons even if
  changing b.

Use with either real or zoom scalars.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Change of time frame. `a` is the time factor, `b` the angular velocity. -/
@[ext] structure Screw (F : Type) where
  a : F
  b : F
deriving Inhabited

namespace Screw

open scoped Matrix
open ZoomCalc Ultra

abbrev Vector4 (F : Type) := Fin 4 → F
abbrev Matrix4 (F : Type) := Matrix (Fin 4) (Fin 4) F

variable {F : Type}

/-- Rotations as in `Ax` and `AxK`. -/
class Rot (F : Type) where
  rot : F → Vector4 F → Vector4 F
  rotM : F → Matrix4 F

instance : Rot ℝ := ⟨Ax.rot, Ax.rotM⟩

instance [Zoom] : Rot K := ⟨AxK.rot, AxK.rotM⟩

section
variable [Field F] (c : Screw F)

instance : One (Screw F) := ⟨⟨1, 0⟩⟩

@[simp] lemma one_a : (1 : Screw F).a = 1 := rfl
@[simp] lemma one_b : (1 : Screw F).b = 0 := rfl

def comp (d : Screw F) : Screw F :=
  ⟨c.a * d.a, c.b * d.a + d.b⟩

/-- Inverse. -/
def unwind : Screw F := ⟨c.a⁻¹, -(c.b * c.a⁻¹)⟩

/-- Version in polar coordinates. -/
def polarMap (q : Vector4 F) : Vector4 F :=
  vec4 (c.a * q 0) (q 1 + c.b * q 0) (q 2) (q 3)

def polarJet : Matrix4 F :=
  rows4
    (vec4 c.a 0 0 0)
    (vec4 c.b 1 0 0)
    (vec4 0 0 1 0)
    (vec4 0 0 0 1)

/-- Rate of phase change per unit computational time, given physical
covector components. Use `ω` with the sign as in phase `ω*t + m*z`. -/
def freq (ω m : F) : F := c.a * ω + c.b * m

def wedge (u v : Fin 2 → F) : F := u 0 * v 1 - u 1 * v 0

/-- Fit to two desired frequencies. -/
def fit (ω m ν : Fin 2 → F) : Screw F :=
  ⟨wedge ν m / wedge ω m, wedge ω ν / wedge ω m⟩

/-- Jacobian before rotating. -/
def roll (x : Vector4 F) : Matrix4 F :=
  rows4
    (vec4 c.a 0 0 0)
    (vec4 (-(c.b * x 2)) 1 0 0)
    (vec4 (c.b * x 1) 0 1 0)
    (vec4 0 0 0 1)

/-- Local version of pullback (to use on toric tensors). -/
def pullToro (g : Vector4 F → Matrix4 F) (x : Vector4 F) : Matrix4 F :=
  (c.roll x)ᵀ * g x * c.roll x

variable [Rot F]

/-- Map in Cartesian coordinates. -/
def map (x : Vector4 F) : Vector4 F :=
  Rot.rot (c.b * x 0) (vec4 (c.a * x 0) (x 1) (x 2) (x 3))

def jet (x : Vector4 F) : Matrix4 F :=
  Rot.rotM (c.b * x 0) * c.roll x

/-- Pullback of a covariant tensor. -/
def pull (g : Vector4 F → Matrix4 F) (x : Vector4 F) : Matrix4 F :=
  (c.jet x)ᵀ * g (c.map x) * c.jet x

end

section
variable [Zoom]

instance : Reps (Screw K) (Screw ℝ) where
  Reads c r := Reads c.a r.a ∧ Reads c.b r.b
  exists_reads c := ⟨⟨rep c.a, rep c.b⟩, Reads.rep c.a, Reads.rep c.b⟩
  unique h k := Screw.ext (h.1.uniq k.1) (h.2.uniq k.2)
  congr h e := ⟨h.1.congr (e.mono (congrArg Screw.a)), h.2.congr (e.mono (congrArg Screw.b))⟩

lemma reads_iff (c : Screw K) (r : Hy (Screw ℝ)) :
    Reads c @r ↔ Reads c.a r.a ∧ Reads c.b r.b := Iff.rfl

/-- Screw specified from moderate real parameters. -/
def read (r : Hy (Screw ℝ)) : Screw K :=
  ⟨K.of r.a, K.of r.b⟩

lemma reads_read {r : Hy (Screw ℝ)} (ha : Moderate r.a) (hb : Moderate r.b) :
    Reads (read @r) @r :=
  ⟨ha.reads, hb.reads⟩

/-- Bounds used for both map and inverse. -/
structure Mild (c : Screw K) : Prop where
  a : ExactPrice 0 c.a
  b : Price 0 c.b

def Close (p : ℝ) (c d : Screw K) : Prop :=
  Price p (c.a - d.a) ∧ Price p (c.b - d.b)

end
end Screw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
