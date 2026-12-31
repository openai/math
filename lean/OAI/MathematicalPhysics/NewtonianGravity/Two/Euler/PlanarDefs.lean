module

public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PortDefs

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple ContinuousLinearMap
open scoped ComplexConjugate

/-! ## Frames -/

/-- Identify complex coordinates and the Cartesian physical plane. -/
@[no_expose] def cart : ℂ ≃ₗᵢ[ℝ] V 2 := Complex.orthonormalBasisOneI.repr

@[simp] theorem cart_zero (z) : cart z 0 = z.re := by
  rw [cart]
  exact congrFun (Complex.orthonormalBasisOneI_repr_apply z) 0

@[simp] theorem cart_one (z) : cart z 1 = z.im := by
  rw [cart]
  exact congrFun (Complex.orthonormalBasisOneI_repr_apply z) 1

@[simp] theorem cart_re (x) : (cart.symm x).re = x 0 := by
  rw [← cart_zero, LinearIsometryEquiv.apply_symm_apply]

@[simp] theorem cart_im (x) : (cart.symm x).im = x 1 := by
  rw [← cart_one, LinearIsometryEquiv.apply_symm_apply]

/-- Componentwise conversion to split coordinates on the physical plane. -/
@[no_expose] def cartQ : (ℂ × ℂ) ≃L[ℝ] Q 2 :=
  cart.toContinuousLinearEquiv.prodCongr cart.toContinuousLinearEquiv

theorem cartQ_apply (z) : cartQ z = (cart z.1, cart z.2) := by
  exact Eq.refl _

theorem cartQ_symm_apply (q) : cartQ.symm q = (cart.symm q.1, cart.symm q.2) := by
  exact Eq.refl _

/-- Hermitian product (linear in second argument). -/
def herm (z v : ℂ × ℂ) : ℂ :=
  conj z.1 * v.1 + conj z.2 * v.2

/-- Cartesian Jacobi columns e, f (central and normal) and shape Hessian data.
The intended properties are in `Central`. -/
structure PFrame where
  m : M
  e : ℂ × ℂ
  f : ℂ × ℂ
  k₁ : ℝ
  k₂ : ℝ

namespace PFrame

variable (o : PFrame)

/-- Change of complex coordinates into split A. -/
@[no_expose] def push : (ℂ × ℂ) →L[ℝ] Q 2 :=
  let L : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
    (fst ..).smulRight o.e + (snd ..).smulRight o.f
  cartQ.toContinuousLinearMap.comp (L.restrictScalars ℝ)

theorem push_apply (z) : o.push z = cartQ (z.1 • o.e + z.2 • o.f) := by
  exact Eq.refl _

/-- Adjoint change of coordinates. -/
@[no_expose] def pull : Q 2 →L[ℝ] ℂ × ℂ :=
  let row (c : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℂ :=
    conj c.1 • fst .. + conj c.2 • snd ..
  ((row o.e).prod (row o.f)).comp cartQ.symm.toContinuousLinearMap

theorem pull_apply (q) :
    o.pull q = (herm o.e (cartQ.symm q), herm o.f (cartQ.symm q)) := by
  exact Eq.refl _

/-- Reference shape vector. -/
def full : Q 2 := o.push (1, 0)

def U : ℝ := Split.A.U o.m o.full

/-- Parabolic speed at the reference. -/
def b : ℝ := √(2 * o.U)

/-- Force linearization matrix in shape variables, divided by U. -/
def mat (z : ℂ) : ℂ := ⟨(o.k₁ - 1) * z.re, (o.k₂ - 1) * z.im⟩

/-- Orthonormal columns. -/
structure Unitary : Prop where
  ee : herm o.e o.e = 1
  ff : herm o.f o.f = 1
  ef : herm o.e o.f = 0

/-- Central configuration frame with diagonal shape Hessian in these axes. -/
structure Central : Prop where
  pos : o.m.Pos
  unitary : o.Unitary
  dom : o.full ∈ Split.A.domQ o.m
  accel : Split.A.accel o.m o.full = (-o.U) • o.full
  deriv (z : ℂ) :
    fderiv ℝ (Split.A.accel o.m) o.full (o.push (0, z)) =
      o.U • o.push (0, o.mat z)

/-- Real columns. -/
def IsReal : Prop := star o.e = o.e ∧ star o.f = o.f

end PFrame

/-! ## Cut variables -/

/-- The order is the imaginary pair, then the real pair:
((w.im,p.im),(w.re,p.re)). -/
abbrev W := Pair × Pair

namespace W

/-- Shape w. -/
def w (z : W) : ℂ := ⟨z.2.1, z.1.1⟩

/-- Transverse velocity variable p. -/
def p (z : W) : ℂ := ⟨z.2.2, z.1.2⟩

def pack (w p : ℂ) : W := ((w.im, p.im), (w.re, p.re))

@[simp] theorem w_pack (x y) : (pack x y).w = x := rfl

@[simp] theorem p_pack (x y) : (pack x y).p = y := rfl

@[simp] theorem pack_w_p (z : W) : pack z.w z.p = z := rfl

theorem ext {x y : W} (hw : x.w = y.w) (hp : x.p = y.p) : x = y := by
  rw [← pack_w_p x, hw, hp, pack_w_p]

/-- Linear regrouping of cut variables. -/
def equiv : W ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := (z.w, z.p)
    invFun v := pack v.1 v.2
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' a z :=
      Prod.ext (Complex.ext (Complex.smul_re a z.w).symm (Complex.smul_im a z.w).symm)
        (Complex.ext (Complex.smul_re a z.p).symm (Complex.smul_im a z.p).symm)
  }

theorem equiv_apply (z : W) : equiv z = (z.w, z.p) := rfl

theorem equiv_symm_apply (v) : equiv.symm v = pack v.1 v.2 := rfl

def wL : W →L[ℝ] ℂ := (fst ..).comp equiv.toContinuousLinearMap

def pL : W →L[ℝ] ℂ := (snd ..).comp equiv.toContinuousLinearMap

@[simp] theorem wL_apply (z : W) : wL z = z.w := rfl
@[simp] theorem pL_apply (z : W) : pL z = z.p := rfl

/-- Time reversal. -/
def rev (z : W) : W := ((z.1.1, -z.1.2), (z.2.1, -z.2.2))

/-- Reflection (use on real frames). -/
def mirror (z : W) : W := (-z.1, z.2)

end W

/-! ## The cuts

Notation convention:
* ρ > 0 has dimension (size)^(1/2).
* h, j are energy and angular momentum in physical units.
* H = h ρ², J = j / ρ are in units of this cut.

`future` for outgoing radial velocity (|X| increasing forwards),
`past` for incoming.
-/

namespace PFrame

variable (o : PFrame)

/-- Angular component of X' at unit scale. -/
def spin (J : ℝ) (z : W) : ℝ := J - (conj z.w * z.p).im

/-- Square of radial component. -/
def rad (H J : ℝ) (z : W) : ℝ :=
  2 * (Split.A.U o.m (o.push (1, z.w)) + H) - ‖z.p‖ ^ 2 - spin J z ^ 2

/-- X' at unit scale. -/
def vel (s : Side) (H J : ℝ) (z : W) : ℂ :=
  ⟨s.time √(o.rad H J z), spin J z⟩

/-- Valid cut domain. -/
structure On (ρ h j : ℝ) (z : W) : Prop where
  pos : 0 < ρ
  dom : o.push (1, z.w) ∈ Split.A.domQ o.m
  rad : 0 < o.rad (h * ρ ^ 2) (j / ρ) z

/-- Cut point, representative with zero yaw. -/
def cut (s : Side) (ρ h j : ℝ) (z : W) : Pt 2 :=
  (ρ ^ 2 • o.push (1, z.w),
   ρ⁻¹ • o.push (o.vel s (h * ρ ^ 2) (j / ρ) z, z.p))

end PFrame

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
