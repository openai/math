module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Shared
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymEnergy

/-!
# Energy estimate for a characteristic system on the spatial cylinder

This file gives an a priori estimate abstracted from dual AP. `System` describes
the error equations. Think of:

* u : rescaled connection errors;
* v : rescaled Bianchi remainder;
* z : small external fields (negative powers of `exp t`, parameters,
  jets of the leading homogeneous solution and model).

We treat the two wedges by the same estimate, changing a weight and
reversing the differential inequality in the late wedge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

def Wing.maxVPower : Wing → ℝ
  | .past => 0
  | .future => -(5/4)

namespace Entropy
open SmoothBranching

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Five complex null components. -/
abbrev V := Fin 5 → ℂ

abbrev MatrixV := V →L[ℝ] V

/-- Standard Euclidean dot product. -/
def vdot : V →L[ℝ] V →L[ℝ] ℝ :=
  PDE.piEnergy (Fin 5) (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

def skip (k : Fin 5) : MatrixV :=
  .pi (fun i => if i = k then 0 else .proj i)

/-- Projection onto the good components, 0 through 3. -/
def Gproj := skip 4

/-- Complementary projection, onto component 4. -/
def Bproj := ContinuousLinearMap.id ℝ V - Gproj

/-- Projection onto components 1 through 4. -/
def Tproj := skip 0

/-- Principal matrix on ∂x, with m the depth perturbation. -/
def normal (x : ℝ) (m : MatrixV) : MatrixV := Gproj + x • m

/-- Scalar action on the bad-bad block. -/
def Block (m : MatrixV) (r : ℝ) : Prop :=
  ∀ v, Bproj (m (Bproj v)) = r • Bproj v

def Admissible (m : MatrixV) : Prop :=
  PDE.IsSym vdot m ∧ ∃ r, Block m r

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def dx (f : Pt → E) (p : Pt) : E := fderiv ℝ f p ((0,1),0)
def dt (f : Pt → E) (p : Pt) : E := fderiv ℝ f p ((1,0),0)

def d₁ (f : Pt → E) (p : Pt) : E := fderiv ℝ f p (0,AP.horiz p.q)
def d₂ (f : Pt → E) (p : Pt) : E := fderiv ℝ f p (0,Complex.I • AP.horiz p.q)

section
variable (U Z : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure System where
  wing : Wing
  mat : ℝ × U × Z → MatrixV
  c₁ : ℝ × U × Z → MatrixV
  c₂ : ℝ × U × Z → MatrixV
  vv : ℝ × U × Z → MatrixV
  vu : ℝ × U × Z → (U →L[ℝ] V)
  uv : ℝ × U × Z → (V →L[ℝ] U)
  uu : ℝ × U × Z → (U →L[ℝ] U)

structure Fields where
  u : Pt → U
  v : Pt → V
  z : Pt → Z
  ru : Pt → U
  rv : Pt → V
end

variable {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def Fields.point (f : Fields U Z) (p : Pt) := (p.x,f.u p,f.z p)

def FlatSmooth (f : ℝ × U × Z → E) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) (7/5), ContDiffAt ℝ ∞ f (x,0,0)

def reaction (w : Wing) := (w.κ : ℝ)/16-3

structure System.Ok (S : System U Z) : Prop where
  mat : FlatSmooth S.mat
  c₁ : FlatSmooth S.c₁
  c₂ : FlatSmooth S.c₂
  vv : FlatSmooth S.vv
  vu : FlatSmooth S.vu
  uv : FlatSmooth S.uv
  uu : FlatSmooth S.uu
  principal : ∀ y, Admissible (S.mat y) ∧ Admissible (S.c₁ y) ∧ Admissible (S.c₂ y)
  mat_base : ∀ x ∈ Set.Icc (0 : ℝ) (7/5), S.mat (x,0,0) = (1-x/2) • Tproj
  damp : ∀ v, S.vv (0,0,0) (Bproj v) = reaction S.wing • Bproj v

def DegZero {F : Type} (g : Pt → F) (p : Pt) : Prop :=
  ∀ r : ℝ, 0 < r → g (p.1,r • p.2) = g p

structure System.Law (S : System U Z) (f : Fields U Z) (p : Pt) : Prop where
  cu : ContDiffAt ℝ ∞ f.u p
  cv : ContDiffAt ℝ ∞ f.v p
  cz : ContDiffAt ℝ ∞ f.z p
  cru : ContDiffAt ℝ ∞ f.ru p
  crv : ContDiffAt ℝ ∞ f.rv p
  hu : DegZero f.u p
  hv : DegZero f.v p
  eq_u :
    let y := f.point p
    dx f.u p = S.uu y (f.u p) + S.uv y (Gproj (f.v p) + p.x • Bproj (f.v p)) + f.ru p
  eq_v :
    let y := f.point p
    normal p.x (S.mat y) (dx f.v p) + Tproj (dt f.v p) + S.c₁ y (d₁ f.v p) + S.c₂ y (d₂ f.v p) =
      S.vv y (f.v p) + S.vu y (f.u p) + f.rv p

/-- Projection measured on the initial slice. -/
def control : Wing → MatrixV
  | .past => Gproj
  | .future => .id ℝ V

/-- Exposed consequences: conormal jets at positive x. -/
def Bounds (w : Wing) (b : Hy Box) (f : Hy (Bool → Fields U Z)) (d A : Hy ℝ) (m : ℕ) : Prop :=
  ∀ p : Hy Pt, Ev (b.Within w p ∧ p.Regular ∧ 0 < p.x) →
    Twin d m A (fun i z => (f i).u (p.zoom z)) p ∧
    Twin d m (A * p.x ^ w.maxVPower) (fun i z => (f i).v (p.zoom z)) p

/-- Uniform a priori hypotheses for two solutions. `A` controls the size of
external sources ru,rv and boundary data, `d` the relative cost for their difference.
`η` controls remaining small coefficients, no relation with `A`.

As a persistence variant for the past wing, we allow a larger cost
`M` on the left boundary and in the output if lower orders are
already controlled by `A`. -/
structure Input (S : System U Z) (b : Hy Box) (f : Hy (Bool → Fields U Z))
    (d A η M : Hy ℝ) (k : ℕ) : Prop where
  ok : S.Ok
  box : Ev (b.Ok S.wing ∧ 0 ≤ b.lo)
  d_ne : Ev (d ≠ 0)
  A_pos : Ev (0 < A)
  A_small : A ≺ 1
  η_small : η ≺ 1
  law : Ev (∀ i p, b.Within S.wing p → S.Law (f i) p)
  sources : ∀ p : Hy Pt, Ev (b.Within S.wing p ∧ p.Regular) →
    Twin d k η (fun i => (f i).z) p ∧
    Twin d k (A * σ p.t) (fun i => (f i).ru) p ∧
    Twin d k (A * σ p.t) (fun i => (f i).rv) p
  base : ∀ p : Hy Pt, Ev (b.Within S.wing p ∧ p.Regular ∧ p.x = S.wing.base) →
    Twin d k (A * σ p.t) (fun i z => (f i).u (p.freeze z)) p ∧
    Twin d k (A * σ p.t) (fun i z => control S.wing ((f i).v (p.freeze z))) p

  left : S.wing = .past → ∀ p : Hy Pt, Ev (b.Within S.wing p ∧ p.Regular ∧ p.t = b.lo) →
    Twin d k M (fun i z => (f i).v (p.zoom z)) p
  major : Ev (A ≤ M)
  low : Ev (M = A) ∨ (S.wing = .past ∧ Bounds S.wing b f d A (k/2+1))

/-- The conormal jet estimate. Room in n for
three angular/time derivatives (Sobolev), one difference, one good-component
derivative (past wedge), and for controlling low orders by Sobolev. -/
class Theory : Prop where
  estimate : ∀ {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : System U Z} {b f d A η M n m}, Input S b f d A η M n →
      8 ≤ n → m+5 ≤ n → Bounds S.wing b f d M m

end Entropy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
