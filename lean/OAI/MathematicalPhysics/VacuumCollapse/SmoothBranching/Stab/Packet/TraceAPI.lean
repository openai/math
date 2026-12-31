module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.GeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs

/-!
# Regularity for the physical indicial model

Model after the conormal reduction in Hg3. A mild singularity is
possible at a hypersurface `b = 0`. The error on the right side is
much more regular: in particular, it and its tangential derivatives
are uniformly bounded in H^{1.03}.

* Classical representative off the surface. Transport along flow lines
  up to bounded error.
* If the representative is bounded at the terminal slice, deduce
  improved Sobolev regularity.

All objects standard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Set MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Weakly continuous path with uniform Sobolev bound. -/
def Path {I : Type} (T : Set ℝ) (s : ℝ) (x : ℝ → FSeq 3 I) : Prop :=
  (pg T fun _ => wg (vsob s)).mem x

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Scalar multiplication entrywise. -/
def multiply (a : V 3 → ℂ) : FOp 3 I I :=
  vmulOp fun x => a x • (1 : Matrix I I ℂ)

def actField (X : V 3 → V 3) : FOp 3 I I :=
  ∑ i, multiply (fun x => (X x i : ℂ)) ∘ₗ vdiffOp i

structure Tangent (b : ℝ → V 3 → ℝ) (X : ℝ → V 3 → V 3) : Prop where
  smooth : Smooth 100000 X
  field (t x) : grad (b t) x ⬝ᵥ X t x = 0

def cell : Set (V 3) := {x | ‖x‖ ≤ 1/2}

structure Singular (I : Type) where
  P : ℝ
  b : ℝ → V 3 → ℝ
  v : ℝ → V 3 → V 3
  L : ℝ → V 3 → Matrix I I ℂ
  y : ℝ → FSeq 3 I
  e : ℝ → FSeq 3 I
  z : ℂ

namespace Singular

variable (u : Singular I)

def T : Set ℝ := Icc 0 u.P

structure Good : Prop where
  pos : 0 < u.P
  reg_b : Smooth 110000 u.b
  seam_b : u.b u.P = u.b 0
  grad (t x) : u.b t x = 0 → grad (u.b t) x ≠ 0
  reg_v : Smooth 100000 u.v
  reg_L : Smooth 100000 u.L
  path : Path u.T (12/100) u.y
  weights (n : ℕ) : n ≤ 3 →
    Path u.T n fun t => multiply (fun x => (u.b t x : ℂ) ^ n) (u.y t)
  jump : Fits (vsob 3) (u.y u.P - u.z • u.y 0)
  ode : PathDerivOn u.T u.y fun t => vmulOp (u.L t) (u.y t) - actField (u.v t) (u.y t) + u.e t
  err : Path u.T (106/100) u.e
  err_weight : Path u.T 3 fun t => multiply (fun x => (u.b t x : ℂ) ^ 2) (u.e t)
  err_field {X} : Tangent u.b X → Path u.T (103/100) fun t => actField (X t) (u.e t)

structure Representative (w : ℝ → V 3 → I → ℂ) : Prop where
  per (t) : TPer (w t)
  cont : ContinuousOn (w u.P) {x | u.b u.P x ≠ 0}
  jump : ∃ C, ∀ x, u.b u.P x ≠ 0 → ‖w u.P x - u.z • w 0 x‖ ≤ C
  transport : ∃ C, ∀ t ∈ u.T, ∀ x : ℝ → V 3,
    HasDerivWithinAt x (u.v t (x t)) u.T t → u.b t (x t) ≠ 0 →
    ∃ e, ‖e‖ ≤ C ∧ HasDerivWithinAt (fun s => w s (x s))
      (u.L t (x t) *ᵥ w t (x t) + e) u.T t
  test {a : V 3 → ℂ} {f : V 3 → I → ℂ} :
    TPer a → ContDiff ℝ 10 a → TPer f → ContDiff ℝ 10 f →
    (∀ x ∈ tsupport f, u.b u.P x ≠ 0) →
    pair (multiply a (u.y u.P)) (vanalyze f) =
      ∫ x in cell, star (a x • w u.P x) ⬝ᵥ f x
  regularize : (∃ C, ∀ x, u.b u.P x ≠ 0 → ‖w u.P x‖ ≤ C) →
    Fits (vsob (29/100)) (u.y u.P)

end Singular

class TraceAPI : Prop where
  representative {I : Type} [Fintype I] [DecidableEq I] {u : Singular I} :
    u.Good → ∃ w, u.Representative w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet
