module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualBrick
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# The slab Green identity

Coordinate volume, primal clock on both arguments. We use the convention

`⟨Lu,v⟩ - ⟨u,L*v⟩ = flux(u,v) | endpoints`.

The delay term does not contribute to the flux **at seam times**,
since the delay windows do not cross them.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization MeasureTheory SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I]

namespace SmoothBranching.WJ.LC

def current (l : Ground (LC I ℝ)) (t : ℝ) (x : V 3) (i : Fin 4) :
    Jet1 (I → ℝ) →ₗ[ℝ] Jet1 (I → ℝ) →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun u v =>
    (∑ j, (l t x).a i j * (u.1 ⬝ᵥ v.2 j - u.2 j ⬝ᵥ v.1)) -
    remainder l t x i *ᵥ u.1 ⬝ᵥ v.1) ?_ ?_ ?_ ?_
  all_goals intros; simp [Matrix.mulVec_add, Matrix.mulVec_smul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm] <;> abel

/-- Read spatial jet (and time component from the velocity). -/
def spatial (x : V 3) :
    Phase (I → ℝ) →ₗ[ℝ] Jet1 (I → ℝ) :=
  total (fun p => DifferentiableAt ℝ p.1 x) (fun p =>
    (p.1 x, Fin.cases (p.2 x) (fun i => pd i p.1 x)))

def flux (l : Ground (LC I ℝ)) (t : ℝ) :
    Phase (I → ℝ) →ₗ[ℝ] Phase (I → ℝ) →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun p q =>
    integralL (volume.restrict cube) fun x =>
      current l t x 0 (spatial x p) (spatial x q)) ?_ ?_ ?_ ?_
  all_goals intros; first | rw [← map_add] | rw [← map_smul]
  all_goals congr 1; ext; simp

end SmoothBranching.WJ.LC

namespace Stabilization
open SmoothBranching

/-- Coordinate pairing against formally transposed local operators.
The relation `(l t x).a.IsSymm` is only needed on the slab. -/
class FluxAPI : Prop where
  wave {I : Type} [Fintype I] [DecidableEq I]
      {l : Ground (LC I ℝ)} {a b : ℝ} {u v : Ground (I → ℝ)}
      (h : a < b)
      (lc : l.Class 2 (Icc a b)) (lp : l.Per (Icc a b))
      (sym : ∀ t ∈ Icc a b, ∀ x, (l t x).a.IsSymm)
      (hu : u.Class 2 (Icc a b)) (up : u.Per (Icc a b))
      (hv : v.Class 2 (Icc a b)) (vp : v.Per (Icc a b)) :
      brickPair a b (LC.run l u) v = brickPair a b u (LC.run (LC.formal l) v) +
        (LC.flux l b (u.pair b) (v.pair b) - LC.flux l a (u.pair a) (v.pair a))

  flux_periodic {I : Type} [Fintype I] [DecidableEq I] {l : Ground (LC I ℝ)} {P : ℝ}
      (lp : Function.Periodic l P) :
      Function.Periodic (LC.flux l) P

  feedback {I : Type} [Fintype I]
      {d : Delay I} {a b : ℝ} {u v : Ground (I → ℝ)}
      (h : a < b)
      (window : d.count ≠ 0 → 0 < d.span ∧ ∃ pad > 0, d.Timed pad)
      (left : d.count ≠ 0 → ∃ n : ℤ, a = n * d.span)
      (right : d.count ≠ 0 → ∃ n : ℤ, b = n * d.span)
      (sensor : ∀ i < d.count, (d.sensor i).Class 1 (Icc a b))
      (per : ∀ i < d.count, (d.sensor i).Per (Icc a b))
      (sender : ∀ i < d.count, (d.sender i).Class 0 (Icc a b))
      (hu : u.Class 1 (Icc a b)) (up : u.Per (Icc a b))
      (hv : v.Class 0 (Icc a b)) :
      brickPair a b (d.act u) v = brickPair a b u (d.formal v)

end Stabilization

end
end

end OAI.MathematicalPhysics.VacuumCollapse
