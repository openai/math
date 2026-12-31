module

public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.NC.At

@[expose] public section
/-! ### Instance cache (optional)
Typeclass performance when working with real coordinates on Euclidean and
operator spaces. For standard canonical structures; instances definitionally
the same as usual. Enabled by opening the scope; like with `OAI.MathematicalPhysics.NewtonianGravity.FastNormed`
this may of course change elaboration.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.FastAng
open NC

noncomputable section
scoped instance (priority := 1001) vCoord (d : ℕ) : Coord (V d) :=
  inferInstance

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
scoped instance (priority := 1001) ng : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
scoped instance (priority := 1001) ns : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
scoped instance (priority := 1001) [Coord E] [Coord F] : Coord (E →L[ℝ] F) := inferInstance

end
end OAI.MathematicalPhysics.NewtonianGravity.FastAng
end
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastAng

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open scoped RealInnerProductSpace FastNormed
open ContinuousLinearMap

variable {d : ℕ}
variable {α : Type*} {m : Mode} {C : Ctx α}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}

theorem RunsR.vector {f : α → V d} (h : ∀ i, RunsR m C (fun a => f a i)) : RunsR m C f :=
  .toLp_pi (.pi h)

@[nc] theorem RunsR.axis (i : ℕ) : RunsR m C (fun _ => axis d i) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.axis
  split <;> nc

@[nc] theorem RunsR.wedge : RunsR m C (fun _ => @wedge d) := by
  refine .clm fun u hu => .clm fun v hv => .vector fun k => ?_
  simp only [wedge_apply]
  nc

theorem NCConst.wedge : NCConst (@wedge d) := by nc

@[nc] theorem RunsR.north : RunsR m C (fun _ => north d) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.north
  nc

@[nc] theorem RunsR.spin : RunsR m C (fun _ => @spin d) := by
  refine .clm fun u hu => .clm fun v hv => .vector fun i => ?_
  simp only [spin_apply]
  nc

@[nc] theorem RunsR.perp : RunsR m C (fun _ => perp) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.perp
  nc

local notation "End" => V d →L[ℝ] V d

@[nc] theorem RunsR.wedgeMap {R : α → End} (h : RunsR m C R) :
    RunsR m C (fun a => wedgeMap (R a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.wedgeMap
  nc

@[nc] theorem NCAt.wedgeMap {R : E → End} (h : NCAt R x) :
    NCAt (fun y => wedgeMap (R y)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.wedgeMap
  nc

@[nc] theorem RunsR.shortestRot {u v : α → V d} (hu : RunsR m C u) (hv : RunsR m C v)
    (h : Guarded C (fun a => ‖1 + ⟪u a, v a⟫‖)) :
    RunsR m C (fun a => shortestRot (u a) (v a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.shortestRot
  nc

@[nc] theorem NCAt.shortestRot {u v : E → V d} (hu : NCAt u x) (hv : NCAt v x)
    (h : 1 + ⟪u x, v x⟫ ≠ 0) :
    NCAt (fun y => shortestRot (u y) (v y)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.shortestRot
  nc

@[nc] theorem RunsR.cayleyRot {u : α → Biv d} (hu : RunsR m C u) :
    RunsR m C (fun a => cayleyRot (u a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.cayleyRot
  have h : Guarded C (fun a => ‖1 + ‖u a‖ ^ 2‖) :=
    (Guarded.const zero_lt_one).mono (Filter.Eventually.of_forall fun _ =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _))
  nc

@[nc] theorem NCAt.cayleyRot {u : E → Biv d} (hu : NCAt u x) :
    NCAt (fun y => cayleyRot (u y)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.cayleyRot
  have h : 1 + ‖u x‖ ^ 2 ≠ 0 := by positivity
  nc

theorem NCAt.vector {f : E → V d} (h : ∀ i, NCAt (fun y => f y i) x) : NCAt f x :=
  .toLp_pi (.pi h)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [Coord Y] [NCInner Y]
open InnerProductSpace (rankOne)

theorem RunsR.rankOne {u : α → X} {v : α → Y} (hu : RunsR m C u) (hv : RunsR m C v) :
    RunsR m C (fun a => rankOne ℝ (u a) (v a)) :=
  .clm fun _ hw => (hv.inner hw).smul hu

theorem NCAt.rankOne {u : E → X} {v : E → Y} (hu : NCAt u x) (hv : NCAt v x) :
    NCAt (fun y => rankOne ℝ (u y) (v y)) x :=
  .clm fun _ hw => (hv.inner (.const hw)).smul hu

set_option maxSynthPendingDepth 4 in
@[nc] theorem RunsR.rankOne_const :
    RunsR (E := X →L[ℝ] Y →L[ℝ] Y →L[ℝ] X) m C (fun _ => InnerProductSpace.rankOne ℝ) :=
  let L : X →L[ℝ] Y →L[ℝ] Y →L[ℝ] X := InnerProductSpace.rankOne ℝ
  show RunsR m C (fun _ => L) from .clm fun _ hu => .clm fun _ hv => hu.rankOne hv

variable [CompleteSpace Y]

omit [Coord Y] [NCInner Y] in
private theorem adj_coord (L : V d →L[ℝ] Y) (v : Y) (i : Fin d) :
    adjoint L v i = ⟪L (EuclideanSpace.single i 1), v⟫ := by
  rw [← adjoint_inner_right, EuclideanSpace.inner_single_left, map_one, one_mul]

@[nc 900] theorem RunsR.adjoint {L : α → V d →L[ℝ] Y} (h : RunsR m C L) :
    RunsR m C (fun a => adjoint (L a)) := by
  refine .clm fun _ hv => .vector fun i => ?_
  simp only [adj_coord]
  nc

@[nc 900] theorem NCAt.adjoint {L : E → V d →L[ℝ] Y} (h : NCAt L x) :
    NCAt (fun y => adjoint (L y)) x := by
  refine .clm fun _ hv => .vector fun i => ?_
  simp only [adj_coord]
  nc
end

@[nc] theorem RunsR.flipAxis (i) : RunsR m C (fun _ => flipAxis d i) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.flipAxis
  nc

@[nc] theorem RunsR.blockIncl (n k) : RunsR m C (fun _ => blockIncl n d k) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.blockIncl
  nc

@[nc] theorem RunsR.tailIncl : RunsR m C (fun _ => tailIncl d) := .blockIncl _ _

@[nc] theorem RunsR.planeIncl : RunsR m C (fun _ => planeIncl) := .blockIncl _ _

@[nc] theorem RunsR.unspin : RunsR m C (fun _ => @unspin d) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.unspin
  nc

@[nc] theorem RunsR.cayleyDen {R : α → End}
    (hR : RunsR m C R) :
    RunsR m C (fun a => cayleyDen (R a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.cayleyDen
  nc

@[nc] theorem NCAt.cayleyDen {R : E → End}
    (hR : NCAt R x) :
    NCAt (fun a => cayleyDen (R a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.cayleyDen
  nc

@[nc] theorem RunsR.cayleyInv {R : α → End}
    (hR : RunsR m C R)
    (h : Guarded C (fun a => ‖OAI.MathematicalPhysics.NewtonianGravity.cayleyDen (R a)‖)) :
    RunsR m C (fun a => cayleyInv (R a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.cayleyInv
  nc

@[nc] theorem NCAt.cayleyInv {R : E → End}
    (hR : NCAt R x)
    (h : OAI.MathematicalPhysics.NewtonianGravity.cayleyDen (R x) ≠ 0) :
    NCAt (fun a => cayleyInv (R a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.cayleyInv
  nc

@[nc] theorem RunsR.mkFrame {u : α → V d} {v : α → V d}
    (hu : RunsR m C u) (hv : RunsR m C v) :
    RunsR m C (fun a => mkFrame (u a) (v a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.mkFrame
  split <;> nc

@[nc] theorem NCAt.mkFrame {u : E → V d} {v : E → V d}
    (hu : NCAt u x) (hv : NCAt v x) :
    NCAt (fun a => mkFrame (u a) (v a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.mkFrame
  split <;> nc

end OAI.MathematicalPhysics.NewtonianGravity.NC
