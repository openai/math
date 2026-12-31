module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.TwoLayer
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.ArrayGauge
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.DifferentialSecond
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionEvalGauges

/-!
# Primitive array operators as two layers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat.Rf
open scoped ComplexConjugate

variable {Y : Mfd 3} [Pack Y] {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] [Turns E] [Body E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axis F] [Turns F] [Body F]

variable [FIO.API] [DeliveryAPI] (a : Auxiliary Y)

public lemma Fiber.Natural.twoLayer {f : E → F} (h : Natural f) :
    TwoLayer (a.bundle E) (a.bundle F) 0 (fun _ => onFiber f)
      (fun _ _ => mtx f) 0 := by
  refine TwoLayer.matrix (realMatrix_mtx f) ?_
  intro i j x h'
  rw [a.cmat_bundle, a.cmat_bundle, mtx_mul (rotate _).isLinear, mtx_mul h.linear]
  exact congrArg mtx (funext (h.turn _ (a.rot_overlap (h'.mono Rad.buffer.lt_one.le))))

variable [QTAPI]

public lemma WellGauged.twoLayer {g : Mat 4 4 → V 3 → MatC E F} (h : WellGauged g) :
    TwoLayer (a.bundle E) (a.bundle F) 0 (gauger a g) (a.eval g) 0 := by
  refine TwoLayer.compress (.quant (h.homGood a) (.of_forall (h.conj a))) ?_ (h.synced a Rad.buffer.lt_one.le)
  intro t x ξ hξ
  simpa using (h.conj a t x (-ξ) (neg_ne_zero.mpr hξ)).symm

variable {a}

public lemma FirstOrder.Symbolic.twoLayer {D : FirstOrder E F} (h : D.Symbolic a) :
    TwoLayer (a.bundle E) (a.bundle F) 1 (D.op a) D.principal D.next :=
  TwoLayer.compress h.second_raw (fun _ _ _ _ => h.parity ..) (fun t => h.synced t Rad.buffer_ok)

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
