module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.DifferentialMask
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBase

/-!
# Operators for gauges and differentiation

Compressed onto the two blocks given by the packing projection and its
complement. For differentiation the operator has an exact action on
windowed data, `op_store`. See layer files for principal and subprincipal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Micro SmoothBranching.Stat.Rf

variable {Y : Mfd 3} [Pack Y] {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] [Turns E] [Body E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axis F] [Turns F] [Body F]

def gauger (a : Auxiliary Y) (g : Mat 4 4 → V 3 → MatC E F) (t : ℝ) :
    FOp 3 (Idx E) (Idx F) :=
  RF.compress (a.bundle E) (a.bundle F) (qt 0 (homCut (a.eval g t)))

namespace FirstOrder

def op (D : FirstOrder E F) (a : Auxiliary Y) (t : ℝ) : FOp 3 (Idx E) (Idx F) :=
  RF.compress (a.bundle E) (a.bundle F) (D.raw t)

variable [DeliveryAPI] {a : Auxiliary Y} {D : FirstOrder E F}

lemma Symbolic.op_store (h : D.Symbolic a) (t)
    {f} (hf : SectionAt a 0.5 f) (hd : a.Coh 0.5 (D.eval t f)) :
    D.op a t (store Y f) = store Y (D.eval t f) := by
  have hg : SectionAt a 0.5 (D.eval t f) := ⟨h.smoothPer_eval t hf.toSmoothPer, hd⟩
  simp only [op, RF.compress, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    hf.proj_store le_rfl, LinearMap.id_apply, map_sub, h.proj_raw_store t hf hd, hg.proj_store le_rfl]
  abel

lemma Good.op_store (h : D.Good a) (t) {f} (hf : SectionAt a 0.5 f) :
    D.op a t (store Y f) = store Y (D.eval t f) :=
  h.toSymbolic.op_store t hf (h.eval_coh t (by norm_num) hf.cd hf.coh)

end FirstOrder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
