module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveEnergyAPI

/-! # Normals with no angular components -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- The differential has only v,w components (`a,b` respectively). -/
structure PlaneAt (φ : Pt → ℝ) (p : Pt) (a b : ℝ) : Prop where
  diff : DifferentiableAt ℝ φ p
  fd (q : Pt) : fderiv ℝ φ p q = a * q.v + b * q.w

namespace PlaneAt

variable {φ ψ : Pt → ℝ} {p : Pt} {a b c d : ℝ}

lemma v : PlaneAt Pt.v p 1 0 := by
  refine ⟨differentiableAt_fst.fst, fun q => ?_⟩
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fst.fderiv, one_mul, zero_mul, add_zero]
  rfl

lemma w : PlaneAt Pt.w p 0 1 := by
  refine ⟨differentiableAt_fst.snd, fun q => ?_⟩
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := p)).snd.fderiv, one_mul, zero_mul, zero_add]
  rfl

lemma const : PlaneAt (fun _ => a) p 0 0 := ⟨differentiableAt_const _, by simp⟩

lemma sub (h : PlaneAt φ p a b) (k : PlaneAt ψ p c d) :
    PlaneAt (fun q => φ q - ψ q) p (a - c) (b - d) := by
  refine ⟨h.diff.sub k.diff, fun q => ?_⟩
  rw [fderiv_fun_sub h.diff k.diff, sub_apply, h.fd, k.fd]
  ring

lemma v_sub_const : PlaneAt (fun q => q.v - a) p 1 0 := by
  simpa only [sub_zero] using (v (p := p)).sub (const (a := a))

lemma const_sub_v : PlaneAt (fun q => a - q.v) p (-1) 0 := by
  simpa only [sub_zero, zero_sub] using (const (a := a) (p := p)).sub v

lemma of_v {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f p.v) :
    PlaneAt (fun q => f q.v) p (deriv f p.v) 0 := by
  refine ⟨hf.comp p v.diff, fun q => ?_⟩
  change fderiv ℝ (f ∘ Pt.v) p q = _
  rw [(hf.hasDerivAt.hasFDerivAt.comp p v.diff.hasFDerivAt).fderiv]
  simp [v.fd, mul_comm]

lemma graph {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f p.v) :
    PlaneAt (fun q => q.w - f q.v) p (-deriv f p.v) 1 := by
  simpa only [sub_zero, zero_sub] using w.sub (of_v hf)

lemma neg_graph {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f p.v) :
    PlaneAt (fun q => f q.v - q.w) p (deriv f p.v) (-1) := by
  simpa only [sub_zero, zero_sub] using (of_v hf).sub w

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma symbol (h : PlaneAt φ p a b) (M : Fin 4 → Pt → E →L[ℝ] E) :
    Operator.symbol M p φ = a • M 0 p + b • M 3 p := by
  simp [Operator.symbol, h.fd, Fin.sum_univ_four, leg, Pt.v, Pt.w, dv, dw]

lemma symbol_graph (h : PlaneAt φ p (-d) 1) (M : Fin 4 → Pt → E →L[ℝ] E) :
    Operator.symbol M p φ = Operator.graph M p d := by
  rw [h.symbol, neg_smul, one_smul, add_comm]
  rw [Operator.graph, sub_eq_add_neg]

lemma depth (h : PlaneAt φ p a b) : fderiv ℝ φ p dw = b := by
  simp [h.fd, Pt.v, Pt.w, dw]

end PlaneAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
