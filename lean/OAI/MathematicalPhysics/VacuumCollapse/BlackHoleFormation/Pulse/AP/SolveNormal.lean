module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveUniqueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PlaneAt

/-! # Causality tests for AP normals -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {φ : Pt → ℝ} {p : Pt} {a b : ℝ}

lemma D_real_covector (e : ℝ) (hf : DifferentiableAt ℝ φ p) :
    D e (fun q => (φ q : ℂ)) p =
      covector e (fun i => fderiv ℝ φ p (leg p i)) := by
  change D e (Complex.ofRealCLM ∘ φ) p = _
  unfold D
  rw [(Complex.ofRealCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv]
  rfl

lemma PlaneAt.row (h : PlaneAt φ p a b) (e : ℝ) :
    D e (fun q => (φ q : ℂ)) p = quad (a : ℂ) 0 0 b := by
  rw [D_real_covector e h.diff]
  simp [h.fd, covector, leg, dv, dw, Pt.v, Pt.w]

/-- Speed test works for either orientation and includes v normals. -/
lemma PlaneAt.outNormal
    {e : ℝ} {l : Pt → ℝ} {s : Pt → State} {σ : ℝ}
    (h : PlaneAt φ p a b) (hl : 0 < l p) (hσ : σ ≠ 0)
    (hb : 0 ≤ σ * b)
    (hf : 0 ≤ σ * (a + b * (s p).speed p.w (l p))) :
    OutNormal e l s σ p φ := by
  let z := (s p).Z p.w 3
  let y := a * (l p)⁻¹ + b * ((s p).Y p.w (l p) 3).re
  have hdet : 0 ≤ σ * (y - b * Complex.normSq z) := by
    have : σ * (y - b * Complex.normSq z) * l p =
        σ * (a + b * (s p).speed p.w (l p)) := by
      unfold y z State.speed
      field_simp
      ring
    exact nonneg_of_mul_nonneg_left (this.symm ▸ hf) hl
  rw [OutNormal, h.row]
  simp only [State.Causal, quad_3, Complex.ofReal_re, State.pair_Y_v, State.pair_Z_v,
    Complex.normSq_mul, Complex.normSq_ofReal]
  change 0 ≤ σ * b ∧ 0 ≤ σ * y ∧ b * b * Complex.normSq z ≤ b * y
  refine ⟨hb, ?_, ?_⟩
  · convert! add_nonneg hdet (mul_nonneg hb (Complex.normSq_nonneg z)) using 1
    ring
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hσ)
    convert mul_nonneg hb hdet using 1; ring

variable {e : ℝ} {l : Pt → ℝ} {s : Pt → State} {d : ℝ}

lemma PlaneAt.out_v (h : PlaneAt φ p 1 0) (hl : 0 < l p) :
    OutNormal e l s 1 p φ :=
  h.outNormal hl one_ne_zero (by simp) (by simp)

lemma PlaneAt.out_graph (h : PlaneAt φ p (-d) 1) (hl : 0 < l p)
    (hd : d ≤ (s p).speed p.w (l p)) :
    OutNormal e l s 1 p φ :=
  h.outNormal hl one_ne_zero (by simp)
    (by rwa [one_mul, one_mul, add_comm, ← sub_eq_add_neg, sub_nonneg])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
