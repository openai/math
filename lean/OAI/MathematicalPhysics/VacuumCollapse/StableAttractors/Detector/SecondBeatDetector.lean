module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector.SecondDetector
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Bending

-- internal

/-!
# Local characterization of affine functions on the sky
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector

set_option autoImplicit false

open Filter Topology

/-- A smooth family of functions that vanish against every detector
(orthonormal off-diagonal Hessian test) has a smooth affine representation
locally on the unit sphere. -/
theorem sky_affine {x : X 4} {d : X 3} {f : X 4 × X 3 → ℝ}
    (hd : d ∈ shell 3)
    (hf : ∀ᶠ z in 𝓝 (x, d), CAt ⊤ f z)
    (hh : ∀ᶠ z in 𝓝 (x, d), ∀ s : Detector, s.d = z.2 → s.Good →
      s.test (fun v => f (z.1, v)) = 0) :
    ∃ a : X 4 → X 4, (∀ᶠ x' in 𝓝 x, CAt ⊤ a x') ∧
      ∀ᶠ z in 𝓝 (x, d), z.2 ∈ shell 3 → f z = a z.1 ⬝ᵥ X.cons 1 z.2 := /-impl-/ by
  apply Beat.shell_affine_near hd hf
  filter_upwards [hf, hh.eventually_nhds] with ⟨x, d⟩ hf h hd
  have r : CAt 3 (fun p => f (x, p)) d :=
    (hf.lower le_top).comp d (contDiffAt_const.prodMk contDiffAt_id)
  apply shell_affine_of_hessian le_rfl hd r
  have i : Tendsto (fun p => (x, p)) (𝓝[shell 3] d) (𝓝 (x, d)) :=
    (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
  filter_upwards [i.eventually h, self_mem_nhdsWithin] with p hp hm v w hv hw h
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain rfl | nv := eq_or_ne v 0
  · simp
  obtain rfl | nw := eq_or_ne w 0
  · simp
  have e := hp (p, ang v, ang w) rfl
    ⟨hm, ang_mem nv, ang_mem nw,
     by change p ⬝ᵥ ang v = _; simp [ang, dotProduct_smul, hv],
     by change p ⬝ᵥ ang w = _; simp [ang, dotProduct_smul, hw],
     by change ang v ⬝ᵥ ang w = _; simp [ang, smul_dotProduct, dotProduct_smul, h]⟩
  simp only [test, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Detector.d, b, c] at e
  rw [← len_smul_ang v, ← len_smul_ang w]
  rw [map_smul, map_smul, smul_apply, e, smul_zero, smul_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector
