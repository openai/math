module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Render stress in physical coordinates

With a brightness profile (as ensured when brightness transport
works), the stress equation in normalized densities is just the
physical Einstein equation with the corresponding matter tensor.
We spell out the conversion on both the matter term and the
residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false
@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg Matrix Gas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {x : V 4}

lemma Gas.stressTen_tensor {G : Ten ℝ} {U : Light}
    (hx : x ≠ 0) (hs : Sliced (mat G)) (hu : Profile 2 (U x)) :
    stressTen G (U x) =
      rad x ^ 2 • (raise G *ᵥ ten (tensor (mat G) (phys U x))) := by
  rw [stressTen_eq, stress_eq hs hx hu, raise_mulVec,
    mat_ten_of_isSymm (isSymm_tensor _ _), map_smul, map_smul, dvol,
    abs_of_neg hs.det_neg, pull, hs.isSymm.inv.eq]

lemma Gas.stressOf_tensor {g : Tensor} {U : Light}
    (hx : x ≠ 0) (hs : Sliced (met g x)) (hu : Profile 2 (U x)) :
    stressOf g U x =
      rad x ^ 2 • (raise (g x) *ᵥ ten (tensor (met g x) (phys U x))) := by
  rw [stressOf_apply g U hx]
  exact stressTen_tensor hx hs hu

lemma raised_tensor_zero_iff {G : Ten ℝ} (hx : x ≠ 0) (hd : (mat G).det ≠ 0)
    {A : Mat 4 4} (hs : A.IsSymm) :
    rad x ^ 2 • (raise G *ᵥ ten A) = 0 ↔ A = 0 := by
  rw [smul_eq_zero, or_iff_right (pow_ne_zero 2 (rad_eq_zero.not.mpr hx))]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, mulVec_zero]⟩
  have ht : ten A = 0 := mv_inj (raise_det hd) (by rw [h, mulVec_zero])
  rw [← mat_ten_of_isSymm hs, ht, map_zero]

variable [GeometryAPI] {y : Seed}

lemma stressOp_apply (hx : x ≠ 0) (hs : Sliced (met y.1 x)) (hc : ContDiffAt ℝ 2 y.1 x)
    (hp : Profile 2 (light y.1 (y.2 ^ 2) x)) :
    stressOp y x =
      rad x ^ 2 • (raise (y.1 x) *ᵥ ten
        (Coord.einstein (met y.1) x - tensor (met y.1 x) (phys (light y.1 (y.2 ^ 2)) x))) := by
  rw [stressOp, Pi.sub_apply, stressSeed, stressField, grav_einstein hx hs.det_ne hc,
    stressOf_tensor hx hs hp, map_sub, mulVec_sub, smul_sub]

variable [CurvatureAPI]

lemma stressOp_eq_zero_iff (hx : x ≠ 0) (hs : Sliced (met y.1 x)) (hc : ContDiffAt ℝ 2 y.1 x)
    (hp : Profile 2 (light y.1 (y.2 ^ 2) x)) :
    stressOp y x = 0 ↔
      Coord.einstein (met y.1) x = tensor (met y.1 x) (phys (light y.1 (y.2 ^ 2)) x) := by
  have hm : Coord.IsMetricAt 2 (met y.1) x := mat_isMetricAt hc hs.det_ne
  have he : (Coord.einstein (met y.1) x).IsSymm := hm.isSymm_ricci.sub (hs.isSymm.smul _)
  rw [stressOp_apply hx hs hc hp,
    raised_tensor_zero_iff hx hs.det_ne (he.sub (isSymm_tensor _ _)), sub_eq_zero]

lemma exactSeed_iff {α : ℝ} (hg : Good y.1) (hc : IsCd 2 y.1)
    (hp : ∀ x, Profile 2 (light y.1 (y.2 ^ 2) x)) :
    ExactSeed α y ↔ ∀ x ∈ region α,
      Coord.einstein (met y.1) x = tensor (met y.1 x) (phys (light y.1 (y.2 ^ 2)) x) :=
  forall_congr' fun x => forall_congr' fun hx =>
    stressOp_eq_zero_iff hx.1 (hg x hx.1) (hc.contDiffAt hx.1) (hp x)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
