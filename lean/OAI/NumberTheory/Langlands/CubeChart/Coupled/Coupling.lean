module

public import OAI.NumberTheory.Langlands.CubeChart.Cube
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A pair of compatible charts

For example one chart may be specified by physical coordinates; the
other may be chosen as displacement frame. The condition is normalized
(requiring linear determinant of absolute value one). We use only a
first-order relation with quadratic error.
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.CubeChart

variable {H : Type} {d : ℕ} [Group H] [TopologicalSpace H]

/-- The exterior chart `C` is related to the interior chart `D`
by a volume-preserving linear equivalence, up to quadratic error. -/
structure Coupled (C D : CubeChart H d) : Prop where
  exterior : C.Local
  interior : D.Local
  shape : ∃ L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ),
    |LinearMap.det L.toLinearMap| = 1 ∧
    ∃ B > 0, ∀ᶠ g in 𝓝 1, ‖C.coord g - L (D.coord g)‖ ≤ B * ‖D.coord g‖ ^ 2

namespace Coupled

variable {C D : CubeChart H d}

lemma refl (h : C.Local) : Coupled C C :=
  ⟨h,h,.refl ..,by simp,1,one_pos,Eventually.of_forall fun _ => by simp⟩

lemma lip (h : C.Coupled D) :
    ∃ B > 0, ∀ᶠ g in 𝓝 1, ‖D.coord g‖ ≤ B * ‖C.coord g‖ := by
  obtain ⟨L,_,A,hA,r⟩ := h.shape
  let M := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K := ‖M‖ + 1
  have hK : 0 < K := by unfold K; positivity
  have t : Tendsto (fun g => K * A * ‖D.coord g‖) (𝓝 1) (𝓝 0) := by
    simpa using h.interior.tendsto_coord.norm.const_mul (K * A)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [r,t.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with g e s
  have l : ‖D.coord g‖ ≤ K * (A * ‖D.coord g‖ ^ 2 + ‖C.coord g‖) := by
    have r := M.le_opNorm (L (D.coord g))
    rw [show M (L (D.coord g)) = _ from L.symm_apply_apply _] at r
    rw [norm_sub_rev] at e
    apply r.trans (mul_le_mul (by dsimp [K]; linarith) ?_ (norm_nonneg _) hK.le)
    linarith [norm_sub_norm_le (L (D.coord g)) (C.coord g)]
  linarith [mul_le_mul_of_nonneg_right s.le (norm_nonneg (D.coord g))]

end Coupled
end OAI.NumberTheory.Langlands.CubeChart
