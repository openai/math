module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.FreeWaves
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.OutputReg

/-!
# Output identities on waves
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Stat.Rf
open SmoothBranching.Stat.Rf.F (root phi size normal)

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma wedgeK_join (t : ℝ) (ξ : V 3) (a : Frm E) :
    wedgeK (join t ξ) a = (t • tail a - long3 ξ (a 0), cross3 ξ (tail a)) :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

lemma wedgeK_mixed (t : ℝ) (ξ : V 3) (a : Frm E) :
    wedgeK (join t ξ) a = wedgeK (join 0 ξ) a + (t • tail a, 0) := by
  rw [wedgeK_join, wedgeK_join, zero_smul]
  exact Prod.ext (by simp only [Prod.fst_add, zero_sub]; abel) (add_zero _).symm

end

lemma waveE_one (m t n v) : waveE m 1 t n v 0 = polForm m n v := by
  rw [waveE, one_smul, show long4 _ (0 : V 4) = 0 from funext fun _ => smul_zero _, add_zero]

variable [LiftAPI] {m : Mat 4 4} {ξ : V 3} (hm : TimeFrame m) (hξ : ξ ≠ 0)
include hm hξ

lemma tors_wave (σ v) :
    tors m (pwSpin m σ ξ v, wedgeK (root m σ ξ) (pwLeg m σ ξ v)) = 0 := by
  have h := LiftAPI.waveE_lift m 1 (size m σ ξ) (F.normal_unit (σ := σ) hm hξ) v 0
  rw [F.freq_eq hm hξ, one_smul, waveE_one] at h
  exact h

lemma hWedge_wave (σ v) :
    hWedge (colegs m) (wedgeK (root m σ ξ) (pwSpin m σ ξ v)) = 0 := by
  have h := LiftAPI.kin_wave m (size m σ ξ) (F.normal_unit (σ := σ) hm hξ) v
  rw [F.freq_eq hm hξ] at h
  exact h

lemma hout_wave (σ v) :
    hout m (wedgeK (root m σ ξ) (pwSpin m σ ξ v)) = 0 := by
  rw [hout, hWedge_wave hm hξ, (lin_hread m).map_zero]

lemma hout_wave_sp [MaxwellAPI] (σ v) :
    hout m (wedgeK (join 0 ξ) (pwSpin m σ ξ v)) =
    -(phi m σ ξ • tail (pwSpin m σ ξ v), 0) := by
  rw [eq_neg_iff_add_eq_zero, ← hout_mixed hm, ← (lin_hout m).map_add,
    ← wedgeK_mixed, ← F.root_join, hout_wave hm hξ]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
