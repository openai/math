module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary subpower sizes

Ordinary limits and logarithms. Also reexports the finite-quantifier `Ev` API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
public section
noncomputable section

open Filter Topology

theorem tendsto (K : Scale) : Tendsto @K.val curU atTop :=
  tendsto_atTop.mpr K.large

theorem Bd.of_tendsto {K : Scale} {E : Type*} [SeminormedAddCommGroup E]
    {x : ℋ E} {y : E} (h : Tendsto @x curU (𝓝 y)) : K.Bd 0 x := by
  have he : Ev (‖x‖ < ‖y‖ + 1) :=
    h.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine (K.const_bd (‖y‖ + 1)).mono_left ?_
  evt [he]
  exact he.le.trans (le_abs_self _)

theorem Mag.of_tendsto {K : Scale} {E : Type*} [NormedAddCommGroup E]
    {x : ℋ E} {y : E} (h : Tendsto @x curU (𝓝 y)) (hy : y ≠ 0) :
    K.Mag 0 x := by
  obtain ⟨r, rpos, hr⟩ := exists_between (norm_pos_iff.mpr hy)
  refine ⟨.of_tendsto h, (K.const_mag rpos.ne').lo.mono_left ?_⟩
  simpa only [Real.norm_of_nonneg rpos.le] using
    (show Ev (r ≤ ‖x‖) from h.norm.eventually (le_mem_nhds hr))

theorem log_tendsto (K : Scale) :
    Tendsto (fun i => Real.log (@K.val i)) curU atTop :=
  Real.tendsto_log_atTop.comp K.tendsto

theorem log_mag (K : Scale) : K.Mag 0 (Real.log K.val) := by
  constructor
  · intro c hc
    have he : Ev (‖Real.log K.val‖ ≤ 1 * ‖K.val ^ c‖) :=
      K.tendsto.eventually ((isLittleO_log_rpow_atTop hc).bound one_pos)
    evt [he]
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le c)] at he
  · have he : Ev (1 ≤ Real.log K.val) :=
      K.log_tendsto.eventually (eventually_ge_atTop 1)
    refine (K.const_mag (one_ne_zero (α := ℝ))).lo.mono_left ?_
    evt [he]
    rw [norm_one]
    exact he.trans (le_abs_self _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
