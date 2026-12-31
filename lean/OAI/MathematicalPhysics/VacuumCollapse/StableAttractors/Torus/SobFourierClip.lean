module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod

/-! Clipping Fourier syntheses. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open Set MeasureTheory

/-- L²-small representative from energy density majorant on the region. -/
public theorem small_rep_energy {n : ℕ} {v : D n} (hv : Summable v)
    {d : Set (X n)} {r : ℝ} (hr : 0 ≤ r)
    {f : X n → ℝ} (hi : Integrable f (μ n)) (hn : ∀ x, 0 ≤ f x)
    (hb : ∫ x, f x ∂μ n ≤ r^2)
    (h : ∀ x ∈ cell d ∩ cube n, ‖syn v x‖ ^ 2 ≤ f x) :
    ∃ w, EqIn w v d ∧ (tor n).Bd 0 w r := by
  let g := (cell d).indicator (syn v)
  have hm : MemLp g 2 (μ n) :=
    (memLp_μ (continuous_syn hv) _).indicator (isOpen_cell d).measurableSet
  refine ⟨fc g, ?_, (bd_fc_iff hm).mpr (Real.sqrt_le_iff.mpr ⟨hr, ?_⟩)⟩
  · rw [← fc_syn hv]
    apply (eqIn_fc_iff (hm.integrable (by norm_num)) (integrable_μ (continuous_syn hv))).mpr
    exact .of_forall fun x hx => indicator_of_mem hx _
  · refine (integral_mono_ae (hm.integrable_norm_pow (by norm_num)) hi ?_).trans hb
    filter_upwards [ae_cube n] with x hx
    change ‖(cell d).indicator (syn v) x‖ ^ 2 ≤ f x
    by_cases e : x ∈ cell d
    · rw [indicator_of_mem e]
      exact h x ⟨e, hx⟩
    · rw [indicator_of_notMem e, norm_zero, sq, zero_mul]
      exact hn x

/-- If a continuous periodic representative is small on a region, clip it
to get an L²-small representative. -/
public theorem small_rep {n : ℕ} {v : D n} (hv : Summable v)
    {d : Set (X n)} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ d, ‖syn v x‖ ≤ r) :
    ∃ w, EqIn w v d ∧ (tor n).Bd 0 w r := by
  refine small_rep_energy hv hr (integrable_const (r^2)) (fun _ => sq_nonneg r) (by simp) ?_
  intro x hx
  apply pow_le_pow_left₀ (norm_nonneg _)
  obtain ⟨k, hk⟩ := hx.1
  rw [← per_syn v x k]
  exact h _ (interior_subset hk)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
