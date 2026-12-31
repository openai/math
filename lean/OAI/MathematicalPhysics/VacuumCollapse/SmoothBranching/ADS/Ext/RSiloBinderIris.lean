module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderFan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.MoonAPI

/-!
# Making a slow aperture

Choose the aperture used on private disks. It must shrink slowly enough
both to work at no valuation cost and to allow a conclusion of capture
into an even narrower aperture in sufficiently small worlds. It must
fit inside the standard aperture that's used on the main iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section

open Ultra

private noncomputable abbrev concentration [Request] [Design] [Moment] : ℝ :=
  (ridgeRatio ^ 2)⁻¹

section
variable [Request] [Design] [Scene]

private theorem for_capture {δ : ℝ} (hp : 0 < δ) :
    Ev (δ⁻¹ ≤ concentration ∧ photonWidth ≤ δ) := by
  refine (log_infinite (-Real.log δ)).mono ?_
  intro u h
  have small : d ≤ δ :=
    (Real.log_le_log_iff d_pos hp).mp (neg_le_neg_iff.mp h)
  have gap : 2 ≤ S 300 :=
    Nat.succ_le_of_lt ((Nat.succ_le_of_lt Request.pos).trans_lt
      ((Slot.lt_step _).trans_le (S_start (by decide))))
  have r : ridgeRatio ≤ δ :=
    (Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
      ((le_div_iff₀ zero_lt_two).mpr
        (by rw [one_mul]; exact_mod_cast gap))).trans ((Real.rpow_one d).le.trans small)
  have sq : ridgeRatio ^ 2 ≤ ridgeRatio := by
    rw [sq]
    exact mul_le_of_le_one_right ridgeRatio_pos.le ridgeRatio_lt_one.le
  exact ⟨inv_anti₀ (pow_pos ridgeRatio_pos _) (sq.trans r),
    photonWidth_lt_ridgeRatio.le.trans r⟩

private noncomputable def gap [UIdx] : ℝ :=
  max (1 / (-Real.log d)) (RSky.slow concentration photonWidth)

private theorem safe [RSky.MoonTheory] {η : ℝ} (hp : 0 < η) :
    Ev (gap ≤ η ∧ RSky.captures concentration photonWidth gap) := by
  obtain ⟨δ,pos,h⟩ := RSky.MoonTheory.capture η hp
  filter_upwards [for_capture pos, log_infinite (1 / η)] with i e l
  obtain ⟨lo,hi,c⟩ := h concentration photonWidth e.1 photonWidth_pos e.2
  have hl := neg_pos.mpr (Real.log_neg d_pos d_lt_one)
  refine ⟨max_le ((div_le_iff₀ hl).mpr ?_) hi, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hp).mp l
  · intro x hx g hg a ha
    exact c x hx g hg a
      ((pow_le_pow_left₀ ((inv_nonneg.mpr (Real.sqrt_nonneg _)).trans lo)
        (le_max_right _ _) 3).trans ha)

end

variable [Request] [Design] [Forecast] [Block]

/-- Even the cubed slow aperture suffices for capture. -/
class Silo.Rain.ApertureSpec [Aperture] : Prop where
  captures : Ev (RSky.captures ((ridgeRatio ^ 2)⁻¹) photonWidth Aperture.slow)

theorem exists_aperture [RSky.MoonTheory] {η : ℝ} (hp : 0 < η) (ht : η < 1e-9) :
    ∃ a : Aperture, a.eta = η ∧
      @Aperture.Valid _ _ _ _ a ∧
      @Aperture.Perennial _ _ _ _ a ∧
      @Silo.Rain.ApertureSpec _ _ _ _ a := by
  let a : Aperture := ⟨η, hp, ht, fun [_] => min η gap⟩
  refine ⟨inferInstance, rfl, ⟨?_,?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · filter_upwards [safe hp] with i h
    exact ⟨(le_max_left _ _).trans (min_eq_right h.1).ge, min_le_left ..⟩
  · intro c pos
    filter_upwards [safe pos] with i h
    exact (min_le_right ..).trans h.1
  · intro i
    exact ⟨min_le_min le_rfl (le_max_left ..), min_le_left ..⟩
  · filter_upwards [safe hp] with i h
    change RSky.captures concentration photonWidth (min η gap)
    rw [min_eq_right h.1]
    exact h.2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
