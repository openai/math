module

public import OAI.NumberTheory.Beal.Sensor.NoiseProfile
public import OAI.NumberTheory.Beal.Profile.Laws
import OAI.NumberTheory.Beal.Sensor.Measure

/-! Capacities used in the cost proof. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {f g : ℝ → ℝ}

/-- Space taken up by a scalar profile. -/
def toll (I : Sector) (f : ℝ → ℝ) : Asymptotic L.U :=
  Asymptotic.mk L.U fun k => ∫ r, f r ∂(L.lab k.1).μ I (L.b k.1)

theorem len_win [L.WindowLaws] (I : Sector) (hf : Radial 0 f) :
    (L.win I .id 0 f).len = toll L I f := by
  simpa only [up_zero, Probe.cap_zero, sub_zero, LocalModel.μShape_id, toll] using
    L.win_cap_μ (I := I) (S := .id) hf

theorem toll_sub [Bose] (I : Sector) (hf : Radial 0 f) (hg : Radial 0 g) :
    toll L I f - toll L I g = toll L I (fun r => f r - g r) := by
  rw [toll, toll, ← mk_sub, toll]
  exact congrArg _ (funext fun _ =>
    (integral_sub (integral_ready _ _ _ hf) (integral_ready _ _ _ hg)).symm)

section Curve

variable [Bose] {N : ℕ} {c : Curve N}

theorem toll_resid [L.WindowLaws] (p : Cut) (hc : c.Valid) :
    (L.view p .id 0 c.full).defect (L.view p .id 0 c.cap) = toll L p.J c.resid := by
  rw [ScaledModel.view, ScaledModel.view, Probe.defect_focus _ _ _ p.le,
    Probe.defect_of_ge
      (L.win_mono hc.radial_cap hc.radial_full (fun r _ => c.cap_le_full r)),
    len_win _ _ hc.radial_full, len_win _ _ hc.radial_cap,
    toll_sub _ _ hc.radial_full hc.radial_cap]
  rfl

theorem toll_savings (I : Sector) (hc : c.Valid) :
    ∑ j, (toll L I (listen (c.level j) (c.slope j) c.full) -
      toll L I (listen (c.level j) (c.slope j) (c.comp j))) =
      toll L I c.resid := by
  have hf j := radial_listen (hc.level j) (hc.slope j) hc.radial_full
  have hg j := radial_listen (hc.level j) (hc.slope j) (hc.radial_comp j)
  simp only [toll_sub L I (hf _) (hg _)]
  unfold toll
  rw [← mk_sum]
  congr 1
  funext k
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((μ_ae_pos _ _ _).mono fun _ hr => hc.sum_savings hr)
  · exact fun j _ => (integral_ready _ _ _ (hf j)).sub (integral_ready _ _ _ (hg j))

end Curve

theorem slot_defect [L.WindowLaws] (p : Cut) (hf : Window 0 f) (hg : Window 0 g) :
    (L.view p .id 0 f).defect (L.view p .id 0 g) ≤
      const L.U (p.J.mass * ∫ r, |f r - g r| ∂logHaar) := by
  have hi : Integrable (fun r => f r - g r) logHaar := by
    simpa only [sub_zero] using hf.logIntegrable.sub' hg.logIntegrable
  have hp : Integrable (fun r => max (f r - g r) 0) logHaar :=
    hi.sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hp, Shape.card_id, Nat.cast_one, one_mul, const_le]
  refine mul_le_mul_of_nonneg_left (integral_mono hp hi.abs ?_) measureReal_nonneg
  exact fun _ => max_le (le_abs_self _) (abs_nonneg _)

end OAI.NumberTheory.Beal.Sensor
