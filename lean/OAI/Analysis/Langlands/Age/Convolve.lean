module

public import OAI.Analysis.Langlands.Age.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact convolutions

In particular they are ages, continuous and compact.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

section conv

variable {F J : TimeGroup G → ℝ}

def conv (F J : TimeGroup G → ℝ) (z : TimeGroup G) : ℝ :=
  ∫ y, F y * J (y⁻¹ * z) ∂kappa G

theorem conv_integrable (hf : Integrable F (kappa G)) (mj : Measurable J)
    {B : ℝ} (hb : ∀ z, |J z| ≤ B) (z : TimeGroup G) :
    Integrable (fun y => F y * J (y⁻¹ * z)) (kappa G) := by
  refine (hf.abs.mul_const B).mono' (hf.aestronglyMeasurable.mul
    (mj.comp (measurable_inv.mul_const _)).aestronglyMeasurable) ?_
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem measurePreserving_inv_mul (z : TimeGroup G) :
    MeasurePreserving (fun y => y⁻¹ * z) (kappa G) (kappa G) :=
  (measurePreserving_mul_right _ _).comp (Measure.measurePreserving_inv _)

theorem conv_continuous [FirstCountableTopology G]
    (hf : Regular F) (hj : Regular J) : Continuous (conv F J) := by
  obtain ⟨B, -, hb⟩ := hj.bounded
  rw [continuous_iff_continuousAt]
  intro z
  refine continuousAt_of_dominated (Eventually.of_forall fun _ =>
    (conv_integrable hf.integrable hj.measurable hb _).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun y => ?_)
    (hf.integrable.abs.mul_const B) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  · exact ((measurePreserving_inv_mul z).quasiMeasurePreserving.ae hj.ae_cont).mono
      fun y h => continuousAt_const.mul <|
        h.comp (f := fun z => y⁻¹ * z) (continuousAt_const.mul (continuousAt_id' _))

theorem conv_bounded (hf : Regular F) (hj : Regular J) :
    ∃ C, 0 ≤ C ∧ ∀ z, |conv F J z| ≤ C := by
  obtain ⟨B, hB, hb⟩ := hj.bounded
  refine ⟨∫ y, |F y| * B ∂kappa G, integral_nonneg fun _ =>
    mul_nonneg (abs_nonneg _) hB, fun z => ?_⟩
  rw [conv, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hf.integrable.abs.mul_const B)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))

def PathLip {E : Type*} [NormedAddCommGroup E] (F : TimeGroup G → E) : Prop :=
  ∀ P : Path G, ∃ B, 0 ≤ B ∧ ∀ t a s z,
    |t| ≤ 1 → ‖F (shift P t a s z) - F z‖ ≤ B * |t|

theorem conv_pathLip (hf : Regular F) (hj : Regular J) : PathLip (conv F J) := by
  obtain ⟨C, hC, hc⟩ := hf.bounded
  obtain ⟨D, -, hd⟩ := hj.bounded
  intro P
  obtain ⟨B, hB, hb⟩ := hj.modulus P
  refine ⟨C * B, mul_nonneg hC hB, fun t a s z ht => ?_⟩
  obtain ⟨b, e⟩ : ∃ b, ∀ y, y⁻¹ * shift P t a s z = shift P t b true (y⁻¹ * z) := by
    cases s
    · exact ⟨z⁻¹ * a, fun _ => by simp [shift, mul_assoc]⟩
    · exact ⟨a, fun _ => by simp [shift, mul_assoc]⟩
  have hi := conv_integrable hf.integrable hj.measurable hd
  rw [mul_assoc, conv, conv, ← integral_sub (hi _) (hi _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb t b true ht) hC)
  have hint := int_delta hj.integrable P t b true
  have hp := measurePreserving_inv_mul z
  rw [← int_mp hp hint.aestronglyMeasurable, ← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((hp.integrable_comp_of_integrable hint).const_mul C)
    (ae_of_all _ fun y => by
      rw [← mul_sub, e, norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hc y) (norm_nonneg _))

end conv

theorem regular_of_pathLip {F : TimeGroup G → ℝ}
    (hf : Measurable F) (hae : ∀ᵐ z ∂kappa G, ContinuousAt F z)
    (hb : ∃ C, 0 ≤ C ∧ ∀ z, |F z| ≤ C)
    (hc : ∃ R, ∀ z, R < |z.1.toAdd| → F z = 0) (hl : PathLip F) : Regular F := by
  obtain ⟨C, hC, hb⟩ := hb
  obtain ⟨R, hc⟩ := hc
  let u := fun z : TimeGroup G => Real.exp R * Real.exp (-|z.1.toAdd|)
  have hu (z) : 0 ≤ u z := by dsimp [u]; positivity
  have hint : Integrable u (kappa G) := by
    apply Integrable.const_mul
    simpa using integrable_exp (G := G) zero_lt_one
  have hu1 (z) (hz : F z ≠ 0) : 1 ≤ u z := by
    unfold u
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [le_of_not_gt (mt (hc z) hz)]
  refine ⟨hf, hae, ⟨C * Real.exp R, by positivity, fun z => ?_⟩, fun P => ?_⟩
  · by_cases hz : F z = 0
    · rw [hz, abs_zero]; positivity
    · rw [mul_assoc]
      exact (hb z).trans (le_mul_of_one_le_right hC (hu1 z hz))
  · obtain ⟨B, hB, hl⟩ := hl P
    have hi : 0 ≤ ∫ z, u z ∂kappa G := integral_nonneg hu
    refine ⟨_, mul_nonneg (add_nonneg hi hi) hB, fun t a s ht => ?_⟩
    have hp := shift_preserving P t a s
    have hint' := hp.integrable_comp_of_integrable hint
    calc
      _ ≤ ∫ z, (u (shift P t a s z) + u z) * (B * |t|) ∂kappa G := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((hint'.add hint).mul_const _) (ae_of_all _ fun z => ?_)
        dsimp
        by_cases hx : F (shift P t a s z) = 0 ∧ F z = 0
        · rw [hx.1, hx.2, sub_self, abs_zero]
          exact mul_nonneg (add_nonneg (hu _) (hu _)) (by positivity)
        · refine (hl t a s z ht).trans (le_mul_of_one_le_left (by positivity) ?_)
          rcases not_and_or.mp hx with hx|hx
          · exact (hu1 _ hx).trans (le_add_of_nonneg_right (hu _))
          · exact (hu1 _ hx).trans (le_add_of_nonneg_left (hu _))
      _ = _ := by
        unfold Function.comp at hint'
        rw [integral_mul_const, integral_add hint' hint,
          int_mp hp hint.aestronglyMeasurable, mul_assoc]

variable {f g : Age G}

theorem signal_conv (f g : Age G) : signal (conv f g) = conv f.sig g.sig := by
  ext z
  change rt z * (∫ y, f y * g (y⁻¹ * z) ∂kappa G) = _
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : rt z = rt y * rt (y⁻¹ * z) := by rw [← rt_mul, mul_inv_cancel_left]
  dsimp only
  rw [sig_apply, sig_apply, h]
  ring

theorem exists_mul_of_conv_ne {f g : TimeGroup G → ℝ} {z} (hz : conv f g z ≠ 0) :
    ∃ x y, f x ≠ 0 ∧ g y ≠ 0 ∧ z = x * y := by
  by_contra! h
  apply hz
  unfold conv
  rw [← show (∫ _ : TimeGroup G, (0 : ℝ) ∂kappa G) = 0 from integral_zero ..]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_contra hx
  exact h _ _ (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx) (by simp)

private theorem conv_compact (hf : f.Compact) (hg : g.Compact) :
    ∃ R, ∀ z, R < |z.1.toAdd| → conv f.sig g.sig z = 0 := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun z hz => ?_⟩
  by_contra h
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_mul_of_conv_ne h
  have hxa : |x.1.toAdd| ≤ a := abs_le.mpr (not_not.mp (mt (ha.sig x) hx))
  have hyb : |y.1.toAdd| ≤ b := abs_le.mpr (not_not.mp (mt (hb.sig y) hy))
  exact not_le.mpr hz ((abs_add_le ..).trans (add_le_add hxa hyb))

variable [FirstCountableTopology G]

theorem coe_convolve (hf : f.Compact) (hg : g.Compact) :
    ⇑(f.convolve g) = conv f g := by
  have h : Regular (signal (conv f g)) := by
    rw [signal_conv]
    have hc := conv_continuous f.regular g.regular
    exact regular_of_pathLip hc.measurable (ae_of_all _ fun _ => hc.continuousAt)
      (conv_bounded f.regular g.regular) (conv_compact hf hg)
      (conv_pathLip f.regular g.regular)
  simp only [convolve]
  rw [dite_eq_left ⟨hf, hg, h⟩]
  rfl

theorem convolve_apply (hf : f.Compact) (hg : g.Compact) (z) :
    f.convolve g z = ∫ y, f y * g (y⁻¹ * z) ∂kappa G :=
  congrFun (coe_convolve hf hg) z

theorem sig_convolve (hf : f.Compact) (hg : g.Compact) :
    (f.convolve g).sig = conv f.sig g.sig := by rw [sig, coe_convolve hf hg, signal_conv]

theorem convolve_nonneg (hf : f.Compact) (hg : g.Compact)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) : 0 ≤ f.convolve g := by
  refine le_iff.mpr fun z => ?_
  rw [zero_apply, convolve_apply hf hg]
  exact integral_nonneg fun _ => mul_nonneg (le_iff.mp hf0 _) (le_iff.mp hg0 _)

theorem sig_convolve_pathLip (hf : f.Compact) (hg : g.Compact) :
    PathLip (f.convolve g).sig := by
  rw [sig_convolve hf hg]
  exact conv_pathLip f.regular g.regular

theorem continuous_convolve (hf : f.Compact) (hg : g.Compact) :
    Continuous (f.convolve g) := by
  rw [funext (f.convolve g).apply_eq, sig_convolve hf hg]
  exact (continuous_rt.inv₀ (fun _ => (rt_pos _).ne')).mul
    (conv_continuous f.regular g.regular)

theorem Compact.convolve (hf : f.Compact) (hg : g.Compact) : (f.convolve g).Compact := by
  obtain ⟨R, hR⟩ := conv_compact hf hg
  refine ⟨R, inPitch_iff_sig.mpr fun z hz => ?_⟩
  rw [sig_convolve hf hg]
  exact hR z (lt_of_not_ge fun h => hz (abs_le.mp h))

end OAI.Analysis.Langlands.Age
