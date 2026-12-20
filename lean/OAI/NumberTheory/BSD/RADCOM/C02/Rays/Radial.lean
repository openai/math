module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Shell
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Side

/-!
# Radial data and shells
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Fan MeasureTheory Set Dusk OAI.NumberTheory.RankCircuits.Momentum Filter
open scoped RealInnerProductSpace

abbrev radius (ι : Tilt) (q : Base) : ℝ := ⟪r ι, q⟫

/-- Pull profile onto radiusius. -/
abbrev up (ι : Tilt) (h : ℝ → ℝ) := h ∘ radius ι

/-- Nonnegative integrable radial profile on the positive half. -/
structure Radial (h : ℝ → ℝ) : Prop where
  nonneg (r) : 0 ≤ h r
  off {r} : r ≤ 0 → h r = 0
  meas : Measurable h
  int : Integrable h dR

namespace Radial
variable {h g : ℝ → ℝ}

lemma zero : Radial 0 :=
  ⟨fun _ => le_rfl, fun _ => rfl, measurable_const, integrable_zero ..⟩

lemma mul (a : Radial h) {t} (ht : 0 ≤ t) : Radial (fun r => t * h r) where
  nonneg r := mul_nonneg ht (a.nonneg _)
  off h := by rw [a.off h, mul_zero]
  meas := measurable_const.mul a.meas
  int := a.int.const_mul _

lemma max (a : Radial h) (b : Radial g) : Radial (fun r => max (h r) (g r)) where
  nonneg _ := le_max_of_le_left (a.nonneg _)
  off h := by rw [a.off h, b.off h, max_self]
  meas := a.meas.max b.meas
  int := a.int.sup b.int

lemma indicator (a : Radial h) {s} (hs : MeasurableSet s) : Radial (s.indicator h) where
  nonneg _ := indicator_nonneg (fun _ _ => a.nonneg _) _
  off hr := indicator_apply_eq_zero.mpr (fun _ => a.off hr)
  meas := a.meas.indicator hs
  int := a.int.indicator hs

lemma of_bound {s : Set ℝ} (hs : MeasurableSet s) (hs' : dR s < ⊤)
    (hp : s ⊆ Ioi 0)
    (meas : Measurable h) (nn : ∀ r, 0 ≤ h r) {c : ℝ} (bound : ∀ r ∈ s, h r ≤ c)
    (out : ∀ r, r ∉ s → h r = 0) : Radial h where
  nonneg := nn
  off hx := out _ (fun h => (not_lt.mpr hx) (hp h))
  meas := meas
  int := by
    have : IntegrableOn h s dR := by
      refine .of_bound hs' meas.aestronglyMeasurable c ?_
      filter_upwards [ae_restrict_mem hs] with r hr
      rw [Real.norm_of_nonneg (nn _)]
      exact bound _ hr
    have e : s.indicator h = h :=
      indicator_eq_self.mpr (fun x hx => by_contra fun hn => hx (out x hn))
    simpa only [e] using (integrable_indicator_iff hs).mpr this

lemma int_up [Density] (a : Radial h) (ι : Tilt) : Integrable (up ι h) (Λ Base) :=
  ((measurePreserving_r ι).integrable_comp a.int.aestronglyMeasurable).mpr a.int

lemma licit [Density] (a : Radial h) (ι : Tilt) : Licit (up ι h) := .of_int (a.int_up _)

end Radial

lemma ae_radius [Density] (ι : Tilt) (c : ℝ) : ∀ᵐ q ∂Λ Base, radius ι q ≠ c :=
  (measurePreserving_r ι).quasiMeasurePreserving.ae
    (show ∀ᵐ x ∂dR, x ≠ c by simp [ae_iff])

/-- Axial shell with base a. -/
def cone (p : Nat.Primes) (a : ℝ) (ι : Tilt) : Set Base :=
  {q | |radius ι q| ∈ Ioo a (p.val * a)}

lemma shell (p : Nat.Primes) {a : ℝ} (ha : 0 < a) (ι : Tilt) :
    Shell p (cone p a ι) :=
  ⟨_, norm_ne_zero_iff.mp ((norm_r ι).trans_ne one_ne_zero), _, ha, rfl⟩

lemma ang_aux (ι : Tilt) {q : Base} (hr : radius ι q ≠ 0) :
    (ang ι q).2 * |(ang ι q).1| = ⟪z ι, q⟫ :=
  div_mul_cancel₀ _ (abs_ne_zero.mpr hr)

lemma integral_radius {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    (∫ r in Ico a b, r ∂dR) = Real.log (b/a) := by
  rw [setIntegral_dR _ measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← integral_inv_of_pos ha (ha.trans_le hb), intervalIntegral.integral_of_le hb]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => by
    have hv := ha.trans hx.1
    field_simp)

lemma int_radius {a b : ℝ} (ha : 0 < a) : IntegrableOn (fun r => r) (Ico a b) dR := by
  refine .of_bound (dR_Ico_lt_top ha) measurable_id'.aestronglyMeasurable b ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_of_nonneg (ha.le.trans hx.1)]
  exact hx.2.le

end OAI.NumberTheory.BSD.RADCOM.Rays
