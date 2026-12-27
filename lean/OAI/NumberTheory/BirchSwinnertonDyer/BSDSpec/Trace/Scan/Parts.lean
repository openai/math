module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Interval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Cake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Partial summation and weights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Sums MeasureTheory Filter
open scoped Topology ComplexConjugate
open Set Real

variable {ι : Type} {q : ι → ℕ} {c : ι → ℂ} {M : ℂ}
variable {a b : ℝ} {J : Set ℝ}
/-- Smooth weights with exponential decay, on the range we need. -/
structure ExpWeight (w w' : ℝ → ℂ) : Prop where
  m : Measurable w
  m' : Measurable w'
  deriv : ∀ t, log 2 ≤ t → HasDerivAt w (w' t) t
  cont' : ContinuousOn w' (Ici (log 2))
  decay : ∃ C > (0 : ℝ), ∀ t : ℝ, log 2 ≤ t →
    ‖w t‖ + ‖w' t‖ ≤ C * (1+t) * exp (-t)

namespace ExpWeight

variable {w w' : ℝ → ℂ} (h : ExpWeight w w')

lemma cont (h : ExpWeight w w') : ContinuousOn w (Ici (log 2)) :=
  fun t ht => (h.deriv t ht).continuousAt.continuousWithinAt

include h

lemma parts (g : GoodQ q) (ha : log 2 ≤ a) (k : Clip J a b) :
    disc q c M J w =
      disc q c M J 1 * w b - ∫ u in Icc a b, disc q c M (J ∩ Iic u) 1 * w' u := by
  let G u := (Iic u).indicator (fun _ => w' u)
  have sub : Icc a b ⊆ Ici (log 2) := fun _ ht => ha.trans ht.1
  have ftc : EqOn (fun t => w b - w t) (fun t => ∫ u in Icc a b, G u t) J := by
    intro t ht
    obtain ⟨l,r⟩ := k.sub ht
    have sub' : uIcc t b ⊆ Ici (log 2) := by
      rw [uIcc_of_le r]
      exact fun _ hu => (ha.trans l).trans hu.1
    dsimp only
    rw [show (fun u => G u t) = (Ici t).indicator w' by ext1; simp [G,indicator],
      setIntegral_indicator measurableSet_Ici,
      show Icc a b ∩ Ici t = Icc t b by ext; simp; constructor <;> grind,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le r,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => h.deriv _ (sub' hu))
        ((h.cont'.mono sub').intervalIntegrable)]
  have ms : Measurable (Function.uncurry G) := by
    convert (h.m'.comp measurable_fst).indicator (measurableSet_le measurable_snd measurable_fst)
      using 1
    ext1 ⟨u,t⟩; simp [G,indicator]
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cont'.mono sub)
  have bd : ∀ u ∈ Icc a b, ∀ t ∈ J, ‖G u t‖ ≤ C := fun u hu _ _ =>
    (norm_indicator_le_norm_self ..).trans (hc u hu)
  have iw : IntegrableOn w J := ((h.cont.mono sub).integrableOn_Icc).mono_set k.sub
  rw [show ∀ x y z : ℂ, x = y-z ↔ z = y-x by intros; constructor <;> intro h <;> rw [h] <;> abel, ← disc_const, ← k.disc_sub g (integrableOn_const k.finite) iw,
    disc_congr k.ms ftc, k.swap g G ms bd]
  simp_rw [G, disc_indicator measurableSet_Iic, disc_const]

variable {η Z : ℝ}

private lemma paid (g : GoodQ q) (r : Rate (aggregate q c) 0 0 M Z) (hη : η < saving Z) :
    ∃ C > (0:ℝ), ∀ t : ℝ, log 2 ≤ t → ∀ I, Clip I (log 2) t →
      ‖disc q c M I 1‖ * (‖w t‖ + ‖w' t‖) ≤ C * exp (-η*t) := by
  obtain ⟨ε, hε, he⟩ := exists_between (sub_pos.mpr hη)
  obtain ⟨D, d, pay⟩ := intervals_raw g r (show η+ε < saving Z by linarith)
  obtain ⟨E, e, bd⟩ := h.decay
  refine ⟨D * E * (1+ε⁻¹), by positivity, fun t ht I hi => ?_⟩
  have ht0 : 0 ≤ t := logFloor.le.trans ht
  have lin : 1+t ≤ (1+ε⁻¹)*exp (ε*t) := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_exp_iff.mpr (by positivity))
      ((le_inv_mul_iff₀ hε).mpr (by linarith [add_one_le_exp (ε*t)]))
  calc
    _ ≤ D * exp ((1-(η+ε))*t) * (E * (1+t) * exp (-t)) :=
      mul_le_mul (pay t I hi) (bd t ht) (by positivity) (by positivity)
    _ ≤ D * exp ((1-(η+ε))*t) * (E * ((1+ε⁻¹)*exp (ε*t)) * exp (-t)) := by gcongr
    _ = _ := by
      rw [show -η*t = (1-(η+ε))*t + ε*t + -t by ring, exp_add, exp_add]
      ring

lemma intervals (g : GoodQ q) (r : Rate (aggregate q c) 0 0 M Z)
    (hη : 0 < η) (he : η < saving Z) :
    ∃ C > (0:ℝ), ∀ a : ℝ, log 2 ≤ a → ∀ b, a ≤ b → ∀ I, Clip I a b →
      ‖disc q c M I w‖ ≤ C * exp (-η*a) := by
  obtain ⟨D, d, bd⟩ := h.paid g r he
  refine ⟨D + D/η, by positivity, fun a ha b hab I hi => ?_⟩
  have hb := ha.trans hab
  rw [h.parts g ha hi, add_mul]
  have k : Clip I (log 2) b := ⟨hi.ord, hi.sub.trans (Icc_subset_Icc_left ha)⟩
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)).trans
      ((bd b hb I k).trans ?_)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) d.le
  · apply le_trans (b := ∫ u in Icc a b, D * exp (-η*u))
    · refine norm_integral_le_of_norm_le (Continuous.integrableOn_Icc (by fun_prop))
        ((ae_restrict_mem measurableSet_Icc).mono fun u hu => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)).trans
        (bd u (ha.trans hu.1) _ ⟨hi.ord.inter ordConnected_Iic,
          fun _ ht => ⟨(k.sub ht.1).1, ht.2⟩⟩)
    · have der (u : ℝ) :
          HasDerivAt (fun t => -(D/η * exp (-η*t))) (D * exp (-η*u)) u := by
        convert! (((hasDerivAt_id' u).const_mul (-η)).exp.const_mul (D/η)).neg using 1
        field_simp
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      linarith [show 0 < D/η * exp (-η*b) by positivity]

lemma weighted (g : GoodQ q) (r : Rate (aggregate q c) 0 0 M Z)
    (hη : 0 < η) (he : η < saving Z) :
    ∃ C > (0:ℝ), ∀ a : ℝ, log 2 ≤ a →
      ∀ f : ℝ → ℂ, (∀ᶠ t in atTop, f t = 0) →
      ∀ V, VariationBound f (Ici a) V →
        ‖disc q c M (Ici a) (fun t => w t * f t)‖ ≤ C * exp (-η*a) * V := by
  obtain ⟨D, d, bd⟩ := h.intervals g r hη he
  refine ⟨4*D, by positivity, fun a ha f hf V hv => ?_⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hf.and (eventually_ge_atTop a))
  rw [show (fun t => w t * f t) = (Iic b).indicator (fun t => w t * f t) by
    ext1 t
    by_cases ht : t ∈ Iic b
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, (hb t (le_of_not_ge ht)).1, mul_zero],
    disc_indicator measurableSet_Iic, Ici_inter_Iic, mul_assoc 4]
  exact cake_bv g h.m (h.cont.mono (fun _ ht => ha.trans ht.1)) (bd a ha b (hb b le_rfl).2)
    f (hv.mono_set Icc_subset_Ici_self) (hb b le_rfl).1

end ExpWeight

lemma weight_log : ExpWeight (fun t => ((t * exp (-t) : ℝ) : ℂ))
    (fun t => (((1-t) * exp (-t) : ℝ) : ℂ)) where
  m := by fun_prop
  m' := by fun_prop
  deriv t _ := by
    apply HasDerivAt.ofReal_comp
    convert! (hasDerivAt_id' t).mul (hasDerivAt_id' t).neg.exp using 1
    ring!
  cont' := by fun_prop
  decay := by
    refine ⟨2, by norm_num, fun t ht => ?_⟩
    have hp := logFloor.trans_le ht
    simp only [Complex.norm_real, norm_eq_abs, abs_mul, abs_of_pos hp, abs_of_pos (exp_pos _)]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by cases abs_cases (1-t) <;> linarith) (exp_pos _).le

lemma weight_recip : ExpWeight (fun t => ((t⁻¹ * exp (-t) : ℝ) : ℂ))
    (fun t => ((-((t⁻¹ ^ 2 + t⁻¹) * exp (-t)) : ℝ) : ℂ)) where
  m := by fun_prop
  m' := by fun_prop
  deriv t ht := by
    apply HasDerivAt.ofReal_comp
    convert! (hasDerivAt_inv (logFloor.trans_le ht).ne').mul (hasDerivAt_id' t).neg.exp using 1
    ring!
  cont' := by
    have nt : ∀ t ∈ Ici (log 2), t ≠ 0 := fun _ ht => (logFloor.trans_le ht).ne'
    fun_prop (disch := exact nt)
  decay := by
    let k := (log 2)⁻¹
    have pk : 0 < k := inv_pos.mpr logFloor
    refine ⟨k+(k^2+k), by positivity, fun t ht => ?_⟩
    have hp := logFloor.trans_le ht
    have ik : t⁻¹ ≤ k := inv_anti₀ logFloor ht
    rw [Complex.norm_real, norm_of_nonneg (by positivity), Complex.norm_real, norm_neg,
      norm_of_nonneg (by positivity), ← add_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_mul_of_one_le_right
      (show 0 ≤ k+(k^2+k) by positivity) (by linarith))) (exp_pos _).le
    gcongr

/-- Unweight a log-weighted sharp interval bound (zero mean). -/
lemma intervals_unweight (g : GoodQ q) {Z : ℝ} (r : Rate (aggregate q c) 0 0 0 Z)
    {η : ℝ} (hη : η < saving Z) :
    ∃ C > (0 : ℝ), ∀ a : ℝ, log 2 ≤ a → ∀ b J, Clip J a b →
      ‖∑ᶠ v ∈ {v | log (q v) ∈ J}, c v‖ ≤ C * exp ((1-η)*b) / a := by
  obtain ⟨C,d,e⟩ := intervals_raw g r hη
  refine ⟨C,d,fun a ha b J k => ?_⟩
  have p := logFloor.trans_le ha
  have h := (cake g (w := 1) measurable_const continuousOn_const
    (fun I l => e b I ⟨l.ord,l.sub.trans (Icc_subset_Icc_left ha)⟩)
    k (inv_nonneg.mpr p.le) (·⁻¹)
    (fun x hx _ _ h => inv_anti₀ (p.trans_le (k.sub hx).1) h)
    (fun x hx => ⟨inv_nonneg.mpr (p.le.trans (k.sub hx).1), inv_anti₀ p (k.sub hx).1⟩)).2
  rw [disc, zero_mul, sub_zero] at h
  have eq (v : ι) :
      (log (q v) : ℂ) * c v * ((1 : ℝ → ℂ) (log (q v)) * ↑((log (q v))⁻¹)) = c v := by
    rw [Pi.one_apply, one_mul, Complex.ofReal_inv]
    have nz : (log (q v) : ℂ) ≠ 0 := by exact_mod_cast (log_pos' g v).ne'
    field_simp
  simpa only [eq, div_eq_mul_inv] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
