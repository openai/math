module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllMellin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Decoding.Decode

/-! Facts about the level-32 form, cusps and Hecke identity. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Spindle

open BSD.Common BSD.Modular BSD.Modular.Auto
open Lift Decoding CongruenceSubgroup
open UpperHalfPlane hiding I
open Function.Periodic (qParam)
open scoped ModularForm MatrixGroups Real

variable (E : EC ℚ)

theorem cap_inf :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧
      (∀ z : ℍ, E.spool z = φ (qParam 1 z)) ∧
      φ 0 = 0 ∧ HasDerivAt φ 1 0 := by
  simpa using germ zero_lt_one E.qSeries_spool

theorem cap (hc : E.conductor = 32) (γ : SL(2,ℤ)) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧
      (∀ z : ℍ, E.spool (γ • z) = φ (qParam 32 z)) := by
  have cf := E.cusp_form.mono (gamma_le_gamma0 _)
  rw [hc] at cf
  have h := cf.slash_gamma γ
  -- As in IsCuspForm.primitive, retaining the q-series.
  have q := h.form.qseries
  have w : (0:ℝ) < (32:ℕ) := by norm_num
  obtain ⟨F,hF,qF,-⟩ := q.primitive w h.controlled
    ((q.vanishes_iff w).mp (by simpa using h.vanishing 1))
  obtain ⟨φ,a,g,-⟩ := germ w qF
  have hγ := E.primitive_spool.comp (GQ.int γ)
  rw [GQ.slash_int, GQ.real_int] at hγ
  obtain ⟨c,hc⟩ := hγ.sub_const hF
  refine ⟨fun t ↦ c + φ t, analyticAt_const.add a, fun z ↦ ?_⟩
  simpa [g] using! sub_eq_iff_eq_add.mp (hc z)

theorem hecke (hc : E.conductor = 32) {p : ℕ} [NeZero p] (hp : p.Prime) (hp' : p ≠ 2) (z : ℍ) :
    ∑ i : Hecke.Idx p, E.spool (nbr i z) = E.an p * E.spool z := by
  have cp : p.Coprime E.conductor := by
    rw [hc, show 32 = 2^5 by norm_num]
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp').pow_right _
  rw [← E.spool_hecke _ hp.pos]
  have divs : p.divisorsAntidiagonal = {(1,p), (p,1)} := by
    ext ⟨a,b⟩
    simp only [Nat.mem_divisorsAntidiagonal, ne_eq, hp.ne_zero, not_false_eq_true,
      and_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro e
      rcases (Nat.dvd_prime hp).mp (show a ∣ p from ⟨b,e.symm⟩) with h|h
      · rw [h, one_mul] at e
        exact Or.inl ⟨h,e⟩
      · rw [h] at e
        exact Or.inr ⟨h, mul_left_cancel₀ hp.ne_zero (e.trans (mul_one _).symm)⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  rw [divs, Finset.sum_pair (by simp [hp.ne_one.symm]), Fintype.sum_option]
  dsimp only
  rw [_root_.ite_eq_left cp, _root_.ite_eq_left (Nat.coprime_one_left _), Finset.sum_range_one, Nat.cast_zero]
  rw [← EC.sum_zmod_range]
  congr 1
  · congr 1
    apply UpperHalfPlane.ext
    rw [nbr_none, EC.shuttle_real one_pos hp.pos]
    simp
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (UpperHalfPlane.ext ?_)
    rw [nbr_some, EC.shuttle_real hp.pos one_pos]
    rw [Rat.cast_natCast, Nat.cast_one, one_mul]

open Complex (I)

/-- q changes sign under half a turn. -/
private theorem half (ha : ∀ n, Even n → E.an n = 0) (w w' : ℍ)
    (e : (w':ℂ) = (w:ℂ) - 1/2) :
    E.form w' = -E.form w := by
  have hq : qParam 1 (w':ℂ) = -qParam 1 (w:ℂ) := by
    unfold Function.Periodic.qParam
    rw [e, Complex.ofReal_one, div_one, div_one, mul_sub, Complex.exp_sub,
      show 2*(π:ℂ)*I*(1/2) = π*I by ring, Complex.exp_pi_mul_I]
    ring
  refine (E.qSeries_form w').unique ((E.qSeries_form w).neg.congr_fun fun n ↦ ?_)
  dsimp only
  rcases Nat.even_or_odd n with hn | hn
  · simp [ha n hn]
  · rw [hq, hn.neg_pow, mul_neg]

private def inv32 (z : ℍ) : ℍ :=
  ⟨-1/(32*(z:ℂ)), by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    have hz := z.ne_zero
    exact div_pos (by simpa using z.im_pos)
      (Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) hz))⟩

theorem deck_sign (hc : E.conductor = 32) (ha : ∀ n, Even n → E.an n = 0) :
    E.form ∣[(2:ℤ)] deck = -E.form := by
  have hf (z : ℍ) :
      E.form (inv32 z) = (-(E.rootNumber:ℂ) * 32) * ((z:ℂ)^2 * E.form z) := by
    rw [E.fricke z, hc, Nat.cast_ofNat, mul_assoc (_ * 32)]
    rw [hc, Nat.cast_ofNat]
    rfl
  funext z
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, zpow_neg, zpow_ofNat, Pi.neg_apply]
  let v := deck • z
  have hv : (v:ℂ) = z / (16*z + 1) := by
    dsimp only [v]
    rw [coe_specialLinearGroup_apply]
    simp [deck]
  have hz := z.ne_zero
  have hw : (inv32 v:ℂ) = (inv32 z:ℂ) - 1/2 := by
    change -1/(32*(v:ℂ)) = -1/(32*(z:ℂ)) - 1/2
    rw [hv]
    field_simp
    ring
  have hw' := half E ha _ _ hw
  rw [hf, hf, hv, ← mul_neg] at hw'
  have hn : -(E.rootNumber:ℂ) * 32 ≠ 0 := by
    rcases E.rootNumber_eq with h|h <;> rw [h] <;> norm_num
  replace hw' := mul_left_cancel₀ hn hw'
  change E.form v * (((↑(16:ℤ):ℂ) * z + ↑(1:ℤ))^2)⁻¹ = -E.form z
  push_cast
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  rw [div_pow] at hw'
  linear_combination hw'

open MeasureTheory Filter
open scoped ComplexConjugate

private theorem real_axis {t : ℝ} (ht : 0 < t) :
    ((E.form (axis t)).re : ℂ) = E.form (axis t) := by
  rw [← Complex.conj_eq_iff_re]
  have sum := E.qSeries_form (axis t)
  simp_rw [q_axis ht] at sum
  refine ((sum.map conj Complex.continuous_conj).congr_fun ?_).unique sum
  intro
  simp [-Complex.ofReal_exp]

private theorem pos_axis (hne : ∀ z, E.form z ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < (E.form (axis t)).re := by
  have haxis : ContinuousOn axis (Set.Ioi 0) := by
    rw [isEmbedding_coe.continuousOn_iff]
    exact ((show Continuous (fun x : ℝ ↦ (x:ℂ) * I) from by fun_prop).continuousOn).congr
      (fun x hx ↦ coe_axis hx)
  have hcont : ContinuousOn (fun x ↦ (E.form (axis x)).re) (Set.Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      ((E.qSeries_form.holo zero_lt_one).continuous.comp_continuousOn haxis)
  by_contra! hn
  obtain ⟨s,hs,hs'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Complex.continuous_re.continuousAt.tendsto.comp (axis_big E)).eventually
      (lt_mem_nhds (show 0 < (1:ℂ).re by simp)))).exists
  rw [Function.comp_apply, Complex.re_ofReal_mul] at hs'
  obtain ⟨x,hx,hz⟩ := isPreconnected_Ioi.intermediate_value ht hs hcont
    (show 0 ∈ _ from ⟨hn, (pos_of_mul_pos_right hs' (Real.exp_pos _).le).le⟩)
  dsimp only at hz
  exact hne (axis x) ((real_axis E hx).symm.trans (by rw [hz, Complex.ofReal_zero]))

/-- A cusp form with no zeros on ℍ has positive central Mellin integral here. -/
theorem xi_pos (hne : ∀ z, E.form z ≠ 0) : ∃ c : ℝ, 0 < c ∧ E.xi 1 = c := by
  let u (t : ℝ) := (E.form (axis t)).re
  have hp (t : ℝ) : plumb E.form t = E.form (axis t) := by rw [plumb, axis, mul_comm]
  have hi : IntegrableOn u (Set.Ioi 0) := by
    have h := E.conv_xi 1
    simp only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul, hp] at h
    exact h.re
  refine ⟨∫ t in Set.Ioi (0:ℝ), u t, ?_, ?_⟩
  · have hs : Set.Ioi 0 ⊆ Function.support u :=
      fun _ ht ↦ (pos_axis E hne ht).ne'
    have nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (pos_axis E hne ht).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae nn hi, Set.inter_eq_self_of_subset_right hs,
      Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · rw [← integral_complex_ofReal, EC.xi, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [u]
    rw [sub_self, Complex.cpow_zero, one_smul, hp, real_axis E ht]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Spindle
