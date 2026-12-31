module

public import OAI.NumberTheory.Langlands.Bose.Columns.Statement
import OAI.NumberTheory.Langlands.Bose.CutMass
import OAI.NumberTheory.Langlands.Bose.Uniqueness
import OAI.NumberTheory.Langlands.Bose.Slab
public import OAI.NumberTheory.Langlands.Bose.Moment

/-!
# Characterization of the measures in the column formula

The defining projection identities of `Wv:bose:measures`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Columns
open _root_.MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

variable {q : ℕ}

open Real in
private theorem option_pos (q : ℕ) {t : ℝ} (ht : 0 < t) :
    optionValue q t = psi q 1 t := by
  rcases eq_or_ne q 0 with rfl|hq
  · simp [optionValue, segFee]
  have h := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hx := pow_lt_one₀ (exp_pos _).le h hq
  rw [optionValue, psi, ite_eq_right hq, ite_eq_right hq, segFee, segFee, ← mul_neg]
  simp only [one_mul, div_one, exp_nat_mul]
  rw [geom_sum_eq h.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
    log_div (sub_pos.mpr hx).ne' (sub_pos.mpr h).ne']
  ring

private theorem pos (hq : q ≠ 0) (t : ℝ) :
    0 < ∑ i ∈ Finset.range q, Real.exp (i * (-t)) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hq)⟩

open Real in
private theorem option_neg (hq : q ≠ 0) (t : ℝ) :
    optionValue q t = ((q:ℝ)-1)*(-t) + optionValue q (-t) := by
  rw [optionValue, optionValue, ite_eq_right hq, ite_eq_right hq]
  conv_rhs => lhs; rw [← log_exp (((q:ℝ)-1)*(-t))]
  rw [← Finset.sum_range_reflect, ← log_mul (exp_pos _).ne' (pos hq _).ne', Finset.mul_sum]
  refine congrArg log (Finset.sum_congr rfl fun i hi => ?_)
  replace hi := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, ← exp_add]
  congr 1
  ring

private theorem option_continuous (hq : q ≠ 0) : Continuous (optionValue q) := by
  unfold optionValue
  simp only [ite_eq_right hq]
  exact Continuous.log (by fun_prop) (fun _ => (pos hq _).ne')

variable [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]

private theorem calls_ok (q : ℕ) : identities q (cutNu E 1 q) := by
  let μ := cutNu E 1 q
  constructor
  · obtain ⟨v,hv⟩ := exists_ne (0 : E)
    have : ∀ᵐ z ∂μ, z ≠ 0 := by
      filter_upwards [ae_mono ((cutNu_le zero_lt_one q).trans (nu_le 1))
        (ae_abs_inner_ne hv 0)] with z hz
      rintro rfl; simp at hz
    simpa [ae_iff] using this
  have h := cutNu_hits (E := E) zero_lt_one q
  have positive (v : E) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) :
      (∫ z, hinge v t z ∂μ) = optionValue q t := by
    rw [h.integral v ht, div_one, hv, option_pos _ ht]
  intro v hv t ht
  rcases lt_or_ge 0 t with hp|hn
  · exact ⟨h.calls _ hp, positive _ hv hp⟩
  have hq : q ≠ 0 := fun e => hn.not_gt (ht e)
  have ia (o : AffineEnd E) : Integrable (aff o) μ :=
    cutNu_pl zero_lt_one (.aff o) (fun e => (hq e).elim)
  have i (c) : Integrable (hinge v c) μ := by
    unfold hinge
    simp_rw [sub_eq_add_neg]
    exact (ia (v, -c)).sup (integrable_zero _ _ _)
  refine ⟨i t, ?_⟩
  change ∫ z, hinge v t z ∂μ = _
  rcases hn.eq_or_lt with rfl|hn
  · have l : Tendsto (fun t => ∫ z, hinge v t z ∂μ) (𝓝[>] 0)
        (𝓝 (∫ z, hinge v 0 z ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (.of_forall fun c => (i c).1) ?_ (i 0) (.of_forall fun z => ?_)
      · filter_upwards [self_mem_nhdsWithin] with c hc
        refine .of_forall fun z => ?_
        rw [Real.norm_of_nonneg (hinge_nonneg ..)]
        exact max_le_max (sub_le_sub le_rfl (Set.mem_Ioi.mp hc).le) le_rfl
      · exact (show Continuous (fun t => hinge v t z) by unfold hinge; fun_prop)
          |>.continuousWithinAt
    exact tendsto_nhds_unique
      (l.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using positive _ hv ht))
      (option_continuous hq).continuousWithinAt
  · have flip (z) : hinge v t z = aff (v, -t) z + hinge (-v) (-t) z := by
      simp only [hinge, aff, inner_neg_left]; grind
    rw [option_neg hq]
    simp_rw [flip]
    have hp := neg_pos.mpr hn
    rw [integral_add (ia _) (h.calls _ hp), positive _ (by simp [hv]) hp,
      cutNu_aff zero_lt_one hq, div_one]

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
private theorem compat {μ : Measure E} (h : identities q μ) :
    Hits μ (fun v c => psi q ‖v‖ (c/1)) := by
  have main (v : E) (t : ℝ) (ht : 0 < t) :
      Integrable (hinge v t) μ ∧
      (∫ z, hinge v t z ∂μ) = psi q ‖v‖ (t/1) := by
    rcases eq_or_ne v 0 with rfl|hv
    · have e : hinge (0:E) t = 0 := by ext; simp [hinge, ht.le]
      simp [e]
    have hn : 0 < ‖v‖ := by positivity
    have hd : 0 < t / ‖v‖ := by positivity
    obtain ⟨hi,he⟩ := h.2 (‖v‖⁻¹ • v) (by simp [norm_smul, hv]) _ (fun _ => hd)
    have eq := hinge_smul (‖v‖⁻¹ • v) (t/‖v‖) hn.le
    rw [smul_inv_smul₀ hn.ne', mul_div_cancel₀ _ hn.ne'] at eq
    rw [eq]
    refine ⟨hi.smul _, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hinge]
    rw [integral_const_mul, he, option_pos _ hd, ← psi_mul hn.le,
      mul_one, mul_div_cancel₀ _ hn.ne', div_one]
  exact ⟨fun v _ ht => (main v _ ht).1, fun v _ ht => (main v _ ht).2⟩

public theorem defining (q : ℕ) (μ : Measure E) :
    identities q μ ↔ μ = cutNu E 1 q := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ calls_ok q⟩
  have h' := calls_ok (E := E) q
  have r {ν : Measure E} (k : identities q ν) : ν.restrict {0}ᶜ = ν :=
    Measure.restrict_eq_self_of_ae_mem (by simpa [ae_iff] using k.1)
  rw [← r h, ← r h']
  refine (compat h).unique (compat h') fun v => ?_
  refine Integrable.mono_measure ?_ (cutNu_le zero_lt_one q)
  refine integrable_of_ofReal (by fun_prop) (fun _ => sq_nonneg _) ?_
  rw [nu_sq zero_lt_one]; exact ENNReal.ofReal_lt_top

end OAI.NumberTheory.Langlands.Bose.Columns
