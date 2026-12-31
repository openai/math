module

public import OAI.Analysis.AsymptoticField.StandardScale.Calculus
public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.ElemClog
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic

/-!
# Elementary functions on ordinary scales

Jets of exp, log, powers, trig and cutoff at archimedean and polylogarithmic scale,
including relative versions; criteria for growth separation using logarithms.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
open scoped Topology FastCol FastAv FastNormed

section
-- Uniform finite-dimensional hypotheses
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]

variable {v : VScale} {a : 𝓡} {x : X} {P : Set X} {f : X → 𝓡}

private theorem real_mag_bound (h : ∃ r : ℝ, |a| ≤ fixed r) : Limited a := by
  simpa only [limited_iff, cmag_real]

theorem Limited.abs (ha : Limited a) : Limited |a| :=
  cmag_real a ▸ limited_cmag.mpr ha

private theorem vprod_unit (ds : List 𝓡) (hs : ∀ d ∈ ds, d ∈ v.ball 1) :
    v.le ds.prod 1 := by
  induction ds with
  | nil => exact v.refl 1
  | cons d ds ih =>
    simpa only [List.prod_cons, one_mul] using
      (VScale.scalar.mp (hs d (by simp))).mul (ih fun _ hd => hs _ (List.mem_cons_of_mem _ hd))

/-! ## Exponential -/

theorem Limited.exp_ok (ha : Limited a) : ExpOK a := by
  obtain ⟨r, hr⟩ := limited_iff.mp ha
  rw [cmag_real] at hr
  exact (ExpOK.fixed _).mono ((le_abs_self _).trans hr)

theorem Limited.cexp (ha : Limited a) : Limited (cexp a) := by
  obtain ⟨r, hr⟩ := limited_iff.mp ha
  rw [cmag_real] at hr
  refine real_mag_bound ⟨Real.exp r, ?_⟩
  rw [abs_of_nonneg (cexp_nonneg _), ← cexp_fixed]
  exact cexp_le_cexp (ExpOK.fixed _) ((le_abs_self _).trans hr)

theorem vjet_cexp (ha : ExpOK a) : VJet v (v.ball 1) cexp a (cexp a) := by
  refine ⟨regularAt_cexp ha, fun ds hs => ?_⟩
  rw [VScale.scalar, cds_cexp univ_mem ha]
  simpa only [one_mul] using (vprod_unit ds hs).mul (v.refl (cexp a))

omit [FiniteDimensional ℝ X₀]

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem VJetOffset.cexp (hf : VJetOffset v P f x 1) (h : ExpOK (f x)) :
    VJet v P (fun y => cexp (f y)) x (cexp (f x)) :=
  (vjet_cexp h).comp hf.map

@[fun_prop] theorem av_cexp : AvReg cexp := by
  intro a ha
  exact .intro ⟨_, ha.eventually, regularOn_cexp.mono fun _ hy => hy.exp_ok⟩
    (ha.eventually.mono fun _ hy => (vjet_cexp hy.exp_ok).mono (limited_real.mp hy.cexp))

@[fun_prop] theorem AvRegAt.cexp (hf : AvRegAt f x) :
    AvRegAt (fun y => cexp (f y)) x := .after av_cexp hf

/-! ## Logarithm -/

theorem vjetOffset_clog (ha : a ≠ 0) :
    VJetOffset v (v.ball a) clog a 1 := by
  have hj : VJet v (v.ball a) (fun t => t) a a :=
    .id (VScale.scalar.mpr (v.refl _)) Subset.rfl
  refine .of_dirDerivWithin (regularAt_clog ha) fun d hd => ?_
  rw [← mul_inv_cancel₀ ha]
  apply ((VJet.const hd).mul (hj.inv ha (v.refl _))).congr
  filter_upwards [eventually_ne_nhds ha] with t ht
  rw [dirDerivWithin_univ, (hasDerivAt_clog ht).hasFDerivAt.fderiv]
  rfl

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem VJetOffset.clog (hf : VJetOffset v P f x (f x)) (h : f x ≠ 0) :
    VJetOffset v P (fun y => clog (f y)) x 1 :=
  (vjetOffset_clog h).comp hf.map

theorem Limited.clog (ha : Limited a) (h : 1 ≼ₐ a) : Limited (clog a) := by
  have h' := abs_pos.mpr (ne_zero_arch_unit h)
  rw [← clog_abs]
  have hu : AsymptoticField.clog |a| ≤ |a| :=
    (clog_le_sub_one_of_pos h').trans (sub_le_self _ zero_le_one)
  have hl : -AsymptoticField.clog |a| ≤ |a|⁻¹ := by
    rw [← clog_inv]
    exact (clog_le_sub_one_of_pos (inv_pos.mpr h')).trans (sub_le_self _ zero_le_one)
  apply (limited_inv_of_unit h).abs.neg.uIcc ha.abs
  apply Icc_subset_uIcc
  rw [abs_inv]
  exact ⟨neg_le.mpr hl, hu⟩

theorem avAt_clog (ha : Limited a) (h : 1 ≼ₐ a) : AvRegAt clog a := by
  refine .intro ⟨_, unit_eventually h,
    regularOn_clog.mono fun _ hy => ne_zero_arch_unit hy⟩ ?_
  filter_upwards [ha.eventually, unit_eventually h] with y hy hu
  refine ((vjetOffset_clog (v := .arch) (ne_zero_arch_unit hu)).mono_set ?_).vjet (hy.clog hu)
  exact fun d hd => VScale.le.trans (v := .arch) hd hu

@[fun_prop] theorem AvRegAt.clog (hf : AvRegAt f x) (h : 1 ≼ₐ f x) :
    AvRegAt (fun y => clog (f y)) x :=
  (avAt_clog hf.limited h).comp hf

theorem av_clog_cpowN (r : ℝ) : clog (cpowN r) = fixed r * clogN := by
  rw [clog_cpowN r, clog_cpowN_one]

theorem exp_ok_abs_av : ExpOK |a| ↔ a ≼ₐ clogN := by
  simp only [ExpOK, av_clog_cpowN, arch_iff_le_fixed_mul, abs_of_pos clogN_pos]

theorem exp_ok_of_arch (ha : a ≼ₐ clogN) : ExpOK a :=
  (exp_ok_abs_av.mpr ha).mono (le_abs_self a)

theorem av_clog_arch (a : 𝓡) : clog a ≼ₐ clogN := by
  rw [← exp_ok_abs_av]
  rcases abs_cases (clog a) with h | h
  · rw [h.1]; exact expOK_clog a
  · rw [h.1]; exact expOK_neg_clog a

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

theorem VJet.clog {A : 𝓡} (hf : VJet .poly P f x A)
    (hne : f x ≠ 0) (h : A ≼ₚ f x) :
    VJet .poly P (fun y => clog (f y)) x 1 := by
  refine ((hf.offset.mono h).clog hne).vjet (VScale.scalar.mpr ?_)
  apply (VScale.poly.of_arch (av_clog_arch _)).trans
  exact ⟨1, by rw [pow_one, abs_one, mul_one, abs_of_pos clogN_pos]⟩

/-! ## Powers -/

theorem VJetOffset.crpow (hf : VJetOffset v P f x (f x)) (h : f x ≠ 0) (r : ℝ) :
    VJet v P (fun y => crpow (f y) r) x (crpow (f x) r) := by
  have hr := v.of_arch (limited_real.mp (limited_fixed r))
  have hg : VJetOffset v P (fun y => fixed r • AsymptoticField.clog (f y)) x 1 :=
    ((hf.clog h).const_smul (fixed r)).mono (by rwa [mul_one])
  have he : ExpOK (fixed r • AsymptoticField.clog (f x)) := by
    rw [smul_eq_mul, mul_comm]
    exact expOK_clog_mul _ _
  rw [crpow_def h, mul_comm]
  apply (hg.cexp he).congr
  filter_upwards [hf.reg.diff.continuousAt.eventually_ne h] with y hy
  rw [crpow_def hy, smul_eq_mul, mul_comm]

theorem VJetOffset.csqrt (hf : VJetOffset v P f x (f x)) (h : 0 < f x) :
    VJet v P (fun y => csqrt (f y)) x (csqrt (f x)) := by
  rw [← crpow_one_div_two h.le]
  exact (hf.crpow h.ne' _).congr ((hf.reg.diff.continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ hy => (crpow_one_div_two (le_of_lt hy)).symm)

theorem VJet.csqrt {A : 𝓡} (hf : VJet v P f x A) (h : 0 < f x) (ha : v.le A (f x)) :
    VJet v P (fun y => csqrt (f y)) x (csqrt (f x)) :=
  (hf.mono ha).offset.csqrt h

end

theorem pos_unit_eventually (h : 0 < a) (hu : 1 ≼ₐ a) : ∀ᶠ b in aNhd a, 0 < b := by
  obtain ⟨r, hr, h'⟩ := arch_unit_iff.mp hu
  rw [abs_of_pos h] at h'
  filter_upwards [cmag_mem_aNhd a hr] with b hb
  rw [cmag_real, abs_sub_comm] at hb
  exact (sub_lt_self_iff _).mp (((le_abs_self _).trans_lt hb).trans_le h')

@[fun_prop] theorem AvRegAt.crpow (hf : AvRegAt f x) (h : 1 ≼ₐ f x) (r : ℝ) :
    AvRegAt (fun y => crpow (f y) r) x :=
  ((hf.clog h).mul (.const (limited_fixed _))).cexp.congr
    ((hf.tendsto.eventually (unit_eventually h)).mono
      fun _ hy => crpow_def (ne_zero_arch_unit hy) r)

@[fun_prop] theorem AvRegAt.csqrt (hf : AvRegAt f x) (h : 0 < f x) (hu : 1 ≼ₐ f x) :
    AvRegAt (fun y => csqrt (f y)) x :=
  (hf.crpow hu (1 / 2)).congr ((hf.tendsto.eventually (pos_unit_eventually h hu)).mono
    fun _ hy => (crpow_one_div_two hy.le).symm)

/-! ## Trig and cutoff -/

@[simp] theorem limited_cpi : Limited cpi := limited_fixed _

private theorem trig_bound (a : 𝓡) (ds : List 𝓡) (hs : ∀ d ∈ ds, Limited d) :
    Limited (cds univ ds csin a) ∧ Limited (cds univ ds ccos a) := by
  induction ds using List.reverseRecOn with
  | nil =>
    exact ⟨real_mag_bound ⟨1, (abs_csin_le_one _).trans_eq fixed_one.symm⟩,
      real_mag_bound ⟨1, (abs_ccos_le_one _).trans_eq fixed_one.symm⟩⟩
  | append_singleton ds d ih =>
    simp only [List.forall_mem_append, List.forall_mem_singleton] at hs
    obtain ⟨hi, hc⟩ := ih hs.1
    have hd := hs.2
    have e : dirDerivWithin univ d csin = fun x => d * ccos x := by
      funext x
      exact ((RegularAt.id (p := x)).cdr.dirDerivWithin_csin d).trans
        (by rw [dirDerivWithin_id_univ, mul_comm])
    have g : dirDerivWithin univ d ccos = fun x => -d * csin x := by
      funext x
      exact ((RegularAt.id (p := x)).cdr.dirDerivWithin_ccos d).trans
        (by rw [dirDerivWithin_id_univ, neg_mul, neg_mul, mul_comm])
    rw [cds_append, cds_append, cds_singleton, cds_singleton, e, g,
      (regular_ccos.regAt univ_mem).cdr.cds_const_mul,
      (regular_csin.regAt univ_mem).cdr.cds_const_mul]
    exact ⟨hd.mul hc, hd.neg.mul hi⟩

@[fun_prop] theorem avAt_csin (a : 𝓡) : AvRegAt csin a :=
  ⟨_, univ_mem, regular_csin, fun x _ =>
    ⟨regular_csin.regAt univ_mem, fun ds hs => (trig_bound x ds hs).1⟩⟩

@[fun_prop] theorem avAt_ccos (a : 𝓡) : AvRegAt ccos a :=
  ⟨_, univ_mem, regular_ccos, fun x _ =>
    ⟨regular_ccos.regAt univ_mem, fun ds hs => (trig_bound x ds hs).2⟩⟩

@[fun_prop] theorem avAt_cstep (a : 𝓡) : AvRegAt cstep a := by
  refine ⟨_, univ_mem, regular_cstep, fun x _ => ⟨regular_cstep.regAt univ_mem, fun ds hs => ?_⟩⟩
  have hp := limited_real.mpr (vprod_unit (v := .arch) ds hs)
  obtain ⟨B, h⟩ := cstep_fee ds.length
  refine ((limited_fixed B).mul hp.abs).mono ?_
  rw [cmag_real, cmag_real]
  exact (h x ds rfl).trans (le_abs_self _)

@[fun_prop] theorem av_csin : AvReg csin := fun _ _ => avAt_csin _

theorem AvRegAt.csin (hf : AvRegAt f x) : AvRegAt (fun y => csin (f y)) x :=
  (avAt_csin _).comp hf

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem VJetOffset.csin (hf : VJetOffset v P f x 1) :
    VJet v P (fun y => csin (f y)) x 1 :=
  ((avAt_csin _).jetNorm_ball v).comp hf.map

@[fun_prop] theorem av_ccos : AvReg ccos := fun _ _ => avAt_ccos _

theorem AvRegAt.ccos (hf : AvRegAt f x) : AvRegAt (fun y => ccos (f y)) x :=
  (avAt_ccos _).comp hf

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem VJetOffset.ccos (hf : VJetOffset v P f x 1) :
    VJet v P (fun y => ccos (f y)) x 1 :=
  ((avAt_ccos _).jetNorm_ball v).comp hf.map

@[fun_prop] theorem av_cstep : AvReg cstep := fun _ _ => avAt_cstep _

theorem AvRegAt.cstep (hf : AvRegAt f x) : AvRegAt (fun y => cstep (f y)) x :=
  (avAt_cstep _).comp hf

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem VJetOffset.cstep (hf : VJetOffset v P f x 1) :
    VJet v P (fun y => cstep (f y)) x 1 :=
  ((avAt_cstep _).jetNorm_ball v).comp hf.map

end

/-! ## Strict growth and logarithmic separation -/

variable {a b : 𝓡}

theorem clog_pow (ha : a ≠ 0) (n : ℕ) : clog (a ^ n) = n * clog a := by
  induction n with
  | zero => rw [pow_zero, clog_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, clog_mul (pow_ne_zero _ ha) ha, ih, Nat.cast_succ, add_mul, one_mul]

theorem clog_le_clog_iff (ha : 0 < a) (hb : 0 < b) : clog a ≤ clog b ↔ a ≤ b :=
  ⟨fun h => le_of_not_gt (fun l => (clog_lt_clog hb l).not_ge h),
    fun h => clog_le_clog ha h⟩

/-- Strict Archimedean means larger than any multiple. -/
theorem archLT_iff_nat_mul_lt (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≺ₐ b ↔ ∀ n : ℕ, (n : 𝓡) * a < b := by
  unfold ArchLT Arch
  rw [abs_of_nonneg ha, abs_of_nonneg hb, not_exists]
  constructor
  · intro h n
    apply lt_of_le_of_lt _ (not_le.mp (h n))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) ha
  · intro h n
    have hh := h (2 ^ n)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hh
    exact hh.not_ge

private theorem log_separated {c : 𝓡} (hc : 1 ≤ c) (ha : 0 < a) (hb : 0 < b) :
    (¬ ∃ n : ℕ, |b| ≤ c ^ n * |a|) ↔
      clog a < clog b ∧ clog c ≺ₐ clog b - clog a := by
  rw [abs_of_pos ha, abs_of_pos hb, not_exists]
  have c0 := zero_lt_one.trans_le hc
  have ar (n : ℕ) : ¬ b ≤ c ^ n * a ↔ (n : 𝓡) * clog c < clog b - clog a := by
    rw [← clog_le_clog_iff hb (mul_pos (pow_pos c0 _) ha),
      clog_mul (pow_ne_zero _ c0.ne') ha.ne', clog_pow c0.ne', not_le, lt_sub_iff_add_lt]
  constructor
  · intro h
    have h0 := (ar 0).mp (h 0)
    rw [Nat.cast_zero, zero_mul] at h0
    exact ⟨sub_pos.mp h0, (archLT_iff_nat_mul_lt (clog_nonneg hc) h0.le).mpr
      (fun n => (ar n).mp (h n))⟩
  · rintro ⟨h0, h⟩ n
    exact (ar n).mpr ((archLT_iff_nat_mul_lt (clog_nonneg hc) (sub_pos.mpr h0).le).mp h n)

theorem polyLogLT_iff_clog (ha : 0 < a) (hb : 0 < b) :
    a ≺ₚ b ↔ clog a < clog b ∧ clog clogN ≺ₐ clog b - clog a :=
  log_separated one_lt_clogN.le ha hb

theorem archLT_iff_clog (ha : 0 < a) (hb : 0 < b) :
    a ≺ₐ b ↔ clog a < clog b ∧ 1 ≺ₐ clog b - clog a := by
  refine (log_separated one_lt_two.le ha hb).trans (and_congr_right' ?_)
  have he : fixed (Real.log 2) = clog 2 := by
    rw [← clog_fixed, show fixed (2 : ℝ) = 2 from map_ofNat fixedHom 2]
  rw [← he]
  exact ⟨fun h h' => h (Arch.trans h' (Arch.fixed_right (Real.log_pos one_lt_two).ne')),
    fun h h' => h (Arch.trans h' (Arch.fixed_left _))⟩

private theorem norm_eq_iff_clog_sep (ha : 0 < a) (hab : a ≤ b) :
    ‖a‖ = ‖b‖ ↔ clog b - clog a ≺ₐ clogN := by
  have hb := ha.trans_le hab
  have h := sub_nonneg.mpr (clog_le_clog ha hab)
  -- compare log ratio against every ε*clogN
  have p := div_pos hb ha
  have hm : ‖a‖ = ‖b‖ ↔ ‖b / a‖ ≤ Real.exp 0 := by
    rw [norm_div, Real.exp_zero, div_le_one (norm_pos_iff.mpr ha.ne')]
    exact ⟨Eq.ge, (norm_mono ha.le hab).antisymm⟩
  rw [hm, ← cexp_clog p, norm_cexp_le_exp_iff (expOK_clog _), clog_div hb.ne' ha.ne']
  simp only [av_clog_cpowN, ArchLT, arch_iff_fixed_mul_le, abs_of_pos clogN_pos,
    abs_of_nonneg h, not_exists, not_and, not_le]
  exact ⟨fun h r hr => (h _ (half_pos hr)).trans_lt
    (mul_lt_mul_of_pos_right (fixed_lt.mpr (half_lt_self hr)) clogN_pos),
    fun h r hr => (h r hr).le⟩

theorem norm_eq_iff_clog (ha : 0 < a) (hb : 0 < b) :
    ‖a‖ = ‖b‖ ↔ clog b - clog a ≺ₐ clogN := by
  rcases le_total a b with h | h
  · exact norm_eq_iff_clog_sep ha h
  rw [eq_comm, norm_eq_iff_clog_sep hb h]
  unfold ArchLT Arch
  rw [abs_sub_comm]

theorem one_archLT_clog_clogN : 1 ≺ₐ clog clogN := by
  have h : 1 ≺ₐ clogN := by ctrop
  rw [archLT_iff_clog zero_lt_one clogN_pos, clog_one, sub_zero] at h
  exact h.2

theorem clog_clogN_archLT {s : ℝ} (hs : 0 < s) :
    clog clogN ≺ₐ crpow clogN s := by
  have h := clog_le_sub_one_of_pos (crpow_pos clogN_pos.ne' (s / 2))
  rw [clog_crpow] at h
  have hp := fixed_pos_iff.mpr (half_pos hs)
  have e : crpow clogN (s / 2) * crpow clogN (s / 2) = crpow clogN s := by
    rw [← crpow_add clogN_pos.ne', add_halves]
  rw [← e]
  ctrop [h.trans (sub_le_self _ zero_le_one), hp, clog_pos one_lt_clogN, one_archLT_clog_clogN]

end StandardScale

end

end OAI.Analysis.AsymptoticField
