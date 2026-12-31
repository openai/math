module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabInterpolation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Direct estimates for wavelets

Mass and sup by velocity averaging; exponential discount; smoothing at a
single scale; smoothing for the long-range part. For the short-range part,
a uniform one-derivative gain will require a different argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped DecArith FilterAll Ultra.Grow

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

variable [Setup]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma drum_norm {v : V 4} (hv : v ∈ drum) : ‖v‖ ≤ 2 := by
  have h : ‖v‖ ≤ sail/2 + ‖tx 1 (0 : V 3)‖ :=
    (norm_le_norm_sub_add ..).trans (add_le_add (mem_closedBall_iff_norm.mp hv) le_rfl)
  rw [norm_tx, norm_zero, Real.norm_eq_abs, abs_one, max_eq_left zero_le_one] at h
  darith [h,sail_le]

lemma drum_dist {v : V 4} (hv : v ∈ drum) (x : V 4) {s : ℝ} (hs : 0 ≤ s) :
    dist (x-s•v) x ≤ 2*s := by
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hs, mul_comm]
  exact mul_le_mul_of_nonneg_right (drum_norm hv) hs

namespace Wavelet
open SmoothBranching.Extensions

variable (W : Wavelet E F)

def fee : ℝ := ∫ v in drum, ‖W.density v‖
lemma fee_nonneg : 0 ≤ W.fee := integral_nonneg fun _ => norm_nonneg _

section
open scoped RealArith
variable [UIdx] {f g : Fld E} {Λ s R : ℝ}

lemma run_eq [CompleteSpace F] (hR : 0 ≤ R) {x} (hx : x ∈ slab)
    (h : Set.EqOn f g (slab ∩ Metric.closedBall x (2*R))) :
    W.run R f x = W.run R g x := by
  refine W.play_eq (m := .range R) hR fun s hs v hv => ?_
  have h₂ := (drum_earlier hs.1 hv x).time.trans hx.2
  rcases le_total firstTime ((x-s•v) 0) with h₁ | h₁
  · have hd := (drum_dist hv x hs.1).trans
      (mul_le_mul_of_nonneg_left hs.2 (by rarith))
    rw [trim,trim,h ⟨⟨h₁,h₂⟩,hd⟩]
  · rw [trim_le h₁,trim_le h₁]

lemma cont_skim (hf : Fine f) :
    Continuous (fun z : ℝ × V 4 => W.skim z.1 f z.2) := by
  simp only [skim, scale]
  exact drum_tank.cont ((W.cd.continuous.comp continuous_snd).clm_apply (hf.trim.cont.comp
    ((continuous_snd.comp continuous_fst).sub
      ((continuous_fst.comp continuous_fst).smul continuous_snd))))

lemma run_integral (R : ℝ) (f : Fld E) :
    W.run R f = fun x => ∫ s in Set.Icc 0 R, W.skim s f x := by
  funext x
  rw [run,raw]; rfl

lemma skim_sup (hs : 0 ≤ s) (hf : Quiet f) {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ x ∈ slab, ‖f x‖ ≤ C) {x} (hx : x ∈ slab) :
    ‖W.skim s f x‖ ≤ W.fee * C := by
  rw [skim, scale, fee, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (drum_tank.int (W.cd.continuous.norm.mul continuous_const)) ?_
  filter_upwards [ae_restrict_mem compact_drum.measurableSet] with v hv
  refine ((W.density v).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rcases le_total firstTime ((x-s•v) 0) with h|h
  · rw [hf.trim_ge h]
    exact hm _ ⟨h,(drum_earlier hs hv x).time.trans hx.2⟩
  · rw [trim_le h,norm_zero]; exact hc

lemma run_sup (hR : 0 ≤ R) (hf : Quiet f) {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ x ∈ slab, ‖f x‖ ≤ C) {x} (hx : x ∈ slab) :
    ‖W.run R f x‖ ≤ R * (W.fee * C) := by
  rw [run_integral]
  refine (norm_integral_le_of_norm_le (integrable_const (W.fee*C))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => W.skim_sup hs.1 hf hc hm hx)).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hR, sub_zero]

lemma mass_skim_exp (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) (hf : Quiet f) :
    mass Λ (W.skim s f) ≤ Real.exp (-Λ/2*s) * (W.fee * mass Λ f) := by
  let g (v : V 4) (x : V 4) := trim f (x-s•v)
  have cg : Continuous (fun z : V 4 × V 4 => g z.1 z.2) :=
    hf.trim.cont.comp (continuous_snd.sub (continuous_fst.const_smul s))
  let a v x := W.density v (g v x)
  have ca : Continuous (fun z : V 4 × V 4 => a z.1 z.2) :=
    (W.cd.continuous.comp continuous_fst).clm_apply cg
  have e : W.skim s f = fun x => ∫ v in drum, a v x := by funext x; rw [skim, scale]
  rw [e, mul_left_comm, fee, ← integral_mul_const]
  refine (localMass.integral drum_tank ca).trans (integral_mono_ae
    (drum_tank.int (localMass.cont ca))
    (drum_tank.int (W.cd.continuous.norm.mul continuous_const)) ?_)
  filter_upwards [ae_restrict_mem compact_drum.measurableSet] with v hv
  have ht : 1/2 ≤ v 0 := by darith [(drum_time hv).1]
  refine (localMass.lin _ (cg.comp (continuous_const.prodMk continuous_id))).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hv' : (-(s•v)) 0 ≤ 0 := neg_nonpos.mpr (mul_nonneg hs (by rarith [ht] : 0 ≤ v 0))
  change mass Λ (fun x => trim f (x-s•v)) ≤ _
  simp only [sub_eq_add_neg]
  refine (hf.trim_shift hv').trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) mass_nonneg)
  change Λ * -(s * v 0) ≤ _
  rarith [ht * mul_nonneg hs hΛ]

lemma mass_skim (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) (hf : Quiet f) :
    mass Λ (W.skim s f) ≤ W.fee * mass Λ f :=
  (W.mass_skim_exp hΛ hs hf).trans (mul_le_of_le_one_left (mul_nonneg W.fee_nonneg mass_nonneg)
    (Real.exp_le_one_iff.mpr (by rarith [mul_nonneg hs hΛ])))

lemma mass_run_int (R Λ : ℝ) (hf : Fine f) :
    mass Λ (W.run R f) ≤ ∫ s in Set.Icc 0 R, mass Λ (W.skim s f) := by
  rw [run_integral]
  exact localMass.integral (.of_cp isCompact_Icc) (W.cont_skim hf)

lemma mass_run (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hf : Quiet f) :
    mass Λ (W.run R f) ≤ R * (W.fee * mass Λ f) := by
  refine (W.mass_run_int _ _ hf.toFine).trans
    ((integral_mono_ae ((localMass.cont (W.cont_skim hf.toFine)).integrableOn_Icc)
      (integrable_const _) ((ae_restrict_mem measurableSet_Icc).mono
        fun _ hs => W.mass_skim hΛ hs.1 hf)).trans ?_)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hR, sub_zero]

lemma mass_run_discount (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hf : Quiet f) :
    Λ * mass Λ (W.run R f) ≤ 2 * (W.fee * mass Λ f) := by
  let g s := Real.exp (-Λ/2*s)
  have c : Continuous g := (continuous_const.mul continuous_id).rexp
  have d s : HasDerivAt (fun t => -2*g t) (Λ * g s) s := by
    unfold g
    convert! (((hasDerivAt_id' s).const_mul (-Λ/2)).exp).const_mul (-2) using 1
    rarith
  have h : Λ * ∫ s in Set.Icc 0 R, g s ≤ 2 := by
    rw [← integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
        ((continuous_const.mul c).intervalIntegrable ..)]
    unfold g
    rw [mul_zero, Real.exp_zero]
    rarith [Real.exp_pos (-Λ/2 * R)]
  refine (mul_le_mul_of_nonneg_left ((W.mass_run_int _ _ hf.toFine).trans
    (integral_mono_ae ((localMass.cont (W.cont_skim hf.toFine)).integrableOn_Icc)
      ((c.mul continuous_const).integrableOn_Icc) ((ae_restrict_mem measurableSet_Icc).mono
        fun _ hs => W.mass_skim_exp hΛ hs.1 hf))) hΛ).trans ?_
  simp only [Pi.mul_apply]
  rw [integral_mul_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg W.fee_nonneg mass_nonneg)

lemma mass_send (hΛ : 0 ≤ Λ) (hf : Quiet f) :
    (1+Λ) * mass Λ (W.send f) ≤ ((reach+2) * W.fee) * mass Λ f := by
  rw [send]
  rarith [W.mass_run hΛ reach_pos.le hf, W.mass_run_discount hΛ reach_pos.le hf]

end

/-! ## Smoothing -/

def derived (i : Fin 4) : Wavelet E F where
  density := pd i W.density
  cd := W.cd.pd i (by simp)
  off := off_pd W.off i

lemma ibp {f : Fld E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ∫ v in drum, W.density v (pd i f v) =
      -(∫ v in drum, (W.derived i).density v (f v)) := by
  have h := drum_pd (W.cd.clm_apply hf) (fun v hv => by rw [W.off v hv]; rfl) i
  have he v : pd i (fun v => W.density v (f v)) v =
      W.density v (pd i f v) + (W.derived i).density v (f v) :=
    (((W.cd.differentiable (by simp) v).hasFDerivAt).clm_apply
      (hf.differentiable (by simp) v).hasFDerivAt).pd
  simp only [he] at h
  rw [integral_add
    (drum_tank.int (W.cd.continuous.clm_apply (hf.pd (m := ∞) i (by simp)).continuous))
    (drum_tank.int ((W.derived i).cd.continuous.clm_apply hf.continuous))] at h
  exact eq_neg_of_add_eq_zero_left h

omit [Setup] in
lemma pd_sample {f : Fld E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x v : V 4) (s : ℝ) :
    pd i (fun v => f (x-s•v)) v = -s • pd i f (x-s•v) := by
  refine (((hf.differentiable (by simp) _).hasFDerivAt.comp v
    (((hasFDerivAt_id v).const_smul s).const_sub x)).pd).trans ?_
  rw [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, map_neg,
    map_smul, neg_smul]; rfl

lemma scale_derived {f : Fld E} (hf : ContDiff ℝ ∞ f) (s : ℝ) (i : Fin 4) :
    s • W.scale s (pd i f) = (W.derived i).scale s f := by
  funext x
  have h := W.ibp (hf.comp (show ContDiff ℝ ∞ (fun v => x-s•v) from
    contDiff_const.sub ((contDiff_const (c := s)).smul contDiff_id))) i
  change ∫ v in drum, W.density v (pd i (fun v => f (x-s•v)) v) = _ at h
  simp only [pd_sample hf, map_smul, integral_smul] at h
  rw [neg_smul, neg_inj] at h
  rw [Pi.smul_apply, scale, scale]
  exact h

variable [UIdx] {f : Fld E} {s Λ R : ℝ}

lemma skim_derived (hf : Quiet f) (s : ℝ) (i : Fin 4) :
    s • W.skim s (pd i f) = (W.derived i).skim s f := by
  rw [skim, hf.trim_pd, W.scale_derived hf.trim.cd, skim]

def diffs (W : Wavelet E F) : Word → Wavelet E F
  | [] => W
  | i::l => diffs (W.derived i) l

lemma skim_diffs (hf : Quiet f) (s : ℝ) (l : Word) :
    s^l.length • W.skim s (pds l f) = (W.diffs l).skim s f := by
  induction l generalizing W with
  | nil => simp [diffs]
  | cons i l ih =>
    rw [List.length_cons, pow_succ, mul_smul, pds_cons, W.skim_derived (hf.pds l), ih, diffs]

lemma mass_skim_pds (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) (hf : Quiet f) (l : Word) :
    s^l.length * mass Λ (W.skim s (pds l f)) ≤ (W.diffs l).fee * mass Λ f := by
  have h := (W.diffs l).mass_skim hΛ hs hf
  rw [← W.skim_diffs hf, mass, localMass.smul, abs_of_nonneg (pow_nonneg hs _)] at h
  exact h

lemma tail_integral (hR : 0 ≤ R) (hm : R ≤ reach) (hf : Fine f) :
    W.send f - W.run R f = fun x => ∫ s in Set.Icc R reach, W.skim s f x := by
  rw [send, run_integral, run_integral]
  funext x
  have c : Continuous (fun s => W.skim s f x) :=
    (W.cont_skim hf).comp (continuous_id.prodMk continuous_const)
  simp only [Pi.sub_apply, integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le hm,
    ← intervalIntegral.integral_of_le reach_pos.le, sub_eq_iff_eq_add',
    intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable ..) (c.intervalIntegrable ..)]

lemma mass_tail_second (hΛ : 0 ≤ Λ) (hR : 0 < R) (hm : R ≤ reach)
    (hf : Quiet f) (i j : Fin 4) :
    R * mass Λ (W.send (pd i (pd j f)) - W.run R (pd i (pd j f))) ≤
      (W.diffs [i,j]).fee * mass Λ f := by
  let C := (W.diffs [i,j]).fee * mass Λ f
  have hc : 0 ≤ C := mul_nonneg (fee_nonneg _) mass_nonneg
  let g := pd i (pd j f)
  have hg : Fine g := (hf.toFine.pd j).pd i
  have hs (s : ℝ) (hs : s ∈ Set.Icc R reach) : s ≠ 0 := (hR.trans_le hs.1).ne'
  have hint : ContinuousOn (fun s => C / s^2) (Set.Icc R reach) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun s hs' => pow_ne_zero 2 (hs s hs')
  rw [W.tail_integral hR.le hm hg]
  refine (mul_le_mul_of_nonneg_left ((localMass.integral
    (.of_cp isCompact_Icc) (W.cont_skim hg)).trans
    (integral_mono_ae (localMass.cont (W.cont_skim hg)).integrableOn_Icc
      (hint.integrableOn_compact isCompact_Icc) ?_)) hR.le).trans ?_
  · exact (ae_restrict_mem measurableSet_Icc).mono fun s hs' =>
      (le_div_iff₀' (sq_pos_of_ne_zero (hs s hs'))).mpr
        (W.mass_skim_pds hΛ (hR.le.trans hs'.1) hf [i,j])
  · have hd s (hs' : s ∈ Set.Icc R reach) :
        HasDerivAt (fun t => -C/t) (C/s^2) s := by
      simpa only [zero_mul, mul_one, zero_sub, neg_neg] using!
        (hasDerivAt_const s (-C)).div (hasDerivAt_id' s) (hs s hs')
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -C/t)]
    · rw [mul_sub, mul_div_cancel₀ _ hR.ne', sub_neg_eq_add]
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hR.le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) reach_pos.le))
    · rwa [Set.uIcc_of_le hm]
    · exact hint.intervalIntegrable_of_Icc hm

end Wavelet

/-! ## Bound versions -/

omit [Setup] in
lemma le_bound {a b : Hy ℝ} {c : ℝ} (ha : Ev (0 ≤ a)) (h : Ev (a ≤ c * b)) :
    a ≲ b :=
  Bound.trans (.of_le ha h) (by vgrow [])

variable {Λ R : Hy ℝ} {f : HF E}

namespace Wavelet
variable (W : Wavelet E F)

lemma bound_skim (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R)) (hf : Ev (Quiet f)) :
    mass Λ (W.skim R f) ≲ mass Λ f :=
  le_bound (.of_forall mass_nonneg) (filter_all _ => W.mass_skim ¡hΛ ¡hR ¡hf)

lemma bound_skim_pds (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R)) (hf : Ev (Quiet f))
    (l : Word) :
    R^l.length * mass Λ (W.skim R (pds l f)) ≲ mass Λ f :=
  le_bound (filter_all _ => mul_nonneg (pow_nonneg ¡hR _) mass_nonneg)
    (filter_all _ => W.mass_skim_pds ¡hΛ ¡hR ¡hf l)

lemma bound_skim_pd (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R)) (hf : Ev (Quiet f))
    (i : Fin 4) :
    R * mass Λ (W.skim R (pd i f)) ≲ mass Λ f := by
  simpa using! W.bound_skim_pds hΛ hR hf [i]

lemma bound_run (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R)) (hf : Ev (Quiet f)) :
    mass Λ (W.run R f) ≲ R * mass Λ f :=
  le_bound (.of_forall mass_nonneg)
    (filter_all _ => (W.mass_run ¡hΛ ¡hR ¡hf).trans (mul_left_comm ..).le)

lemma bound_run_discount (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R)) (hf : Ev (Quiet f)) :
    Λ * mass Λ (W.run R f) ≲ mass Λ f :=
  le_bound (filter_all _ => mul_nonneg ¡hΛ mass_nonneg)
    (filter_all _ => (W.mass_run_discount ¡hΛ ¡hR ¡hf).trans (mul_assoc ..).ge)

lemma bound_send (hΛ : Ev (0 ≤ Λ)) (hf : Ev (Quiet f)) :
    (1+Λ) * mass Λ (W.send f) ≲ mass Λ f :=
  le_bound (filter_all _ => mul_nonneg (add_nonneg zero_le_one ¡hΛ) mass_nonneg)
    (filter_all _ => W.mass_send ¡hΛ ¡hf)

lemma bound_send' (hΛ : Ev (0 ≤ Λ)) (hf : Ev (Quiet f)) :
    mass Λ (W.send f) ≲ mass Λ f :=
  (W.bound_run hΛ (.of_forall reach_pos.le) hf).trans (by vgrow [])

lemma bound_tail_second (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 < R)) (hm : Ev (R ≤ reach))
    (hf : Ev (Quiet f)) (i j : Fin 4) :
    R * mass Λ (W.send (pd i (pd j f)) - W.run R (pd i (pd j f))) ≲ mass Λ f :=
  le_bound (filter_all _ => mul_nonneg (¡hR).le mass_nonneg)
    (filter_all _ => W.mass_tail_second ¡hΛ ¡hR ¡hm ¡hf i j)

end Wavelet

variable [CompleteSpace F] (W : Wavelet E F) {v v' p : ℝ}

namespace Fathom

variable {K : Budget} {A : Hy ℝ}

lemma skim (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R)) (hq : Ev (Quiet f))
    (hf : Fathom K slab Λ A f) : Fathom K slab Λ A (W.skim R f) :=
  ⟨filter_all _ => W.fine_act (.point R) ¡hf.fine,
    (K.of_bound (W.bound_skim hΛ hR hq)).trans hf.bound⟩

lemma run (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R)) (hq : Ev (Quiet f))
    (hf : Fathom K slab Λ A f) : Fathom K slab Λ (R*A) (W.run R f) :=
  ⟨filter_all _ => W.fine_act (.range R) ¡hf.fine,
    (K.of_bound (W.bound_run hΛ hR hq)).trans (.mul (.refl _) hf.bound)⟩

lemma send (hΛ : Ev (0 ≤ Λ)) (hq : Ev (Quiet f))
    (hf : Fathom K slab Λ A f) : Fathom K slab Λ A (W.send f) :=
  ⟨filter_all _ => W.fine_send ¡hf.fine,
    (K.of_bound (W.bound_send' hΛ hq)).trans hf.bound⟩

end Fathom

lemma Surf.skim (hR : Ev (0 ≤ R)) (hq : Ev (Quiet f))
    (hf : Sea v f) : Sea v (W.skim R f) :=
  (hf.fathom.skim W (.of_forall le_rfl) hR hq).surf

lemma Surf.send (hq : Ev (Quiet f)) (hf : Sea v f) : Sea v (W.send f) :=
  (hf.fathom.send W (.of_forall le_rfl) hq).surf

lemma Surf.run (hR : Ev (0 ≤ R)) (hr : Size v' R) (hq : Ev (Quiet f))
    (hf : Sea v f) : Sea (v'+v) (W.run R f) := by
  apply Fathom.surf
  simp only [wp_add]
  exact (hf.fathom.run W (.of_forall le_rfl) hR hq).to
    ((Size.real.mp hr).mul (.refl _))

lemma Peak.run (hR : Ev (0 ≤ R)) (hr : Size v' R) (hq : Ev (Quiet f))
    (hf : Peak slab v f) : Peak slab (v'+v) (W.run R f) := by
  refine ⟨filter_all _ => W.fine_act (.range R) ¡hf.fine, fun hx => ?_⟩
  obtain ⟨c,hc,hp,h⟩ := Fathom.val_bound (K := loss) (fun x hx => (hf.val hx).bound)
  unfold Size
  simp only [wp_add]
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => W.run_sup ¡hR ¡hq ¡hp ¡h ¡hx)) (by vgrow [hc,Size.real.mp hr])

lemma Peak.send (hq : Ev (Quiet f)) (hf : Peak slab v f) :
    Peak slab v (W.send f) := by
  simpa only [zero_add] using!
    hf.run W (.of_forall reach_pos.le) (.const _) hq

lemma Spot.send (hq : Ev (Quiet f)) (hf : Spot slab p v f) :
    Spot slab p v (W.send f) := by
  refine ⟨filter_all _ => W.fine_send ¡hf.fine, fun l x hx => ?_⟩
  exact (((hf.pds l).peak.send W (filter_all _ => (¡hq).pds l)).val hx).congr
    (filter_all _ => congrFun (W.send_pds ¡hq l) x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
