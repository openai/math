module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Inds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp

/-!
## Threshold extraction in a cone
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology CAT SharedCat MeasureTheory

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}

variable [CAT0 X] [Zero X] [IsCone X] [Based X]

lemma disp_scale (ht : 0 < t) (x y : X) :
    disp (scale t x) (scale t y) = (disp x y).map (fun u => t*u) := by
  refine disp_eq_map ((disp_integrable x y).const_mul t) (fun a => ?_)
  obtain ⟨s,rfl⟩ : ∃ s, a = t*s := ⟨a/t,(mul_div_cancel₀ a ht.ne').symm⟩
  rw [← scale_shift ht.le,gap_scale_scale ht.le,← disp_call,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [posPart_def,← mul_sub,mul_max_of_nonneg _ _ ht.le,mul_zero]

lemma disp_scale_right (ht : 0 < t) (x : X) :
    disp 0 (scale t x) = (disp 0 x).map (fun u => t*u) := by
  simpa using disp_scale ht 0 x

/-- Extract the inclusive level at t via large positive slope n. -/
def ramp (n t : ℝ) (x : X) :=
  (shift 1 (scale n (shift (-t) x)) ⊓ shift 1 0) ⊔ 0

/-- Scalar analog. -/
def rampR (n t u : ℝ) := max (min (1 + n*(u-t)) 1) 0

@[fun_prop] lemma continuous_rampR (n t : ℝ) : Continuous (rampR n t) := by
  unfold rampR; fun_prop

lemma rampR_bounds (n t u : ℝ) : rampR n t u ∈ Icc 0 1 :=
  ⟨le_max_right .., max_le (min_le_right ..) zero_le_one⟩

lemma rampR_tendsto (t u : ℝ) : Tendsto (fun n => rampR n t u) atTop
    (𝓝 ((Ici t).indicator (fun _ => (1:ℝ)) u)) := by
  by_cases h : t ≤ u
  · rw [indicator_of_mem (mem_Ici.mpr h)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with n hn
    rw [rampR,min_eq_right, max_eq_left zero_le_one]
    exact le_add_of_nonneg_right (mul_nonneg hn (sub_nonneg.mpr h))
  · rw [indicator_of_notMem (mt mem_Ici.mp h)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1/(t-u))] with n hn
    rw [rampR,max_eq_right]
    exact (min_le_left ..).trans (by
      linarith only [(div_le_iff₀ (sub_pos.mpr (not_le.mp h))).mp hn])

lemma disp_ramp {n : ℝ} (hn : 0 < n) (t : ℝ) (x : X) :
    disp 0 (ramp n t x) = (disp 0 x).map (rampR n t) := by
  have hs (y : X) : disp 0 (y ⊔ 0) = (disp 0 y).map (fun u => max u 0) := by
    simpa using disp_sup_shift 0 y 0
  rw [ramp,hs,disp_inf_shift,disp_shift_right,disp_scale_right hn,disp_shift_right]
  iterate 4 rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext u
  simp [rampR,sub_eq_add_neg,add_comm]

section
omit [Based X]
section
omit [Loose X]

lemma ramp_nonneg (n t : ℝ) (x : X) : 0 ≤ ramp n t x := le_sup_right
lemma ramp_le (n t : ℝ) (x : X) : ramp n t x ≤ shift 1 0 :=
  sup_le inf_le_right (le_shift_self zero_le_one _)

lemma bound_ramp (n t : ℝ) (x : X) : Bound 0 (ramp n t x) :=
  Bound.of_window (a := 0) (by rw [shift_zero]; exact ramp_nonneg ..) (ramp_le ..)

end

lemma ramp_mono (n : ℝ) (hst : s ≤ t) (hxy : x ≤ y) :
    ramp n t x ≤ ramp n s y :=
  sup_le_sup (inf_le_inf
    (monotone_shift _ (scale_mono _ (shift_mono (neg_le_neg hst) hxy))) le_rfl) le_rfl

lemma ramp_anti (t : ℝ) (x : X) : Antitone (fun n => ramp n t x) := by
  have e (n : ℝ) : ramp n t x = shift 1 (scale n (shift (-t) x ⊓ 0)) ⊔ 0 := by
    simp [ramp,scale_inf]
  intro _ _ h
  simp only [e]
  exact sup_le_sup (monotone_shift _ (scale_anti_nonpos inf_le_right h)) le_rfl

end

lemma tendsto_moment_ramp (t : ℝ) (x : X) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n => ∫ u, u^k ∂disp 0 (ramp n t x)) atTop
      (𝓝 ((disp 0 x).real (Ici t))) := by
  have hl : Tendsto (fun n => ∫ u, rampR n t u ^ k ∂disp 0 x) atTop
      (𝓝 (∫ u, (Ici t).indicator (fun _ => (1:ℝ)) u ∂disp 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun n => by fun_prop) (Eventually.of_forall fun n =>
        Eventually.of_forall fun u => ?_) (integrable_const _) (Eventually.of_forall fun u => ?_)
    · obtain ⟨h₁,h₂⟩ := rampR_bounds n t u
      rw [Real.norm_of_nonneg (pow_nonneg h₁ _)]
      exact pow_le_one₀ h₁ h₂
    · convert (rampR_tendsto t u).pow k using 2
      simp [indicator, hk]
  rw [integral_indicator_const _ measurableSet_Ici,smul_eq_mul,mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [disp_ramp hn,integral_map (by fun_prop) (by fun_prop)]

variable [CompleteSpace X]

theorem exists_threshold (t : ℝ) (x : X) :
    ∃ u : Inds X, Tendsto (fun n => ramp n t x) atTop (𝓝 u.val) ∧
      size u = (disp 0 x).real (Ici t) := by
  obtain ⟨u,-,hu⟩ := exists_isGLB_anti (ramp_anti t x)
    ⟨0,by rintro _ ⟨n,rfl⟩; exact ramp_nonneg ..⟩
  have hv : vol u = (disp 0 x).real (Ici t) :=
    tendsto_nhds_unique hu.h2Vol (by simpa using tendsto_moment_ramp t x one_ne_zero)
  refine ⟨⟨u, ⟨ge_of_tendsto' hu (fun _ => ramp_nonneg ..),
    le_of_tendsto' hu (fun _ => ramp_le ..), ?_⟩⟩,hu,hv⟩
  rw [hv]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds.dist hu).pow 2) (tendsto_moment_ramp t x (by decide : 2 ≠ 0)) ?_
  exact Eventually.of_forall fun _ => (bound_ramp ..).near.disp_sq.symm

/-- Inclusive threshold indicator for any point. -/
def threshold (t : ℝ) (x : X) : Inds X := (exists_threshold t x).choose

theorem tendsto_ramp (t : ℝ) (x : X) :
    Tendsto (fun n => ramp n t x) atTop (𝓝 (threshold t x).val) :=
  (exists_threshold t x).choose_spec.1

theorem size_threshold (t : ℝ) (x : X) :
    size (threshold t x) = (disp 0 x).real (Ici t) :=
  (exists_threshold t x).choose_spec.2

lemma threshold_le_ramp (n t : ℝ) (x : X) :
    (threshold t x).val ≤ ramp n t x :=
  le_of_tendsto (tendsto_ramp t x) ((eventually_ge_atTop n).mono fun _ h => ramp_anti t x h)

lemma threshold_mono (hst : s ≤ t) (hxy : x ≤ y) :
    threshold t x ≤ threshold s y :=
  Inds.val_le.mp (le_of_tendsto_of_tendsto' (tendsto_ramp t x) (tendsto_ramp s y)
    (fun n => ramp_mono n hst hxy))

lemma antitone_threshold (x : X) : Antitone fun t => threshold t x :=
  fun _ _ h => threshold_mono h le_rfl

lemma threshold_shift (t r : ℝ) (x : X) :
    threshold t (shift r x) = threshold (t-r) x :=
  Inds.val_injective (tendsto_nhds_unique_of_eventuallyEq
    (tendsto_ramp ..) (tendsto_ramp ..) (Eventually.of_forall fun n => by
      simp only [ramp,shift_shift,show -(t-r) = -t+r by ring]))

lemma threshold_scale (t : ℝ) (hr : 0 < r) (x : X) :
    threshold t (scale r x) = threshold (t/r) x := by
  apply Inds.val_injective
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp t (scale r x))
    ((tendsto_ramp (t/r) x).comp (tendsto_id.atTop_mul_const hr)) ?_
  filter_upwards [eventually_ge_atTop 0] with n hn
  change ramp n t (scale r x) = ramp (n*r) (t/r) x
  rw [ramp,ramp, ← scale_scale hn hr.le,scale_shift hr.le,mul_neg,mul_div_cancel₀ _ hr.ne']

lemma threshold_top (h : shift t 0 ≤ x) : threshold t x = ⊤ := by
  rw [← size_eq_size_top, size_threshold,Inds.size_top,← disp_real_univ 0 x]
  refine measureReal_congr ((disp_ae_lower h).mono ?_)
  intro a ha
  exact propext ⟨fun _ => trivial, fun _ => ha⟩

lemma threshold_bot (h : x ≤ shift s 0) (hst : s < t) : threshold t x = ⊥ := by
  rw [← size_eq_zero,size_threshold,← measureReal_empty (μ := disp 0 x)]
  refine measureReal_congr ((disp_ae_upper h).mono ?_)
  intro a ha
  exact propext ⟨(ha.trans_lt hst).not_ge,False.elim⟩

lemma threshold_zero (t : ℝ) :
    threshold t (0:X) = if t ≤ 0 then ⊤ else ⊥ := by
  split
  · exact threshold_top (shift_le_self (by assumption) _)
  · exact threshold_bot (s := 0) (by simp) (not_le.mp (by assumption))

lemma threshold_one_ind (u : Inds X) : threshold 1 u.val = u := by
  apply eq_of_le_of_size_eq
  · rw [← Inds.val_le]
    exact (threshold_le_ramp 1 1 u.val).trans (by simp [ramp,u.le,u.nonneg])
  · rw [size_threshold,← u.isInd.vol_eq_tail zero_lt_one le_rfl,Inds.vol_val]

lemma threshold_ind (u : Inds X) (t : ℝ) :
    threshold t u.val = if t ≤ 0 then ⊤ else if t ≤ 1 then u else ⊥ := by
  split
  · exact threshold_top ((shift_le_self (by assumption) _).trans u.nonneg)
  split
  · rename_i h k
    symm; apply eq_of_le_of_size_eq
    · simpa [threshold_one_ind] using antitone_threshold u.val k
    · rw [size_threshold, ← u.isInd.vol_eq_tail (not_le.mp h) k,Inds.vol_val]
  · exact threshold_bot u.le (not_le.mp (by assumption))

variable [Tight X]
section
omit [CompleteSpace X] [Based X]

lemma ramp_inf (n t : ℝ) (x y : X) :
    ramp n t (x ⊓ y) = ramp n t x ⊓ ramp n t y := by
  simp only [ramp, shift_inf, scale_inf]
  have e (a b c : X) : (a ⊓ b) ⊓ c = (a ⊓ c) ⊓ (b ⊓ c) := by
    simp [inf_assoc]
  have d (a b : X) : (a ⊓ b) ⊔ 0 = (a ⊔ 0) ⊓ (b ⊔ 0) := by
    simpa [sup_comm (0:X)] using (distrib_scalar (near _ a) (near _ b) 0).1
  rw [e,d]

lemma ramp_sup (n t : ℝ) (x y : X) :
    ramp n t (x ⊔ y) = ramp n t x ⊔ ramp n t y := by
  simp only [ramp, shift_sup, scale_sup]
  have d (a b : X) : (a ⊔ b) ⊓ shift 1 0 = (a ⊓ shift 1 0) ⊔ (b ⊓ shift 1 0) := by
    simpa [inf_comm (shift 1 (0:X))] using (distrib_scalar (near _ a) (near _ b) 1).2
  rw [d]
  simp [sup_assoc]

end

@[simp] theorem threshold_inf (t : ℝ) (x y : X) :
    threshold t (x ⊓ y) = threshold t x ⊓ threshold t y := by
  apply Inds.val_injective
  rw [Inds.val_inf]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp t (x ⊓ y))
    ((tendsto_ramp t x).inf_nhds (tendsto_ramp t y)) (Eventually.of_forall fun _ => ramp_inf ..)

@[simp] theorem threshold_sup (t : ℝ) (x y : X) :
    threshold t (x ⊔ y) = threshold t x ⊔ threshold t y := by
  apply Inds.val_injective
  rw [Inds.val_sup]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp t (x ⊔ y))
    ((tendsto_ramp t x).sup_nhds (tendsto_ramp t y)) (Eventually.of_forall fun _ => ramp_sup ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
