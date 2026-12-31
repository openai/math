module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsExpose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Carrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Prediction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVFrozen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI

/-!
# Reading ordinary slots

Apply the abstract demodulation calculus to the actual slot fields.
Start by demodulating a band-cut wave on the two branches of the
frame, using analysis for slices, tightness, and the half-order
time estimate on the raw coefficients. Pass through operators in
the slot forecast, discarding elliptic-sized errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Visible

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Ultra.Auction

open Micro Ultra Gauge RM Front MeasureTheory Set
open scoped Matrix Real
open Action Carrier Prediction Years

/-! ## Spatial slices with sign -/

def keep {J : Type} (s : Sense) : MatOp (J × WaveIx) (J × WaveIx) :=
  MatOp.diag fun j => if j.2.1 = s then 1 else 0

lemma keep_ap {J : Type} (s : Sense) (x : Arr (J × WaveIx)) (j) :
    keep s x j = if j.2.1 = s then x j else 0 := by
  rw [keep, MatOp.diag_ap]; split <;> simp

lemma keep_mbd {J : Type} (s : Sense) : MBd 1 1 (keep (J := J) s) 1 :=
  .diag zero_le_one fun _ => by split <;> simp

section
variable [RakePt] [Period] {p R tc : ℝ}

lemma raw_row (x : Wave) (t) (s) :
    row (rawMail p R tc x) s t = keep s ((rake p R tc).coeff x t).ofLp :=
  funext fun _ => (keep_ap ..).symm

lemma read_keep [BaseAPI] (g : (rake p R tc).Tight p) (s) (t) (x : Wave) :
    read p R tc s t (keep s (atTime x t)) = row (rawMail p R tc x) s t := by
  rw [raw_row, Rake.coeff_apply]
  funext ⟨j, i⟩
  rw [keep_ap, ← pr_apply _ (Carrier.read _ _ _ _ _ _), g.pr_readFiber]
  split

  · rename_i h; change i.1 = s at h
    rw [show pr i (keep _ _) = pr i (atTime x t) from funext fun _ => by
      simp [pr_apply, keep_ap, h], ← h, ← g.pr_readFiber (sg := Prod.fst)]
    rfl
  · rename_i h; change i.1 ≠ s at h
    rw [show pr i (keep _ _) = 0 from funext fun _ => by simp [pr_apply, keep_ap, h], map_zero]; rfl

omit [Period] in
lemma display (s : Sense) (t) (b : Mail p R tc WaveIx)
    (a : V 3 → Matrix WaveIx WaveIx ℂ) :
    (rake p R tc).display t (fun _ => s) p (fun _ => a) (row b s t) =
      fun i => (a (p⁻¹ • (rake p R tc).freq t s i.1) *ᵥ b t s i.1) i.2 := by
  have e : (rake p R tc).display t (fun _ => s) p (fun _ => a) =
      MatOp.mmul (fun j => a (p⁻¹ • (rake p R tc).freq t s j)) := by
    ext ⟨j, k⟩ ⟨l, m⟩
    rw [Rake.display_get, MatOp.mmul_get, unit_apply]
    by_cases h : j = l <;> simp [h]
  rw [e]
  funext ⟨j, i⟩; exact MatOp.mmul_ap _ _ _ _

end

abbrev dust (p R : ℝ) := 1 / √(p * R)

section
variable [Request] [Design] [Scene] [RakeData] [Kit] [EnergyAPI] [BaseAPI]
    [RakeBasic] [FreezeAPI] {x : Hy RunField} {p R tc t : Hy ℝ}

omit [RakeData] [Kit] [EnergyAPI] [BaseAPI] [RakeBasic] [FreezeAPI] in
lemma one_le (k : RakeScale p R) : Ev (1 ≤ p) := by
  aprice [k.high, k.p_pos, k.R_pos, k.R_le]

lemma freeze (k : RakeScale p R) (s : Sense) (ht : Ev (t ∈ dWide R tc))
    (hx : Modest x) {a : Hy (V 3 → Matrix WaveIx WaveIx ℂ)}
    {X : Hy (SOp WaveIx WaveIx)}
    (h : Snap .space faint 1 p 1 128 1 X (fun _ => a)) :
    OBall faint 1
      (read p R tc s t (X (keep s (atTime (wavePart x) t))) -
        fun i => (a (p⁻¹ • (rake p R tc).freq t s i.1) *ᵥ
          rawMail p R tc (wavePart x) t s i.1) i.2)
      (dust p R) := by
  have f := (FreezeAPI.snap k ht (.of_forall zero_le_one) (one_le k) (.of_forall le_rfl)
    (.of_le (.of_forall zero_le_one) (one_le k)) h (fun _ => s) (fun _ => s)
      (.of_forall fun _ _ _ _ _ => rfl)).1
  refine ((f.ap ((RMB.of_mbd (.of_forall (keep_mbd s))).ap₁ (hx.wave_slice t))).trans ?_).congr ?_
  · unfold dust rakeWidth
    price [k.p_pos, k.R_pos, k.R_le]
  · filter_upwards [RakeBasic.structured k tc] with _ g
    rw [MatOp.sub_ap, (g.toTight.readFiber_rowFin _ _).mul_ap,
      (Rake.finite_rowFin _).mul_ap, read_keep g.toTight, display]
end

/-! ## TT error -/

lemma tt_equal [Period] [TimeAPI] [JointAPI] {w : Wave} (hw : IsTT w) (s : Sense) (t f) :
    RM.sp f (keep s (atTime w t)) =
      (sprojectTT ⊚ RM.sp f) (keep s (atTime w t)) := by
  have hT : sprojectTT (atTime w t) = atTime w t := by
    rw [← atTime_rowFin (T := sprojectTT) (rowFin_jointDegree _)]
    change atTime (projectTT w) t = _
    rw [hw]
  rw [sp_eq, show (keep s : SOp WaveIx WaveIx) = _ from
    (jointDegree_right (fun r _ => if r = s then 1 else 0)).symm, sprojectTT, jointDegree_mul]
  conv => lhs; rw [← hT, sprojectTT]
  simp only [← (rowFin_jointDegree _).mul_ap, jointDegree_mul]
  congr 3
  funext a b c; ring

lemma block_le {J I : Type} [Fintype I] [Fintype J] (v : J → Arr I) :
    √(∑ j, ‖v j‖ ^ 2) ≤ wnorm 1 (fun i : J × I => v i.1 i.2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨wnorm_nonneg .., ?_⟩
  rw [← (Rake.finite_fits ..).energy.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  simp only [Wt.one_apply, one_mul]
  refine Finset.sum_le_sum fun j _ => Real.le_sqrt (norm_nonneg _) (by positivity) |>.mp ?_
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun a => ‖v j a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

open scoped ContDiff

lemma rad_scale {p : ℝ} (hp : 0 < p) (ξ : V 3) :
    rad (p⁻¹ • ξ) = rad ξ / p := by
  rw [rad_smul, abs_of_pos (by positivity), div_eq_inv_mul]

section
variable [Request] [Design] [Scene] [RakeData] [Kit] [EnergyAPI] [BaseAPI]
    [RakeBasic] [FreezeAPI] [Stage] [LabelAPI] [Glide.SpatialTheory]
    {x : Hy RunField} {p R tc t : Hy ℝ}

lemma tt_err [SpectralAPI] [JointAPI] [TimeAPI] (hx : Modest x)
    (k : RakeScale p R) (ht : Ev (t ∈ dWide R tc)) (s : Sense) :
    let b : HMail p R tc WaveIx := rawMail p R tc (wavePart x)
    √(∑ j, ‖singleTT s ((rake p R tc).freq t s j) *ᵥ b t s j - b t s j‖ ^ 2)
      ≲[faint] 1 / √(p * R) := by
  let f (r : Sense) (y : ℝ) : ℂ := if r = s then profile (2 ^ 50) y else 0
  have smooth (r) : ContDiff ℝ ∞ (f r) := by
    unfold f; split
    · exact Complex.ofRealCLM.contDiff.comp (profile_ring (L := 2 ^ 50) (by norm_num)).smooth
    · exact contDiff_const
  obtain ⟨h, g⟩ := snap_sp (b := faint) (k := 1) smooth
    ⟨_, by norm_num, fun r y h => profile_support (L := 2 ^ 50) (by positivity)
      (fun e => h (by simp [f, e]))⟩ (one_le k) 128
  intro b
  apply Budget.Bound.trans (.of_le (.of_forall (Real.sqrt_nonneg _)) (.of_forall (block_le _)))
  apply RBall.norm
  refine ((freeze k s ht hx h).sub (freeze k s ht hx g)).congr ?_
  filter_upwards [LabelAPI.labels k tc, k.p_pos, ht, hx.tt] with _ a hp t' hw

  rw [tt_equal hw, sub_sub_sub_cancel_left]
  funext i
  have hb := a.cov_band t' s i.1
  have hc := a.cov_cmp t s i.1
  have hz : rad ((rake p R tc).freq t s i.1) ∈ zone p (2 ^ 50) :=
    ⟨by linarith only [hb.1, hc.2, hp], by linarith only [hb.2, hc.1, hp]⟩
  rw [Pi.sub_apply, rad_scale hp, ttMat_smul _ (inv_pos.mpr hp), ttMat_comm]
  simp only [f, plateau hp (by positivity) hz, Complex.ofReal_one]
  rw [Pi.sub_apply]
  refine congrArg (_ - ·) ?_
  simp [senseDiag, b, Matrix.mulVec_diagonal, rawMail]
  exact fun h k => (h k).elim

end

/-! ## Band-restricted wave and mail -/

abbrev collar := profile (2 ^ 19)

lemma collar_bound (t) : ‖(collar t : ℂ)‖ ≤ 1 := by
  unfold collar profile
  rw [Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

lemma full_on {p : ℝ} {k : S3.Freq} (h : collar (slam k / p) ≠ 0) :
    rakeDiag p k = 1 := by
  have hz := profile_support (by positivity) h
  simp [rakeDiag, rakeCut_one (by norm_num at hz ⊢; exact hz)]

def branch (p : ℝ) (s : Sense) (v : Wave) : Wave :=
  fun i => collar (slam i.1.2 / p) * (if i.2.1 = s then v i else 0)

lemma finite_branch (p : ℝ) (s : Sense) (v : Wave) (h : FinSupp (rakeSquare p v)) :
    FinSupp (branch p s v) := by
  apply h.subset; intro i hi
  obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hi
  simp only [ne_eq, Complex.ofReal_eq_zero] at a
  rw [Function.mem_support, rakeSquare_ap, full_on a, one_mul]
  simpa using (mt (fun e => by simp [e]) b)

lemma branch_slice [Period] (p : ℝ) (s : Sense) (v : Wave) (t) :
    atTime (branch p s v) t = ringOp collar p (keep s (atTime v t)) := by
  funext i
  rw [ringOp, MatOp.diag_ap, keep_ap, atTime_apply, atTime_apply]
  simp only [fiber_apply, branch]
  by_cases h : i.2.1 = s
  · simp only [h, ↓reduceIte]
    exact congrFun (map_smul ttoFn (_ : ℂ) _) _
  · simp only [h, ↓reduceIte, mul_zero]; exact congrFun (map_zero ttoFn) _

section
variable [Period] [RakePt]

lemma branch_square [BaseAPI] (p R tc : ℝ) (g : (rake p R tc).Tight p)
    (s : Sense) (v : Wave) (t) :
    let w := atTime (branch p s v) t
    (read p R tc s t)† (read p R tc s t w) = w := by
  intro w
  funext i; rw [g.readFiber_resolution]
  unfold w; rw [branch_slice, ringOp, MatOp.diag_ap]
  by_cases h : collar (slam i.1 / p) = 0
  · simp [h]
  · rw [full_on h, one_mul]

def thin (p R tc : ℝ) (v : Wave) : Mail p R tc WaveIx :=
  fun t s j => (collar (rad ((rake p R tc).freq t s j) / p) : ℂ) • rawMail p R tc v t s j

/-- Action on raw coefficients (as a diagonal matrix). -/
def mask (p R tc t : ℝ) (s : Sense) : MatOp (rake p R tc).Label (rake p R tc).Label :=
  MatOp.diag fun i =>
    if i.2.1 = s then collar (rad ((rake p R tc).freq t s i.1) / p) else (0 : ℂ)

lemma thin_row (p R tc : ℝ) (v : Wave) (t s) :
    row (thin p R tc v) s t = mask p R tc t s ((rake p R tc).coeff v t).ofLp := by
  funext i
  rw [mask, MatOp.diag_ap]
  simp [Carrier.row, Mail.flat, thin, rawMail]

omit [Period] in
lemma mask_mbd (p R tc t s) : MBd 1 1 (mask p R tc t s) 1 :=
  .diag zero_le_one fun i => by split; simpa using collar_bound _; simp

end

lemma collar_ring : RingCut collar := profile_ring (by norm_num)

lemma collar_lip : ∃ C, LipschitzWith C collar := by
  obtain ⟨L, -, hs⟩ := collar_ring.supp
  exact collar_ring.smooth.lipschitzWith_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc fun a => hs a) (by simp)

lemma mask_lip [StagePt] [RakePt] {p R tc t u : ℝ}
    (g : GoodLabels p R tc (rake p R tc)) (hp : 0 < p) (ht : t ∈ dTime R tc)
    (h : |t - u| ≤ 1) {C} (hc : LipschitzWith C collar) (s : Sense) :
    MBd 1 1 (mask p R tc t s - mask p R tc u s) (C * (0.01 * 2 ^ 46) * |t - u|) := by
  unfold mask
  rw [← map_sub]
  apply MBd.diag (by positivity)
  intro i
  simp only [Pi.sub_apply, Wt.one_apply, mul_one, one_mul]
  split
  · rw [← Complex.ofReal_sub, Complex.norm_real, mul_assoc]
    refine (hc.norm_sub_le ..).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp,
      show 0.01 * 2 ^ 46 * |t - u| *p = 0.01 * (2 ^ 46 * p) * |t - u| by ring]
    refine (abs_rad_sub_rad_le ..).trans ((g.freq_lip h ..).trans ?_)
    gcongr
    exact (g.cov_cmp ..).1.trans (g.cov_band (dTime_sub ht) ..).2
  · rw [sub_self, norm_zero]; positivity

section
variable [Request] [Design] [Scene] [RakeData] [Kit] [EnergyAPI] [BaseAPI]
    [RakeBasic] [FreezeAPI] [Stage] [LabelAPI] [Glide.SpatialTheory]
    [KitSym] [AlphaAPI] [SlotAPI] {x : Hy RunField} {p R tc t : Hy ℝ}

lemma thin_stream (hx : Modest x) (k : RakeScale p R) (tc : Hy ℝ) (s : Sense) :
    Carrier.Stream p R tc s (branch p s (wavePart x)) (row (thin p R tc (wavePart x)) s) 1 := by
  let b : Fetch p R tc WaveIx := fun t => ((rake p R tc).coeff (wavePart x) t).ofLp
  have lab := LabelAPI.labels k tc
  have hb (t : Hy ℝ) : OBall faint 1 (b t) 1 :=
    ((RMB.of_mbd (lab.mono fun g => g.toTight.matrix_mbd t)).ap₁ (hx.wave_slice t)).congr
      (.of_forall (by intro; simp [b, Rake.coeff_apply]))
  have w : Post (dTime R tc) (fun t =>
      Carrier.read p R tc s t (atTime (branch p s (wavePart x)) t)
        - row (thin p R tc (wavePart x)) s t) (1 / √p) := by
    majorize [post_in sub_m, yard R tc] with t B ht y
    have f := freeze k s (ht.mono fun h => dTime_sub h) hx
      (Glide.SpatialTheory.snap_ring collar_ring (one_le k) 128)
    refine (f.trans ?_).congr ?_
    · unfold dust; price [k.p_pos, k.R_pos, y]
    · filter_upwards [k.p_pos] with _ hp
      rw [branch_slice]
      congr 1; funext i
      simp [rad_scale hp, row, Mail.flat, thin, Matrix.smul_mulVec, Complex.real_smul]

  obtain ⟨a, path, pa, he⟩ := hx.coeff_path k tc
  have eq : Ev (EqOn (fun t => (a t).ofLp) b (dTime R tc)) :=
    he.mono fun g _ h => congrArg _ (g _ (dTime_sub h))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, w⟩, ?_⟩
  · exact (hx.square_finite p).mono fun h => Lit.of_fin (finite_branch _ _ _ h)
  · intro t
    have m : OMB faint 1 1 (ringOp (I := WaveIx) collar p) 1 :=
      RMB.of_mbd (.of_forall (.diag zero_le_one fun i => by simpa using collar_bound _))
    exact (m.ap₁ ((RMB.of_mbd (.of_forall (keep_mbd s))).ap₁ (hx.wave_slice t))).congr
      (.of_forall (branch_slice ..).symm)
  · filter_upwards [lab, path, eq] with _ g ha e
    have h : ContinuousOn b (dTime R tc) :=
      (by exact ((PiLp.continuous_ofLp _ _).comp ha.continuous).continuousOn.congr e.symm)
    apply continuousOn_pi.mpr; intro i
    simp only [thin_row, mask, MatOp.diag_ap]
    refine Continuous.continuousOn ?_ |>.mul (continuousOn_pi.mp h i)
    split
    · exact Complex.continuous_ofReal.comp (collar_ring.smooth.continuous.comp
        ((continuous_rad.comp (g.freq_cont ..)).div_const _))
    · exact continuous_const
  · intro t _
    exact ((RMB.of_mbd (.of_forall (mask_mbd p R tc t s))).ap₁ (hb t)).congr
      (.of_forall (thin_row ..).symm)
  · majorize [w] with t B h
    refine ((read_omb k tc s t).dag_one.ap₁ h).congr ?_
    filter_upwards [lab] with _ g
    rw [map_sub, branch_square p R tc g.toTight]
  · intro e
    have pd : (fun t => ‖tdiff e a t‖) ≲g[faint, L2 volume] √|e| := by
      apply GBound.lof_lpNorm (path.mono fun h => (h.diff_path e).memLp.norm)
      refine Budget.Bound.trans (.of_le (.of_forall lpNorm_nonneg)
        (path.mono fun h => (lpNorm_norm (h.diff_path e).memLp.aestronglyMeasurable _).le.trans
          (lp_diff_le_T R h e))) ?_
      price [pa]
    majorize [post_in overlap_m, yard_time R tc (overlap R tc e), pd.major.restrict] with t B ht y d
    have db : OBall faint 1 (b (t + e) - b t) (√|e| * B) := by
      apply RBall.iff.mpr
      refine ⟨.of_forall (Rake.finite_fits ..), Budget.Bound.trans (.of_ev_eq ?_) d⟩
      filter_upwards [eq, ht] with _ g h
      rw [← Rake.norm_toLp, ← g h.1, ← g h.2, Real.norm_of_nonneg (norm_nonneg _)]
      rfl
    have le : Ev (|e| ≤ 1) := by
      filter_upwards [ht, k.R_le] with _ h hr
      obtain ⟨g, g'⟩ := h
      change |t - tc| ≤ _ at g
      change |t + e - tc| ≤ _ at g'
      rw [abs_le] at g g' ⊢
      constructor <;> linarith only [g.1, g.2, g'.1, g'.2, hr]
    obtain ⟨C, hc⟩ := collar_lip
    have dm : OMB faint 1 1 (mask p R tc (t + e) s - mask p R tc t s)
        (C * (0.01 * 2 ^ 46) * |e|) := by
      apply RMB.of_mbd
      filter_upwards [lab, k.p_pos, ht, le] with _ g hp h hl
      simpa using mask_lip (u := t) g hp h.2 (by simpa) hc s
    simp only [one_mul]
    refine (((RMB.of_mbd (.of_forall (mask_mbd p R tc (t + e) s))).ap₁ db).add
      ((dm.ap (hb t)).trans ?_)).congr ?_
    · price [le, y (ht.mono And.left), k.R_pos, k.R_le]
    · exact .of_forall (by
        intro
        rw [thin_row, thin_row, map_sub, MatOp.sub_ap]
        unfold b; abel)

end

/-! ## Recover filtered fields -/

def stripWave (p : ℝ) (v : Wave) :=
  branch p .pos v + branch p .neg v

lemma strip_narrow {p q : ℝ} (hp : 0 < p) (h : q ∈ Icc (p / 8) (8 * p)) (v : Wave) :
    (∀ i, slam i.1.2 ∈ Icc (q / 65536) (65536 * q) → stripWave p v i = v i) ∧
    Function.support (stripWave p v) ⊆ Function.support v := by
  constructor
  · intro i hi
    rw [stripWave, Pi.add_apply, branch, branch, collar, plateau hp (by norm_num)]
    · cases i.2.1 <;> simp
    · exact ⟨by linarith only [hi.1, h.1], by linarith only [hi.2, h.2]⟩
  · intro i hi hv
    exact hi (by simp [stripWave, branch, hv])

section
variable [Request] [Design] [Scene] [RakeData] [Kit] [EnergyAPI] [BaseAPI]
    [RakeBasic] [FreezeAPI] [Stage] [LabelAPI] [GlideAPI]
    [KitSym] [AlphaAPI] [SlotAPI] [DemodAPI] [LampAPI] {x : Hy RunField} {p q R tc : Hy ℝ}
    {I : Type} [Fintype I]
    {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}

variable [SnapAPI]

omit [LampAPI] in
lemma predicted (hx : Modest x) (k : RakeScale p R)
    (near : Ev (q ∈ Icc (p / 8) (8 * p))) (sel : Selector q O a)
    {w : Turn} {g : Hy RawField} {A : Hy (COp WaveIx I)} {B : Hy (COp RawIx I)}
    (hp : Predict q x g w O a A B) :
    Demod p R tc (√p) (A (wavePart x)) (w.send p R tc a x) := by
  have f : Demod p R tc 1 (stripWave p (wavePart x)) (thin p R tc (wavePart x)) :=
    join k (.of_forall rfl) (thin_stream hx k tc _) (thin_stream hx k tc _)
  have u := sel.one_le
  have v := near.mono fun h => h.2
  have z := near.mono fun h => h.1
  refine ((f.snap_expanded ((hp.wave _).mono_budget (Budget.base_le _))
    (by aprice [u]) u (.of_forall le_rfl) (by price [u])
    (by price [u, z, k.p_pos])).mono ?_).congr ?_ ?_
  · price [k.R_pos, k.R_le, k.p_pos, u, v]
  · filter_upwards [hp.narrow, k.p_pos, near] with _ h h' n
    exact h _ (strip_narrow h' n _).1 (strip_narrow h' n _).2
  · filter_upwards [sel.support, LabelAPI.labels k tc, near, k.p_pos] with _ h lab n pp
    intro t _
    funext s j
    rw [Turn.send, carry, carry]
    by_cases e : a ((rake p R tc).site t s j) ((rake p R tc).cov t s j) = 0
    · cases w <;> simp [Turn.waveSym, Turn.baseSym, e]
    obtain ⟨lo, hi⟩ := h _ _ e
    obtain ⟨l, r⟩ := lab.cov_cmp t s j
    rw [thin, collar, plateau pp (by positivity), Complex.ofReal_one, one_smul]
    exact ⟨by linarith only [lo, r, n.1, pp], by linarith only [hi, l, n.2, pp]⟩

public theorem provideExpose [TimeAPI] [JointAPI] [SpectralAPI] : ExposeAPI where
  tt_err hx _ _ _ _ h ht s := tt_err hx h ht s
  demod_predict hx _ _ _ k tc near _ _ sel _ _ _ _ hp := predicted hx k near sel hp
  demod {I} _ {x} hx {p q R} k tc near _ _ sel w := by
    have v := near.mono fun h => h.2
    have u := sel.one_le
    obtain ⟨g, f⟩ := hx.forecast u (by price [k.p_pos, k.p_poly, v, u])
    obtain ⟨A, B, h⟩ := f.predict sel w
    have r := omit_ell h u (f.price.lit.mono Lit.fits) f.price.l2 (by price [u])
    refine ((DemodAPI.of_small k r.lit ?_ ?_).add (predicted hx k near sel h)).congr
      (.of_forall (sub_add_cancel ..)) (.of_forall (by intro; rw [zero_add]; exact fun _ _ => rfl))
    · exact fun t => (r.slice t).trans (by price [u, v, k.p_pos])
    · refine Budget.Bound.trans (.of_le (.of_forall (dStrip_nonneg ..))
        ((r.lit.and k.R_le).mono fun g => g.1.dStrip_le g.2)) (r.l2.trans ?_)
      price [k.p_pos]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Visible.provideExpose

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Visible
