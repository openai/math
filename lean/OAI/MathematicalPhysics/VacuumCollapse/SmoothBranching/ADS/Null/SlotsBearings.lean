module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastNullAPISlotsDemod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo

/-!
# Position, spatial frequency, and full frequency of frame packets

(p)-size, symmetry, sign, speed. The quantities compared live
in right-frame components, including along the perturbed rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Ultra Front Action WGeo WGeo.Ray _root_.Set
open scoped Real Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

lemma rad_le' {n : ℕ} (hn : n ≤ 4) (x : V n) : rad x ≤ 2 * ‖x‖ := by
  refine (rad_le x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply Real.sqrt_le_iff.mpr
  norm_num
  exact_mod_cast hn

def view (s : Sense) (x : Mat 4 4 × V 3) := rootCov (solderMetric x.1) s x.2
def box (r : ℝ) :=
  Metric.closedBall (1 : Mat 4 4) r ×ˢ {x : V 3 | rad x ∈ Icc (1 / 2) 2}

lemma uniform :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ s, ∀ x ∈ box r, ∀ y ∈ box r,
      rad (view s x - view s y) ≤ L * dist x y := by
  have hc : ContDiff ℝ 1 solderMetric :=
    (contDiff_id.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_id
  have ho : RootOpen (solderMetric 1) := by simpa [solderMetric] using eta_reg.base
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hc.continuous.tendsto 1).eventually ho.eventually)
  have hk : IsCompact (box r) :=
    (isCompact_closedBall ..).prod ((isCompact_rad_le 2).of_isClosed_subset
      (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2))
  have he (s : Sense) : ∃ K, LipschitzOnWith K (view s) (box r) := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    intro x hx
    have hn := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.2.1)
    have hd : ContDiffAt ℝ 1 (view s) x :=
      RootOpen.cd_rootCov (A := fun z => solderMetric z.1) (x := x)
        (hr' hx.1) s (hc.comp contDiff_fst).contDiffAt contDiffAt_snd hn
    obtain ⟨K, T, hT, hK⟩ := hd.exists_lipschitzOnWith
    exact ⟨K, T, mem_nhdsWithin_of_mem_nhds hT, hK⟩
  choose K h using he
  obtain ⟨M, hM⟩ := (finite_range K).bddAbove
  refine ⟨r, 2 * (M + 1 : ℝ), hr, by positivity, fun s x hx y hy => (rad_le' le_rfl _).trans ?_⟩
  rw [mul_assoc, ← dist_eq_norm]
  refine mul_le_mul_of_nonneg_left (((h s).dist_le_mul _ hx _ hy).trans
    (mul_le_mul_of_nonneg_right ?_ dist_nonneg)) (by norm_num)
  exact (NNReal.coe_le_coe.mpr (hM (mem_range_self s))).trans (by linarith)

lemma radS (p : S3) : rad p.1 = 1 := by rw [rad, p.2, Real.sqrt_one]

variable [FlowTheory]

lemma step {g : Ray.Metric} (hg : Good g) {C δ : ℝ} (he : Estimates g 1 1 1 1 C δ)
    (hδ : δ ≤ 0.01) (s : Sense) {p p' : S3} {v v' : V 3} (hv : rad v = 1)
    {t t' : ℝ} (ht : |t' - t| ≤ 1) (h : flow g s t t' (p, v) = (p', v')) :
    rad (p.1 - p'.1) ≤ 2 * |t' - t| ∧ rad (v - v') ≤ 2 * δ * |t' - t| := by
  have hn := rad_pos_iff.mp (show 0 < rad v by rw [hv]; exact zero_lt_one)
  have b : band 1 1 (pack (p, v)) :=
    ⟨⟨(radS p).ge, (radS p).le⟩, ⟨hv.ge, hv.le⟩⟩
  have q := he.chord hg zero_lt_one s ht b
  rw [liftFlow_pack, h, liftFlow_pack, pack_flow_empty _ _ _ hn, Prod.norm_def, max_le_iff] at q
  dsimp [pack] at q
  constructor
  · generalize hz : t' - t = z at *
    let w := Ray.frame p.1 (s.val • dir v)
    let u := Real.cos z • p.1 + Real.sin z • w
    rw [show p.1 - p'.1 = ((1 - Real.cos z) • p.1 - Real.sin z • w) - (p'.1 - u) by
      unfold u; rw [sub_smul, one_smul]; abel]
    have hw : rad w = 1 := (rad_frame ..).trans (rad_s_dir s hn)
    refine (rad_sub_le ..).trans ((add_le_add (rad_sub_le ..)
      ((rad_le' le_rfl _).trans (mul_le_mul_of_nonneg_left q.1 (by norm_num)))).trans ?_)
    rw [rad_smul, rad_smul, radS, hw, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one z))]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := z), Real.abs_sin_le_abs (x := z),
      mul_le_mul_of_nonneg_right ht (abs_nonneg z),
      mul_le_mul_of_nonneg_right hδ (abs_nonneg z), sq_abs z, abs_nonneg z]
  · rw [rad_sub_comm, mul_assoc]
    exact (rad_le' (by decide) _).trans (mul_le_mul_of_nonneg_left q.2 (by norm_num))

variable {r L δ : ℝ} (hl : ∀ s, ∀ x ∈ box r, ∀ y ∈ box r,
      rad (view s x - view s y) ≤ L * dist x y)
include hl

omit [FlowTheory] in
lemma variation (hL : 0 < L) (s : Sense) {A B : Mat 4 4}
    (ha : dist A 1 ≤ r) (hb : dist B 1 ≤ r) {v w : V 3} (hv : 0 < rad v)
    {d : ℝ} (hd : d ≤ 1 / 2) (hab : dist A B ≤ d)
    (hvw : rad ((rad v)⁻¹ • v - (rad v)⁻¹ • w) ≤ d) :
    rad (view s (A, v) - view s (B, w)) ≤ rad v * (L * d) := by
  let x := (rad v)⁻¹ • v; let y := (rad v)⁻¹ • w
  have hi := inv_pos.mpr hv
  have hx : rad x = 1 := by rw [rad_smul, abs_of_pos hi, inv_mul_cancel₀ hv.ne']
  have hy := abs_le.mp (((abs_rad_sub_rad_le x y).trans hvw).trans hd)
  rw [hx] at hy
  have g := hl s (A, x) ⟨ha, show rad x ∈ Icc (1 / 2) 2 by rw [hx]; norm_num⟩ (B, y)
    ⟨hb, show rad y ∈ Icc (1 / 2) 2 from mem_Icc.mpr
      ⟨by linarith only [hy.2], by linarith only [hy.1]⟩⟩
  have e : dist (A, x) (B, y) ≤ d := max_le hab ((norm_le_rad _).trans hvw)
  replace g := g.trans (mul_le_mul_of_nonneg_left e hL.le)
  unfold view x y at g
  rw [rootCov_smul _ _ hi.le, rootCov_smul _ _ hi.le, ← smul_sub, rad_smul, abs_of_pos hi] at g
  exact (inv_mul_le_iff₀ hv).mp g

omit [FlowTheory] in
lemma comparison (hL : 0 < L) (hd0 : 0 < δ) (hd : δ ≤ 1 / 2) (dr : δ ≤ r)
    (ld : L * δ ≤ 0.1) (s : Sense) {A : Mat 4 4} (ha : dist A 1 ≤ δ)
    {v : V 3} (hv : 0 < rad v) :
    let u := view s (A, v);
    -(s.val * u 0) ∈ Icc (0.9 * rad v) (1.1 * rad v) ∧
      rad u ∈ Icc (rad v) (2 * rad v) := by
  intro u
  have e := variation hl hL s (ha.trans dr) ((dist_self 1).le.trans (hd0.le.trans dr)) hv hd ha
    (w := v) (by simpa using hd0.le)
  replace e := (norm_le_pi_norm _ 0).trans ((norm_le_rad _).trans (e.trans
    (mul_le_mul_of_nonneg_left ld hv.le)))
  rw [Pi.sub_apply, show view s (1, v) 0 = -(s.val * rad v) by
    simp [view, solderMetric, rootCov, hroot_eta], Real.norm_eq_abs] at e
  have h := abs_le.mp e
  have sg : s.val = 1 ∨ s.val = -1 := abs_eq (by norm_num) |>.mp (Sense.abs_val _)
  have b : -(s.val * u 0) ∈ Icc (0.9 * rad v) (1.1 * rad v) := by
    rcases sg with g|g <;> rw [g] at h ⊢ <;> dsimp [u] <;> constructor <;> linarith only [h.1, h.2]
  refine ⟨b, ?_⟩
  have sq : rad u ^ 2 = (-(s.val * u 0)) ^ 2 + rad v ^ 2 := by
    rw [neg_sq, mul_pow, ← sq_abs s.val, Sense.abs_val, one_pow, one_mul, rad_sq, rad_sq,
      dotProduct, Fin.sum_univ_succ, sq]
    apply congrArg (u 0 * u 0 + ·)
    unfold dotProduct
    exact Finset.sum_congr rfl (fun i _ => by fin_cases i <;> rfl)
  have hs := pow_le_pow_left₀ (by linarith only [b.1, hv]) b.2 2
  constructor
  · apply le_of_sq_le_sq _ (rad_nonneg _)
    rw [sq]; exact le_add_of_nonneg_left (sq_nonneg _)
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq, hs, sq_nonneg (rad v)]

lemma goods [StagePt] (hL : 0 < L) (hd0 : 0 < δ) (hd : δ ≤ 0.005) (dr : δ ≤ r)
    (ld : L * δ ≤ 0.1) {p R tc : ℝ} (hp : 0 < p) (hR : 0 < R) {k : Rake}
    (hk : k.Structured p R tc)
    {g : Ray.Metric} (hg : Good g) {C : ℝ} (he : Estimates g 1 1 1 1 C δ)
    (ray : ∀ t₀ t s j, flow g s t₀ t (k.pos t₀ s j, k.freq t₀ s j) =
      (k.pos t s j, k.freq t s j))
    (ha : ∀ z, dist (bothSolder pump z) 1 ≤ δ)
    (hb : ∀ y z, dist (bothSolder pump y) (bothSolder pump z) ≤ δ * dist y z) :
    GoodLabels p R tc k := by
  have ne t s j : k.freq t s j ≠ 0 := by
    have b := (hk.freq_band tc (by rw [sub_self, abs_zero]; positivity) s j).1
    have h := hg.flow_ne s tc t (p := (k.pos tc s j, k.freq tc s j))
      (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) b))
    rwa [ray] at h
  have pos t s j := rad_pos_iff.mpr (ne t s j)
  have cmp t s j := comparison hl hL hd0 (by linarith only [hd]) dr ld s
    (ha (k.site t s j)) (pos t s j)
  have short {t t'} (ht : |t - t'| ≤ 1) (s j) :
      rad ((k.pos t s j).1 - (k.pos t' s j).1) ≤ 2 * |t - t'| ∧
      rad (k.freq t s j - k.freq t' s j) ≤ 0.01 * rad (k.freq t s j) * |t - t'| ∧
      rad (k.cov t s j - k.cov t' s j) ≤ rad (k.freq t s j) * |t - t'| := by
    have hi := inv_pos.mpr (pos t s j)
    have e := hg.flow_smul s t t' (p := (k.pos t s j, k.freq t s j)) (ne t s j) hi
    rw [ray] at e; dsimp only at e
    have h := step hg he (by linarith only [hd]) s (by
      rw [rad_smul, abs_of_pos hi, inv_mul_cancel₀ (pos t s j).ne']) (by rwa [abs_sub_comm]) e
    rw [abs_sub_comm] at h
    refine ⟨h.1, ?_, ?_⟩
    · rw [mul_comm 0.01, mul_assoc, ← inv_mul_le_iff₀ (pos t s j)]
      rw [← abs_of_pos hi, ← rad_smul, smul_sub]
      exact h.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) (abs_nonneg _))
    · have he' : dist (k.site t s j) (k.site t' s j) ≤ 2 * |t - t'| :=
        max_le (by rw [Real.dist_eq]; linarith only [abs_nonneg (t - t')])
          ((norm_le_rad _).trans h.1)
      refine (variation hl hL s ((ha _).trans dr) ((ha _).trans dr) (pos t s j)
        ?_ ?_ h.2).trans (mul_le_mul_of_nonneg_left ?_ (pos t s j).le)
      · linarith only [hd, mul_le_mul_of_nonneg_left ht hd0.le]
      · exact (hb _ _).trans ((mul_le_mul_of_nonneg_left he' hd0.le).trans
          (by apply le_of_eq; ring))
      · linarith only [mul_le_mul_of_nonneg_right ld (abs_nonneg (t - t')), abs_nonneg (t - t')]
  have speed t t' s j : rad ((k.pos t s j).1 - (k.pos t' s j).1) ≤ 2 * |t - t'| := by
    rcases le_total |t - t'| 1 with b|b
    · exact (short b s j).1
    · refine (rad_sub_le ..).trans ?_; rw [radS, radS]; linarith only [b]
  refine ⟨hk, speed, (fun t t' s j => (norm_le_rad _).trans (speed t t' s j)),
    ?_, (fun t s j => (cmp t s j).1), (fun t s j => (cmp t s j).2),
    (fun h s j => (short h s j).2.1), (fun h s j => (short h s j).2.2), ?_, ne,
    (fun t s j => rad_pos_iff.mp ((pos t s j).trans_le (cmp t s j).2.1)), ?_⟩
  · intros
    simp only [Rake.cov, Rake.site, hk.pos_neg, hk.freq_neg, rootCov_neg]
  · intro s j
    apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.continuousAt_iff.mpr
    intro ε he
    have hp' := pos t s j
    refine ⟨min 1 (ε / rad (k.freq t s j)), by positivity, ?_⟩
    intro y hy; rw [dist_comm, Real.dist_eq, lt_min_iff] at hy
    rw [dist_comm]
    exact lt_of_le_of_lt ((norm_le_rad _).trans (short hy.1.le s j).2.2)
      ((lt_div_iff₀' hp').mp hy.2)
  · intro t ht s j
    have b := hk.freq_band t ht s j
    exact ⟨b.1.trans ((norm_le_rad _).trans (cmp t s j).2.1), (cmp t s j).2.2.trans (by
      linarith only [rad_le' (by decide) (k.freq t s j), b.2])⟩

omit hl

public theorem provideLabel [ShortTheory] [Request] [Design] [Scene] [Years.Pace] [Yard]
    [RakeData] [Stage] [Kit] [StageDuo] [RakeDynamics] [RakeBasic] [YardOptics] :
    LabelAPI where
  labels h tc := by
    obtain ⟨r, L, hr, hL, g⟩ := uniform
    obtain ⟨δ, hd, hh⟩ := exists_between (show 0 < min 0.005 (min r (0.1 / L)) by positivity)
    obtain ⟨h1, h2, h3⟩ := show δ ≤ 0.005 ∧ δ ≤ r ∧ δ ≤ 0.1 / L by
      simpa only [le_min_iff] using hh.le
    have b := YardOptics.circ.close
    obtain ⟨C, -, e⟩ := b.short 1 1 1 zero_lt_one
    have s : Ev (kitSize ≤ δ) :=
      (kitSize_small.lt_mul hd).mono fun b => (le_abs_self _).trans (by simpa using b.le)
    filter_upwards [h.p_pos, h.R_pos, RakeBasic.structured h tc, b.good, e δ hd,
      RakeDynamics.rays h tc, s, StageDuo.bound, StageDuo.lip] with _ a b c d e f m u v
    refine goods g hL hd h1 h2 ((le_div_iff₀' hL).mp h3) a b c d e f ?_ ?_
    · intro z; rw [dist_eq_norm]; exact (u [] (by decide) z).trans m
    · exact fun y z => (v [] (by decide) y z).trans (mul_le_mul_of_nonneg_right m dist_nonneg)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.provideLabel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
