module

public import OAI.Analysis.Calculus.JetBounds.Inverse
public import OAI.Analysis.ODE.CompleteFlow.Regularity
public import OAI.Analysis.Calculus.JetBounds.Integral

/-!
# Jet estimates for flows

* Small velocity or short time.
* Polynomial bounds under linear stability, separating off the linear part and using
  Duhamel and a quadratic remainder estimate in jet norm.

Bootstrap on the homogeneous jet so the composition estimate applies. To obtain
joint estimates when velocity jets are also controlled in time, we reduce to
the spatial result in two extra dimensions, carrying the endpoints as variables.

## Spatial estimates: short time
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates

namespace OAI.Analysis.ODE

@[expose] public noncomputable section

namespace CompleteFlow

open Function Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FastNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E → E} {I : Set ℝ} {a b : ℝ} {x : E}
  {m : ℕ∞ω} {k : ℕ} {σ r R M : ℝ} {P : ℝ}

omit [CompleteSpace E] in
lemma SpatialContDiffOn.jetSeminorm_cont {T F : Type*}
    [TopologicalSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (T × E)} {f : T → E → F} (hf : SpatialContDiffOn k f S) :
    ContinuousOn (fun p => jetSeminorm k σ r (f p.1) p.2) S := by
  simp_rw [jetSeminorm_eq_sum]
  refine continuousOn_finsetSum _ fun i hi => continuousOn_const.mul (hf.cont _ ?_).norm
  exact_mod_cast Finset.mem_range.mp hi

namespace CompleteVelocity

lemma flow_jetSeminorm_cont (hv : CompleteVelocity m v I) (ha : a ∈ I) (hk : k ≤ m) :
    ContinuousOn (fun t => jetSeminorm k σ r (flow v a t) x) I :=
  SpatialContDiffOn.jetSeminorm_cont ((hv.flow_cx ha).of_le hk)
    (σ := σ) (r := r) |>.comp' (f := fun t => (t, x))
    (continuousOn_id.prodMk (continuousOn_const (c := x))) (fun _ ht => ⟨ht, trivial⟩)

lemma jetNorm_disp_le_of_jetSeminorm (hv : CompleteVelocity m v I)
    (ha : a ∈ I) (hb : b ∈ I) (hk : k ≤ m)
    (h : ∀ t ∈ uIcc a b, JetBoundAt k σ R (v t) (flow v a t x) M)
    (hf : ∀ t ∈ uIcc a b, jetSeminorm k σ r (flow v a t) x ≤ R) :
    JetBoundAt k σ r (fun y => flow v a b y - y) x (|b - a| * M) := by
  simp_rw [hv.flow_disp ha hb]
  replace hv := hv.mono_uIcc ha hb
  have hf' := (hv.flow_cx left_mem_uIcc).of_le hk
  refine SpatialContDiffOn.jetAt_interval_const
    ((hv.cx.of_le hk).comp hf' (fun _ hp => ⟨hp.1, trivial⟩)) univ_mem ?_
  exact fun t ht => (h t ht).comp' (hf'.smooth ⟨ht, trivial⟩) (hf t ht)

theorem jetNorm_disp_short (hv : CompleteVelocity m v I) (ha : a ∈ I) (hb : b ∈ I) (hk : k ≤ m)
    (hR : 0 ≤ R)
    (h : ∀ t ∈ uIcc a b, JetBoundAt k σ R (v t) (flow v a t x) M)
    (hsmall : |b - a| * M < R / 2) :
    JetBoundAt k σ (R / 2) (fun y => flow v a b y - y) x (|b - a| * M) := by
  apply hv.jetNorm_disp_le_of_jetSeminorm ha hb hk h
  have hid : jetSeminorm k σ (R / 2) (fun x => x) x ≤ R / 2 :=
    jetSeminorm_id.trans (max_eq_right (by positivity)).le
  have sub := hv.ord.uIcc_subset ha hb
  refine fun t ht => (bootstrap_uIcc ((hv.flow_jetSeminorm_cont ha hk).mono sub) ?_ ?_ t ht).le
  · rw [flow_self]; exact hid.trans (half_le_self hR)
  intro s hs hf
  have hd := hv.jetNorm_disp_le_of_jetSeminorm ha (sub hs) hk
    (fun _ hu => h _ (uIcc_subset_uIcc_left hs hu)) hf
  have add := jetSeminorm_add (σ := σ) (r := R / 2) contDiffAt_id hd.smooth
  simp only [id_eq, add_sub_cancel] at add
  refine (add.trans (add_le_add hid hd.hle)).trans_lt ?_
  rw [← lt_sub_iff_add_lt', sub_half]
  exact (mul_le_mul_of_nonneg_right (abs_sub_left_of_mem_uIcc hs)
    (h _ hs).nonneg).trans_lt hsmall

/-- Displacement jet estimate with velocity controlled in a small ball. -/
theorem jetNorm_disp_ball (hv : CompleteVelocity m v I) (ha : a ∈ I) (hb : b ∈ I) (hk : k ≤ m)
    (hR : 0 ≤ R)
    (h : ∀ t ∈ uIcc a b, JetBoundOn k σ R (v t) (Metric.closedBall x (R / 2)) M)
    (hsmall : |b - a| * M < R / 2) :
    JetBoundAt k σ (R / 2) (fun y => flow v a b y - y) x (|b - a| * M) := by
  refine hv.jetNorm_disp_short ha hb hk hR (fun t ht => h t ht _ ?_) hsmall
  have hm : 0 ≤ R / 2 := by positivity
  rw [Metric.mem_closedBall, dist_eq_norm]
  have sub := hv.ord.uIcc_subset ha hb
  refine (bootstrap_uIcc (((hv.solves ha x).continuousOn.mono sub).sub
    (continuousOn_const (c := x))).norm (by simpa) ?_ t ht).le
  intro s hs hw
  simp only [Pi.sub_apply]
  rw [hv.flow_disp ha (sub hs)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ hu => (h _ (uIcc_subset_uIcc_left hs (uIoc_subset_uIcc hu)) _
      (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hw _ (uIoc_subset_uIcc hu))).norm_le)).trans_lt ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (abs_sub_left_of_mem_uIcc hs)
    (h _ hs x (by simpa)).nonneg).trans_lt hsmall

end CompleteVelocity

/-! ## Polynomial estimates -/

omit [CompleteSpace E] in
lemma SpatialContDiffOn.jetSeminorm_interval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F}
    (hf : SpatialContDiffOn k f (uIcc a b ×ˢ univ))
    (h : ∀ t ∈ uIcc a b, jetSeminorm k σ r (f t) x ≤ M) :
    jetSeminorm k σ r (fun y => ∫ t in a..b, f t y) x ≤ |b - a| * M := by
  have hi (y) : IntervalIntegrable (fun t => f t y) volume a b :=
    (hf.fiber (mem_univ y)).intervalIntegrable
  have hg : SpatialContDiffOn k (fun t y => f t y - f t x) (uIcc a b ×ˢ univ) :=
    hf.sub (hf.comp (cxOn_const x) (fun _ hp => ⟨hp.1, trivial⟩))
  rw [← jetNorm_center (SpatialContDiffOn.interval_contDiffAt hf (nat_le_infty k) univ_mem)]
  simp_rw [← intervalIntegral.integral_sub (hi _) (hi x)]
  exact (SpatialContDiffOn.jetAt_interval_const hg univ_mem (fun t ht => ⟨hg.smooth ⟨ht, trivial⟩, by
    rw [jetNorm_center (hf.smooth ⟨ht, trivial⟩)]
    exact h t ht⟩)).le

namespace CompleteVelocity

private lemma jetSeminorm_update (hv : CompleteVelocity m v (uIcc a b)) (hk : k ≤ m)
    (hr : 0 ≤ r) {d} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : ∀ t ∈ uIcc a b, jetSeminorm k σ R (v t) (flow v a t x) ≤ M)
    (hj : ∀ s ∈ uIcc a b, ‖fderiv ℝ (flow v s b) (flow v a s x)‖ ≤ M)
    (hf : ∀ t ∈ uIcc a b, jetSeminorm k σ r (flow v a t) x ≤ d * R) :
    jetSeminorm k σ r (flow v a b) x ≤ r * M + |b - a| * (M * (d^2 * M)) := by
  let A := linField v (fun t => flow v a t x)
  let L t := fund A t b
  let w t z := v t z - A t z
  let g t y := w t (flow v a t y)
  let G t y := L t (g t y)
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hb : b ∈ uIcc a b := right_mem_uIcc
  have hA : ContinuousOn A (uIcc a b) := hv.lin_cont (hv.solves ha x).continuousOn
  have hL : ContinuousOn L (uIcc a b) := fund_start_cont hv.ord hA hb
  have hL' : ∀ t ∈ uIcc a b, ‖L t‖ ≤ M := by
    intro t ht
    simpa only [(hv.flow_hasFDeriv_along ht hb (hv.solves ha x)).fderiv] using hj t ht
  have hf' := (hv.flow_cx ha).of_le hk
  have hv' := hv.cx.of_le hk
  have hw : SpatialContDiffOn k w (uIcc a b ×ˢ univ) :=
    hv'.sub ((cxOn_param (hA.comp' continuousOn_fst (fun _ hp => hp.1))).clm_apply cxOn_id)
  have hg : SpatialContDiffOn k g (uIcc a b ×ˢ univ) := hw.comp hf' (fun _ hp => ⟨hp.1, trivial⟩)
  have hG : SpatialContDiffOn k G (uIcc a b ×ˢ univ) :=
    (cxOn_param (hL.comp' continuousOn_fst (fun _ hp => hp.1))).clm_apply hg
  have heq : flow v a b = fun y => L a y + ∫ t in a..b, G t y := by
    funext y
    simpa only [flow_self, id_eq] using duhamel hv.ord hA ha hb (hg.fiber (mem_univ y))
      (y := fun t => flow v a t y)
      (fun t ht => by simpa only [g, w, add_sub_cancel] using hv.flow_deriv ha ht y)
  rw [heq]
  refine (jetSeminorm_add (L a).contDiff.contDiffAt
    (SpatialContDiffOn.interval_contDiffAt hG (nat_le_infty k) univ_mem)).trans (add_le_add ?_ ?_)
  · exact (jetSeminorm_clm _).trans (mul_le_mul (max_eq_right hr).le (hL' _ ha) (norm_nonneg _) hr)
  apply SpatialContDiffOn.jetSeminorm_interval hG
  intro t ht
  refine (jetSeminorm_map (L t) (hg.smooth ⟨ht, trivial⟩)).trans
    (mul_le_mul (hL' t ht) ?_ jetSeminorm_nonneg ((norm_nonneg _).trans (hL' _ ht)))
  refine (jetSeminorm_comp (hw.smooth ⟨ht, trivial⟩) (hf'.smooth ⟨ht, trivial⟩)).trans ?_
  refine (jetSeminorm_mono le_rfl le_rfl (hf t ht)).trans ?_
  exact (jetSeminorm_remainder (hv'.smooth ⟨ht, trivial⟩) hd hd').trans
    (mul_le_mul_of_nonneg_left (h t ht) (sq_nonneg _))

theorem jetNorm_disp_poly (hv : CompleteVelocity m v I) (ha : a ∈ I) (hb : b ∈ I) (hk : k ≤ m)
    (hP : 2 ≤ P) (hd : |b - a| ≤ P)
    (h : ∀ t ∈ uIcc a b, JetBoundAt k σ P⁻¹ (v t) (flow v a t x) P)
    (hj : ∀ t ∈ uIcc a b, ∀ s ∈ uIcc a t,
      ‖fderiv ℝ (flow v s t) (flow v a s x)‖ ≤ P) :
    JetBoundAt k σ (P^9)⁻¹ (fun y => flow v a b y - y) x (P^2) := by
  have hp : 1 ≤ P := by linarith
  refine (hv.jetNorm_disp_le_of_jetSeminorm ha hb hk h ?_).weaken (by rw [sq]; gcongr)
  let d := (P^6)⁻¹
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have sub := hv.ord.uIcc_subset ha hb
  intro t ht
  refine (le_of_lt ?_).trans (mul_le_of_le_one_left (by positivity) hd1)
  refine bootstrap_uIcc ((hv.flow_jetSeminorm_cont ha hk).mono sub) ?_ ?_ t ht
  · rw [flow_self]
    refine jetSeminorm_id.trans (max_le (by positivity) ?_)
    unfold d
    field_simp
    exact one_le_pow₀ hp
  intro s hs hf
  refine ((hv.mono_uIcc ha (sub hs)).jetSeminorm_update hk (by positivity) hd0 hd1
    (fun _ hu => (h _ (uIcc_subset_uIcc_left hs hu)).hle) (hj s hs) hf).trans_lt ?_
  calc
    _ ≤ (P^9)⁻¹ * P + P * (P * (d^2 * P)) := by
      gcongr; exact (abs_sub_left_of_mem_uIcc hs).trans hd
    _ < d * P⁻¹ := by unfold d; field_simp; nlinarith only [sq_nonneg (P - 1), hP]

end CompleteVelocity

/-! ## Linear stability of the time-augmented flow -/

lemma CompleteVelocity.flow_joint_diff (hv : CompleteVelocity m v univ) :
    Differentiable ℝ (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) := by
  simpa [differentiableOn_univ] using hv.flow_joint_one.differentiableOn one_ne_zero

theorem CompleteVelocity.flow_joint_fderiv (hv : CompleteVelocity m v univ)
    (a b : ℝ) (x : E) (h : ℝ × ℝ × E) :
    fderiv ℝ (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (a, b, x) h =
    h.1 • (-fderiv ℝ (flow v a b) x (v a x)) +
    h.2.1 • v b (flow v a b x) + fderiv ℝ (flow v a b) x h.2.2 := by
  let L := fderiv ℝ (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (a, b, x)
  have hd := (hv.flow_joint_diff (a, b, x)).hasFDerivAt
  have h1 : L (1, 0, 0) = -fderiv ℝ (flow v a b) x (v a x) :=
    (hd.comp_hasDerivAt (f := fun t => (t, b, x)) a
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (b, x)))).unique
      ((hv.flow_start_deriv (mem_univ a) (mem_univ b) x).hasDerivAt univ_mem)
  have h2 : L (0, 1, 0) = v b (flow v a b x) :=
    (hd.comp_hasDerivAt (f := fun t => (a, t, x)) b ((hasDerivAt_const _ a).prodMk
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x)))).unique
      ((hv.flow_deriv (mem_univ a) (mem_univ b) x).hasDerivAt univ_mem)
  have h3 : L (0, 0, h.2.2) = fderiv ℝ (flow v a b) x h.2.2 := by
    have hh := hd.comp (f := fun y => (a, b, y)) x ((hasFDerivAt_const a x).prodMk
      ((hasFDerivAt_const b x).prodMk (hasFDerivAt_id x)))
    exact DFunLike.congr_fun hh.fderiv.symm h.2.2
  change L h = _
  rw [← h1, ← h2, ← h3, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  ext <;> simp

lemma CompleteVelocity.flow_joint_norm (hv : CompleteVelocity m v univ) {P a b : ℝ} {x : E}
    (hP : 2 ≤ P)
    (ha : ‖v a x‖ ≤ P) (hb : ‖v b (flow v a b x)‖ ≤ P)
    (hj : ‖fderiv ℝ (flow v a b) x‖ ≤ P) :
    ‖fderiv ℝ (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (a, b, x)‖ ≤ P^3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [hv.flow_joint_fderiv]
  calc
    _ ≤ ‖h‖ * (P * P) + ‖h‖ * P + P * ‖h‖ := by
      refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul, norm_neg]
        gcongr
        · exact norm_fst_le _
        · exact (ContinuousLinearMap.le_opNorm ..).trans (by gcongr)
      · rw [norm_smul]
        exact mul_le_mul ((norm_fst_le _).trans (norm_snd_le _)) hb
          (norm_nonneg _) (norm_nonneg _)
      · exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul hj
          ((norm_snd_le _).trans (norm_snd_le _)) (norm_nonneg _) (by positivity))
    _ = (P^2 + 2 * P) * ‖h‖ := by ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sq_nonneg P)]

local notation "Z" => ℝ × ℝ × E

namespace TimeChange

def fst : Z →L[ℝ] ℝ := ContinuousLinearMap.fst ..
def snd : Z →L[ℝ] ℝ := (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
def thd : Z →L[ℝ] E := (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)
def duration : Z →L[ℝ] ℝ := snd - fst
def time (t : ℝ) : Z →L[ℝ] ℝ := (1 - t) • fst + t • snd

section
omit [CompleteSpace E]

lemma time_eq (t) (p : Z) : time t p = (1 - t) * p.1 + t * p.2.1 := rfl

@[simp] lemma time_zero (p : Z) : time 0 p = p.1 := by simp [time_eq]
@[simp] lemma time_one (p : Z) : time 1 p = p.2.1 := by simp [time_eq]

lemma duration_norm : ‖duration (E := E)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [two_mul]
  exact (norm_sub_le p.2.1 p.1).trans
    (add_le_add ((norm_fst_le _).trans (norm_snd_le _)) (norm_fst_le _))

lemma time_norm {t : ℝ} (ht : t ∈ Icc 0 1) (p : Z) :
    ‖time t p‖ ≤ ‖p‖ := by
  rw [time_eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  calc
    _ ≤ (1 - t) * ‖p‖ + t * ‖p‖ := add_le_add
      (mul_le_mul_of_nonneg_left (norm_fst_le _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (norm_snd_le _)) ht.1)
    _ = _ := by ring

lemma sample_norm {t : ℝ} (ht : t ∈ Icc 0 1) : ‖(time t).prod (thd (E := E))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  exact max_le (time_norm ht p) ((norm_snd_le p.2).trans (norm_snd_le p))

lemma between (p : Z) {s t : ℝ} (hs : s ∈ Icc 0 t) :
    time s p ∈ uIcc p.1 (time t p) := by
  simp only [time_eq, mem_uIcc]
  rcases le_total p.1 p.2.1 with h | h
  · left; constructor <;> nlinarith [hs.1, hs.2]
  · right; constructor <;> nlinarith [hs.1, hs.2]

lemma time_mem (p : Z) {s : ℝ} (hs : s ∈ Icc 0 1) : time s p ∈ uIcc p.1 p.2.1 := by
  simpa using between p hs

end

/-- Evolution on `[0,1]` instead of `[a,b]`, moving time at speed `b - a`. -/
def field (v : ℝ → E → E) (t : ℝ) (p : Z) : Z :=
  (0, 0, duration p • v (time t p) p.2.2)

variable (hv : CompleteVelocity m v univ) (hc : ContDiff ℝ m (uncurry v))
include hv

lemma solution (s : ℝ) (p : Z) :
    IsIntegralCurveOn (fun t => (p.1, p.2.1, flow v (time s p) (time t p) p.2.2))
      (field v) univ := by
  intro t _
  have ht : HasDerivAt (fun u => time u p) (duration p) t := by
    have h := hasDerivAt_id' t
    change HasDerivAt _ (p.2.1 - p.1) t
    rw [show p.2.1 - p.1 = -1 * p.1 + 1 * p.2.1 by ring]
    exact (((h.const_sub 1).mul_const p.1).add (h.mul_const p.2.1))
  have df := ((hv.flow_deriv (mem_univ (time s p))
    (mem_univ (time t p)) p.2.2).hasDerivAt univ_mem).scomp t ht
  have e := (hasDerivAt_const _ p.1).prodMk ((hasDerivAt_const _ p.2.1).prodMk df)
  exact e.hasDerivWithinAt

include hc

lemma vc : CompleteVelocity m (field v) univ := by
  apply CompleteVelocity.of_exists hv.one hv.order ordConnected_univ
  · apply cxOn_of_contDiff
    have h : ContDiff ℝ m (fun q : ℝ × Z => (time q.1 q.2, q.2.2.2)) := by
      simp only [time_eq]; fun_prop
    exact contDiff_const.prodMk (contDiff_const.prodMk
      ((duration.contDiff.comp contDiff_snd).smul (hc.comp h)))
  · exact fun s _ p => ⟨_, solution hv s p, by simp⟩

lemma flow_eq (s t : ℝ) (p : Z) :
    flow (field v) s t p = (p.1, p.2.1, flow v (time s p) (time t p) p.2.2) :=
  (vc hv hc).flow_eq' (mem_univ s) (mem_univ t) (solution hv s p) (by simp)

lemma jacobian_bound {s t : ℝ} {p : Z} {P : ℝ} (hP : 2 ≤ P)
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (ha : ‖v (time s p) p.2.2‖ ≤ P)
    (hb : ‖v (time t p) (flow v (time s p) (time t p) p.2.2)‖ ≤ P)
    (hj : ‖fderiv ℝ (flow v (time s p) (time t p)) p.2.2‖ ≤ P) :
    ‖fderiv ℝ (flow (field v) s t) p‖ ≤ P^3 := by
  let F (z : Z) := flow v z.1 z.2.1 z.2.2
  let B := (time s).prod ((time t).prod (thd (E := E)))
  let L := fderiv ℝ F (B p)
  rw [show flow (field v) s t = fun z => (fst z, snd z, (F ∘ B) z)
    from funext (flow_eq hv hc s t)]
  have hd : HasFDerivAt (F ∘ B) (L.comp B) p :=
    (hv.flow_joint_diff _).hasFDerivAt.comp p B.hasFDerivAt
  rw [(fst.hasFDerivAt.prodMk (snd.hasFDerivAt.prodMk hd)).fderiv]
  have hL : ‖L‖ ≤ P^3 := hv.flow_joint_norm hP ha hb hj
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hB : ‖B z‖ ≤ ‖z‖ := max_le (time_norm hs _) (max_le (time_norm ht _)
    ((norm_snd_le z.2).trans (norm_snd_le z)))
  have hz : ‖z‖ ≤ P^3 * ‖z‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith))
  exact max_le ((norm_fst_le z).trans hz)
    (max_le ((norm_fst_le z.2).trans ((norm_snd_le z).trans hz))
      ((L.le_opNorm (B z)).trans (mul_le_mul hL hB (norm_nonneg _) (by positivity))))

end TimeChange

/-! ## Joint estimates -/

namespace TimeChange

omit [CompleteSpace E] in
lemma jetNorm_field {p : Z} {t} (ht : t ∈ Icc 0 1) (hR : 0 ≤ R)
    (h : JetBoundAt k σ R (uncurry v) (time t p, p.2.2) M) :
    JetBoundAt k σ R (field v t) p ((|p.2.1 - p.1| + 2 * R) * M) := by
  have hd : JetBoundAt k σ R duration p (|p.2.1 - p.1| + 2 * R) := by
    refine (JetBoundAt.clm _).weaken ?_
    rw [max_eq_right hR, mul_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (duration_norm (E := E)) hR)
  have hh : JetBoundAt k σ R (fun q : Z => v (time t q) q.2.2) p M := by
    have hn := mul_le_of_le_one_left hR (sample_norm (E := E) ht)
    exact JetBoundAt.precomp ((time t).prod thd) (f := uncurry v) (z := p) h hn
  have hz : JetBoundAt k σ R (fun _ => (0 : ℝ)) p 0 := .zero
  exact (hz.prodMk (hz.prodMk (hd.smul hh))).weaken (by simp)

variable (hv : CompleteVelocity m v univ) (hc : ContDiff ℝ m (uncurry v))
include hv hc

lemma jetNorm_path (hR : 0 ≤ R)
    (h : ∀ t ∈ uIcc a b, JetBoundAt k σ R (uncurry v) (t, flow v a t x) M)
    {t} (ht : t ∈ Icc 0 1) :
    JetBoundAt k σ R (field v t) (flow (field v) 0 t (a, b, x)) ((|b - a| + 2 * R) * M) := by
  rw [flow_eq hv hc, time_zero]
  exact jetNorm_field ht hR (h _ (time_mem (a, b, x) ht))

lemma jacobian_path (hP : 2 ≤ P)
    (h : ∀ t ∈ uIcc a b, ‖v t (flow v a t x)‖ ≤ P)
    (hj : ∀ t ∈ uIcc a b, ∀ s ∈ uIcc a t,
      ‖fderiv ℝ (flow v s t) (flow v a s x)‖ ≤ P)
    {t} (ht : t ∈ uIcc 0 1) {s} (hs : s ∈ uIcc 0 t) :
    ‖fderiv ℝ (flow (field v) s t) (flow (field v) 0 s (a, b, x))‖ ≤ P^3 := by
  rw [flow_eq hv hc, time_zero]
  rw [uIcc_of_le zero_le_one] at ht
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Icc 0 1 := ⟨hs.1, hs.2.trans ht.2⟩
  have ht' := time_mem (a, b, x) ht
  refine jacobian_bound hv hc hP hs' ht (h _ (time_mem (a, b, x) hs')) ?_
    (hj _ ht' _ (between (a, b, x) hs))
  change ‖v (time t (a, b, x)) (flow v (time s (a, b, x)) (time t (a, b, x))
    (flow v a (time s (a, b, x)) x))‖ ≤ P
  rw [hv.flow_comp trivial trivial trivial]
  exact h _ ht'

lemma of_unit (h : JetBoundAt k σ r (fun p => flow (field v) 0 1 p - p) (a, b, x) M) :
    JetBoundAt k σ r (fun p : Z => flow v p.1 p.2.1 p.2.2 - p.2.2) (a, b, x) M := by
  simpa [flow_eq hv hc] using h.snd.snd

end TimeChange

namespace CompleteVelocity

open TimeChange

theorem jetNorm_disp_joint_short (hv : CompleteVelocity m v univ)
    (hc : ContDiff ℝ m (uncurry v)) (hk : k ≤ m)
    (hR : 0 ≤ R)
    (h : ∀ t ∈ uIcc a b, JetBoundAt k σ R (uncurry v) (t, flow v a t x) M)
    (hs : (|b - a| + 2 * R) * M < R / 2) :
    JetBoundAt k σ (R / 2) (fun p : Z => flow v p.1 p.2.1 p.2.2 - p.2.2)
      (a, b, x) ((|b - a| + 2 * R) * M) := by
  apply of_unit hv hc
  simpa only [sub_zero, abs_one, one_mul] using
    (vc hv hc).jetNorm_disp_short (mem_univ 0) (mem_univ 1) hk hR
      (fun t ht => jetNorm_path hv hc hR h (by simpa [uIcc_of_le] using ht))
      (by simpa)

theorem jetNorm_disp_joint (hv : CompleteVelocity m v univ)
    (hc : ContDiff ℝ m (uncurry v)) (hk : k ≤ m)
    (hP : 2 ≤ P) (hd : |b - a| ≤ P)
    (h : ∀ t ∈ uIcc a b, JetBoundAt k σ P⁻¹ (uncurry v) (t, flow v a t x) P)
    (hj : ∀ t ∈ uIcc a b, ∀ s ∈ uIcc a t,
      ‖fderiv ℝ (flow v s t) (flow v a s x)‖ ≤ P) :
    JetBoundAt k σ (P^27)⁻¹ (fun p : Z => flow v p.1 p.2.1 p.2.2 - p.2.2) (a, b, x) (P^6) := by
  have hP1 : 1 ≤ P := by linarith
  have hP3 : P ≤ P^3 := le_self_pow₀ hP1 (by decide)
  rw [pow_mul P 3 9, pow_mul P 3 2]
  apply of_unit hv hc
  refine (vc hv hc).jetNorm_disp_poly (mem_univ 0) (mem_univ 1) hk (hP.trans hP3)
    (by simpa using hP1.trans hP3) ?_
    (fun _ ht _ hs => jacobian_path hv hc hP (fun u hu => (h u hu).norm_le) hj ht hs)
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  refine ((jetNorm_path hv hc (by positivity) h ht).shrink
    (by gcongr)).weaken ?_
  calc
    _ ≤ (P + 2 * 1) * P := by
      gcongr
      exact inv_le_one_of_one_le₀ hP1
    _ ≤ P^2 * P := by gcongr; nlinarith
    _ = _ := by ring

end CompleteVelocity
end CompleteFlow

end

end OAI.Analysis.ODE
