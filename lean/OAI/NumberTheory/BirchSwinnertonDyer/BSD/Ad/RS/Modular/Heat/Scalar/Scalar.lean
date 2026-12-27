module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Variation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Average
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Coupled submean inequality

On the unit disk suppose `Δs ≥ 4a(t-A)`, `Δt ≥ -4B` with a,B nonnegative.
If on the boundary `s ≤ E`, then at the center

```
s + a(t-A-B) ≤ E.
```

Here s,t are integrable and t bounded above; the inequalities are weak,
the boundary condition means essential limsup, and the conclusion also
means essential limsup. See `Scalar.coupled`.

For smooth fields, t-A has circle mean ≥ t(center)-A-B. Thus the
rotational average of s has Laplacian ≥ `4a(t(center)-A-B)`, yielding the
estimate. For general fields apply to mollifications on slightly smaller
disks and at nearby centers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

namespace Scalar

open Real (circleAverage)
open InnerProductSpace
open scoped Laplacian ContDiff

variable {s t : ℂ → ℝ} {a A B E R : ℝ} {w : ℂ}

lemma turn_dist (w z : ℂ) {u} (hu : u ∈ sphere (0:ℂ) |(1:ℝ)|) :
    dist (w + u*z) w = ‖z‖ := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,show ‖u‖=1 by simpa using hu,one_mul]

lemma circle_low (ht : ContDiff ℝ 2 t) (hB : 0 ≤ B)
    (hl : ∀ z ∈ ball w R, -4 * B ≤ Δ t z) (hR : R ≤ 1) (z : ℂ) (hz : ‖z‖ < R) :
    t w - B ≤ circleAverage (fun u ↦ t (w + u*z)) 0 1 := by
  by_cases h : z = 0
  · simpa [h, Real.circleAverage_const] using sub_le_self (t w) hB
  rw [← radial_eq]
  have hq : ContDiff ℝ 2 (fun x ↦ ‖x-w‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hj : ContDiff ℝ 2 (B • fun x ↦ ‖x-w‖^2) := hq.const_smul B
  have hg : ContDiff ℝ 2 (t + B • fun x ↦ ‖x-w‖^2) := (ht.add (hq.const_smul B))
  have he := le_average_of_laplacian (c:=w) (norm_pos_iff.mpr h) hg.continuous.continuousOn
    (fun _ _ ↦ hg.contDiffAt) (fun x hx ↦ by
      rw [ht.contDiffAt.laplacian_add hj.contDiffAt,
        laplacian_smul B hq.contDiffAt,laplacian_sq,smul_eq_mul]
      linarith [hl x (ball_subset_ball hz.le hx)])
  have hb := hj.continuous.continuousOn.circleIntegrable (c:=w) (norm_nonneg z)
  rw [Real.circleAverage_add (ht.continuous.continuousOn.circleIntegrable (norm_nonneg _)) hb] at he
  have hb' := Real.circleAverage_mono_on_of_le_circle (a:=B) hb (fun x hx ↦ by
    have : ‖x-w‖ = ‖z‖ := by simpa [dist_eq_norm] using hx
    simp only [Pi.smul_apply,smul_eq_mul,this]
    exact mul_le_of_le_one_right hB (pow_le_one₀ (norm_nonneg _) (hz.le.trans hR)))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_self,
    norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
  linarith

lemma radial_sub (hs : ContDiff ℝ 2 s) (ht : Continuous t) (ha : 0 ≤ a)
    (hl : ∀ z ∈ ball w R, 4 * a * (t z - A) ≤ Δ s z)
    {c : ℝ} (hc : ∀ z : ℂ, ‖z‖ < R →
      c < circleAverage (fun u ↦ t (w + u*z)) 0 1 - A) :
    SubOn (fun z ↦ circleAverage (fun u ↦ s (w + u*z)) 0 1 -
      a*c*‖z‖^2) (ball 0 R) := by
  intro z hz
  let M := circleAverage (fun u ↦ t (w + u*z)) 0 1
  have hc' : c < M - A := hc z (by simpa using hz)
  let d u := t (w + u*z) - (M - c)
  have hd : Continuous d := by unfold d; fun_prop
  have he : circleAverage d 0 1 = c := by
    have hg : Continuous (fun u ↦ t (w + u*z)) := by fun_prop
    rw [Real.circleAverage_fun_sub (hg.continuousOn.circleIntegrable zero_le_one)
      (continuousOn_const.circleIntegrable zero_le_one),Real.circleAverage_const]
    exact sub_sub_cancel _ _
  -- Uniform strict Laplacian lower bound near z.
  have ho : IsOpen {p : ℂ × ℂ | d p.2 < t (w + p.2*p.1) - A} :=
    isOpen_lt (hd.comp continuous_snd) (by fun_prop)
  obtain ⟨N,P,hN,_,hzN,hP,hNP⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=z)) (isCompact_sphere 0 |1|) ho (by
      rintro ⟨_,u⟩ ⟨rfl,_⟩
      dsimp [d]
      linarith)
  let f (y u : ℂ) := s (w + u*y) - a*d u*‖y‖^2
  have cs := hs.continuous
  have hsub u (hu : u ∈ sphere (0:ℂ) |(1:ℝ)|) :
      SubOn (fun y ↦ f y u) (ball 0 R ∩ N) := by
    let p (y : ℂ) := w + u*y
    have hs' : ContDiff ℝ 2 (s ∘ p) := hs.comp (by unfold p; fun_prop)
    have hq : ContDiff ℝ 2 (fun y : ℂ ↦ ‖y‖^2) := contDiff_id.norm_sq ℝ
    have hq' : ContDiff ℝ 2 ((a*d u) • fun y : ℂ ↦ ‖y‖^2) := hq.const_smul (a*d u)
    refine subOn_of_laplacian (isOpen_ball.inter hN)
      (fun _ _ ↦ (hs'.sub hq').contDiffAt) (fun y hy ↦ ?_)
    change 0 ≤ Δ (s ∘ p - (a*d u) • fun y : ℂ ↦ ‖y‖^2) y
    have hp : AnalyticAt ℂ p y := by unfold p; fun_prop
    have hp' : ‖deriv p y‖ = 1 := by simpa [p] using hu
    have hpR : p y ∈ ball w R := (turn_dist w y hu).trans_lt (by simpa using hy.1)
    rw [hs'.contDiffAt.laplacian_sub hq'.contDiffAt, laplacian_comp hs.contDiffAt hp,
      hp',one_pow,one_mul,laplacian_smul _ hq.contDiffAt,smul_eq_mul,
      show Δ (fun y : ℂ ↦ ‖y‖^2) y = 4 by simpa using laplacian_sq y 0]
    have hd' : d u < t (p y) - A := @hNP (y,u) ⟨hy.2,hP hu⟩
    linear_combination hl _ hpR + 4 * a * hd'.le
  refine (subOn_circle (f:=f) (isOpen_ball.inter hN) ?_ hsub z
    ⟨hz,hzN rfl⟩).congr (.of_forall fun y ↦ ?_)
  · unfold Function.uncurry f
    fun_prop
  · have hc : Continuous (fun u ↦ s (w + u*y)) := by fun_prop
    have ef : f y = (fun u ↦ s (w + u*y)) - (a*‖y‖^2) • d := by
      ext; simp [f]; ring
    have hd' : Continuous ((a*‖y‖^2) • d) := continuous_const.smul hd
    dsimp only
    rw [ef,Real.circleAverage_sub (hc.continuousOn.circleIntegrable zero_le_one)
      (hd'.continuousOn.circleIntegrable zero_le_one),Real.circleAverage_smul,he,smul_eq_mul]
    ring

lemma coupled_smooth (hs : ContDiff ℝ 2 s) (ht : ContDiff ℝ 2 t)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hR : R ∈ Ioc 0 1)
    (hs' : ∀ z ∈ ball w R, 4 * a * (t z - A) ≤ Δ s z)
    (ht' : ∀ z ∈ ball w R, -4 * B ≤ Δ t z)
    (he : ∀ z ∈ sphere w R, s z ≤ E) :
    s w + a * (t w - A - B) * R^2 ≤ E := by
  apply le_of_tendsto (tendsto_const_nhds.add
    (((show Tendsto (fun x ↦ x) (𝓝[<] (t w - A - B)) _ from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul a).mul_const (R^2)))
  filter_upwards [self_mem_nhdsWithin] with c (hc : c < t w - A - B)
  let g z u := s (w + u*z)
  have cs := hs.continuous
  let f z := circleAverage (g z) 0 1 - a*c*‖z‖^2
  have hf : SubOn f (ball 0 R) := radial_sub hs ht.continuous ha hs'
    (fun z hz ↦ by linarith [circle_low ht hB ht' hR.2 z hz])
  have cf : ContinuousOn f (closedBall 0 R) :=
    (continuousOn_circle (f:=g) (by unfold Function.uncurry g; fun_prop)).sub (by fun_prop)
  have h0 : f 0 = s w := by simp [f,g,Real.circleAverage_const]
  rw [← h0,← le_sub_iff_add_le]
  refine (hf.le_average cf hR.1).trans (Real.circleAverage_mono_on_of_le_circle
    ((cf.mono sphere_subset_closedBall).circleIntegrable hR.1.le) (fun z hz ↦ ?_))

  have hz' : ‖z‖ = R := by simpa [abs_of_pos hR.1] using hz
  have cg : Continuous (g z) := by unfold g; fun_prop
  unfold f
  rw [hz']
  exact sub_le_sub (Real.circleAverage_mono_on_of_le_circle
    (cg.continuousOn.circleIntegrable zero_le_one) (fun u hu ↦
      he _ ((turn_dist w z hu).trans hz'))) le_rfl

/-! ### Mollifying -/
open ContinuousLinearMap
open scoped Convolution

def smooth (s g : ℂ → ℝ) := W.disk.indicator s ⋆[(lsmul ℝ ℝ).flip, volume] g

lemma extension (hs : IntegrableOn s W.disk) : LocallyIntegrable (W.disk.indicator s) :=
  ((integrable_indicator_iff measurableSet_closedBall).mpr hs).locallyIntegrable

lemma smooth_apply (s g : ℂ → ℝ) (x) :
    smooth s g x = ∫ z in W.disk, s z * g (x-z) := by
  rw [smooth,convolution_def,← integral_indicator measurableSet_closedBall]
  congr 1
  ext z
  change g (x-z) * W.disk.indicator s z = _
  rw [mul_comm,indicator_mul_left]

variable {g : ℂ → ℝ}

lemma smooth_contDiff (hs : IntegrableOn s W.disk) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) : ContDiff ℝ 2 (smooth s g) :=
  hc.contDiff_convolution_right (n:=2) _ (extension hs) hg

lemma smooth_Dv (hs : IntegrableOn s W.disk) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v) : Dv v (smooth s g) = smooth s (Dv v g) := by
  funext x
  rw [Dv,smooth,(hc.hasFDerivAt_convolution_right _ (extension hs) hg x).fderiv,
    convolution_precompR_apply _ (extension hs) (hc.fderiv ℝ)
      (hg.continuous_fderiv one_ne_zero)]
  rfl

lemma smooth_lap (hs : IntegrableOn s W.disk) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (x) :
    Δ (smooth s g) x = ∫ z in W.disk, s z * Δ (fun w ↦ g (x-w)) z := by
  have hd v : ContDiff ℝ 1 (Dv v g) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ Dv_contDiffAt hg.contDiffAt v le_rfl
  have hd' v : HasCompactSupport (Dv v g) :=
    (hc.fderiv ℝ).comp_left (g:=fun L : ℂ →L[ℝ] ℝ ↦ L v) rfl
  have he v : Dv v (Dv v (smooth s g)) x = ∫ z in W.disk, s z * Dv v (Dv v g) (x-z) := by
    rw [smooth_Dv hs (hg.of_le (by decide)) hc,smooth_Dv hs (hd _) (hd' _),smooth_apply]
  have hi v : IntegrableOn (fun z ↦ s z * Dv v (Dv v g) (x-z)) W.disk := by
    have h : Continuous (Dv v (Dv v g)) := continuous_iff_continuousAt.mpr fun _ ↦
      (Dv_contDiffAt (hd v).contDiffAt v (m:=0) le_rfl).continuousAt
    exact hs.mul_continuousOn (h.comp (continuous_const.sub continuous_id)).continuousOn
      (isCompact_closedBall ..)
  rw [laplacian_Dv (smooth_contDiff hs hg hc).contDiffAt,he,he,
    ← integral_add (hi _) (hi _)]
  refine setIntegral_congr_fun measurableSet_closedBall (fun z _ ↦ ?_)
  rw [← mul_add,← laplacian_Dv hg.contDiffAt]
  congr 1
  symm
  simpa [Function.comp_def] using laplacian_comp hg.contDiffAt
    (show AnalyticAt ℂ (fun w ↦ x-w) z by fun_prop)

def bump (n : ℕ) : ContDiffBump (0:ℂ) :=
  ⟨(1/2)^n / 2, (1/2)^n, by positivity, half_lt_self (by positivity)⟩

lemma tendsto_bump : Tendsto (fun n ↦ (bump n).rOut) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def kernel (n : ℕ) := (bump n).normed volume

lemma kernel_nonneg (n z) : 0 ≤ kernel n z := (bump n).nonneg_normed _

lemma kernel_support {n x z} (h : kernel n (x-z) ≠ 0) : z ∈ ball x (bump n).rOut := by
  have : x-z ∈ ball 0 (bump n).rOut := (bump n).support_normed_eq (μ:=volume) ▸ h
  simpa [mem_ball,dist_comm z x,dist_eq_norm] using this

lemma kernel_cont (n) : ContDiff ℝ 2 (kernel n) := (bump n).contDiff_normed

def moll (s : ℂ → ℝ) (n : ℕ) := smooth s (kernel n)

lemma moll_smooth (hs : IntegrableOn s W.disk) (n) : ContDiff ℝ 2 (moll s n) :=
  smooth_contDiff hs (kernel_cont n) (bump n).hasCompactSupport_normed

lemma moll_integrable (hs : IntegrableOn s W.disk) (n x) :
    IntegrableOn (fun z ↦ s z * kernel n (x-z)) W.disk :=
  hs.mul_continuousOn ((kernel_cont n).continuous.comp (continuous_const.sub continuous_id)).continuousOn
    (isCompact_closedBall ..)

lemma tendsto_moll (hs : IntegrableOn s W.disk) :
    ∀ᵐ z, z ∈ W.disk → Tendsto (fun n ↦ moll s n z) atTop (𝓝 (s z)) := by
  simp_rw [moll,smooth,convolution_flip]
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    tendsto_bump (K:=2) (.of_forall fun _ ↦ by dsimp [bump]; linarith) (extension hs)] with z hz hz'
  rwa [indicator_of_mem hz'] at hz

lemma moll_const (c : ℝ) {n x} (h : ball x (bump n).rOut ⊆ W.disk) :
    moll (fun _ ↦ c) n x = c := by
  have hx := h (mem_ball_self (bump n).rOut_pos)
  rw [moll,smooth,convolution_flip,kernel,
    ContDiffBump.normed_convolution_eq_right,indicator_of_mem hx]
  exact fun z hz ↦ by rw [indicator_of_mem (h hz), indicator_of_mem hx]

lemma disk_integrable_const (c : ℝ) : IntegrableOn (fun _ ↦ c) W.disk :=
  integrableOn_const (measure_closedBall_lt_top (μ:=volume)).ne

lemma moll_le (hs : IntegrableOn s W.disk) {n x} (h : ball x (bump n).rOut ⊆ W.disk)
    (he : ∀ᵐ z, z ∈ ball x (bump n).rOut → s z ≤ E) :
    moll s n x ≤ E := by
  rw [← moll_const E h, moll,moll,smooth_apply,smooth_apply]
  refine integral_mono_ae (moll_integrable hs _ _) (moll_integrable (disk_integrable_const E) _ _) ?_
  refine ae_restrict_of_ae (he.mono fun z hz ↦ ?_)
  by_cases h' : kernel n (x-z) = 0
  · simp [h']
  exact mul_le_mul_of_nonneg_right (hz (kernel_support h')) (kernel_nonneg ..)

lemma moll_affine (hs : IntegrableOn s W.disk) (b c : ℝ) {n x}
    (h : ball x (bump n).rOut ⊆ W.disk) :
    moll (fun z ↦ b * (s z - c)) n x = b * (moll s n x - c) := by
  conv_rhs => rw [← moll_const c h]
  simp only [moll,smooth_apply]
  simp_rw [mul_assoc,sub_mul,integral_const_mul,
    integral_sub (moll_integrable hs _ _) (moll_integrable (disk_integrable_const c) _ _)]
  rw [integral_const_mul]

def LocalWeak (s q : ℂ → ℝ) (k : Set ℂ) : Prop :=
  ∀ φ, Test k φ → (∫ z in k, φ z * q z) ≤ ∫ z in k, s z * Δ φ z

structure Weak (s q : ℂ → ℝ) : Prop where
  integ : IntegrableOn s W.disk
  inequality : ∀ z ∈ W.inner, ∃ k, IsCompact k ∧ k ⊆ W.disk ∧
    z ∈ interior k ∧ LocalWeak s q k

variable {q : ℂ → ℝ}

lemma moll_test {n x} {k : Set ℂ} (hd : k ⊆ W.disk)
    (hb : closedBall x (bump n).rOut ⊆ interior k)
    (hs : IntegrableOn s W.disk) (hl : LocalWeak s q k) :
    moll q n x ≤ Δ (moll s n) x := by
  let φ z := kernel n (x-z)
  have ht : Test k φ := {
    smooth := (kernel_cont n).comp (contDiff_const.sub contDiff_id)
    nonneg _ := kernel_nonneg ..
    supp := (closure_minimal (fun _ h ↦ ball_subset_closedBall (kernel_support h))
      isClosed_closedBall).trans hb }
  rw [moll,smooth_apply,moll,
    smooth_lap hs (kernel_cont n) (bump n).hasCompactSupport_normed]
  change (∫ z in W.disk, q z * φ z) ≤ ∫ z in W.disk, s z * Δ φ z
  have he z (hz : z ∈ W.disk \ k) : φ =ᶠ[𝓝 z] (fun _ ↦ 0) :=
    ht.zero (fun hi ↦ hz.2 (interior_subset hi))
  simp_rw [mul_comm (q _)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall hd
        (fun z hz ↦ by rw [(he z hz).eq_of_nhds,zero_mul]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall hd
      (fun z hz ↦ by rw [(laplacian_congr_nhds (he z hz)).eq_of_nhds]; simp)]
  exact hl φ ht

lemma Weak.eventually (h : Weak s q) {K : Set ℂ} (hc : IsCompact K) (hi : K ⊆ W.inner) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ball x (bump n).rOut ⊆ W.disk ∧
      moll q n x ≤ Δ (moll s n) x := by
  choose k _ hd hi' hl using fun z : K ↦ h.inequality z (hi z.property)
  obtain ⟨δ,hδ,he⟩ := lebesgue_number_lemma_of_metric hc
    (c:=fun z ↦ interior (k z)) (fun _ ↦ isOpen_interior)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,hi' _⟩)
  filter_upwards [tendsto_bump.eventually (gt_mem_nhds hδ)] with n hn x hx
  obtain ⟨z,hz⟩ := he x hx
  have hb := (closedBall_subset_ball hn).trans hz
  exact ⟨ball_subset_closedBall.trans (hb.trans (interior_subset.trans (hd z))),
    moll_test (hd z) hb h.integ (hl z)⟩

lemma coupled
    (hs : Weak s (fun z ↦ 4 * a * (t z - A)))
    (ht : Weak t (fun _ ↦ -4 * B))
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    {C : ℝ} (hc : ∀ z ∈ W.disk, t z ≤ C)
    (he : ∀ ε > 0, ∃ r < (1:ℝ), ∀ᵐ z, z ∈ W.disk → r < ‖z‖ → s z ≤ E + ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (0:ℂ), ∀ᵐ z, z ∈ U → s z + a * (t z - A - B) ≤ E + ε := by
  obtain ⟨r,hr,he⟩ := he (ε/2) (half_pos hε)
  obtain ⟨R,hR,hR0,hRr,hRc⟩ :
      ∃ R : ℝ, R < 1 ∧ 0 < R ∧ r < R ∧ a*(C - A - B)*(1-R^2) < ε/2 := by
    refine Eventually.exists (f:=𝓝[<] (1:ℝ)) ?_
    have hopen := isOpen_lt (f:=fun R : ℝ ↦ a*(C - A - B)*(1-R^2)) (by fun_prop)
      (continuous_const (y:=ε/2))
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (inter_mem
      (lt_mem_nhds zero_lt_one) (inter_mem (lt_mem_nhds hr)
        (hopen.mem_nhds (by simpa using hε)))))
  refine ⟨ball 0 (1-R) ∩ ball 0 (R-r), inter_mem
    (ball_mem_nhds _ (sub_pos.mpr hR)) (ball_mem_nhds _ (sub_pos.mpr hRr)), ?_⟩
  filter_upwards [tendsto_moll hs.integ,tendsto_moll ht.integ] with w hws hwt hw
  obtain ⟨hw₁,hw₂⟩ := hw
  simp only [mem_ball] at hw₁ hw₂
  have hi : closedBall w R ⊆ W.inner := fun z hz ↦
    (dist_triangle z w 0).trans_lt (by linarith [mem_closedBall.mp hz])
  have hw : w ∈ W.disk := ball_subset_closedBall (hi (mem_closedBall_self hR0.le))
  suffices h : s w + a * (t w - A - B) * R^2 ≤ E + ε/2 by
    have : 0 ≤ 1 - R^2 := by nlinarith
    linear_combination h + hRc.le + a * (1 - R^2) * hc w hw
  apply le_of_tendsto ((hws hw).add ((((hwt hw).sub_const A).sub_const B).const_mul a |>.mul_const _))
  have hc' := isCompact_closedBall w R
  filter_upwards [hs.eventually hc' hi, ht.eventually hc' hi,
    tendsto_bump.eventually (gt_mem_nhds (sub_pos.mpr hw₂))] with n hs' ht' hn
  refine coupled_smooth (moll_smooth hs.integ n) (moll_smooth ht.integ n)
    ha hB ⟨hR0,hR.le⟩ (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨hb,hl⟩ := hs' z (ball_subset_closedBall hz)
    rwa [moll_affine ht.integ _ _ hb] at hl
  · obtain ⟨hb,hl⟩ := ht' z (ball_subset_closedBall hz)
    rwa [moll_const _ hb] at hl
  · obtain ⟨hb,_⟩ := hs' z (sphere_subset_closedBall hz)
    apply moll_le hs.integ hb
    filter_upwards [he] with y hy hy'
    apply hy (hb hy')
    rw [← dist_zero_right]
    change (bump n).rOut < _ at hn
    linarith [mem_ball.mp hy', mem_sphere.mp hz, dist_triangle_left z w y,
      dist_triangle_right y w 0]

end Scalar
end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
