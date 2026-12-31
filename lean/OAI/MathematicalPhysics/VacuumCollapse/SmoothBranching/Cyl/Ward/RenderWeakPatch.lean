module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Perturbing witness balls

Keep track of uniform error and integrated fourth power derivative
error on compact sets. Apply `Coord.RobustAPI` to the metric on a
ball; this gives an openness tool for our cylinder applications.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Ward

set_option autoImplicit false

public section

section
open scoped VacuumCollapse.Extensions.Matrix
open Coord Filter Set Metric MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Close (ε : ℝ) (K : Set (V 4)) (g h : V 4 → E) : Prop where
  val : ∀ x ∈ K, ‖h x - g x‖ ≤ ε
  der : (∫ x in K, ‖fderiv ℝ h x - fderiv ℝ g x‖ ^ 4) ≤ ε

variable {ε : ℝ} {K : Set (V 4)} {g h : V 4 → E}

private lemma integral_ok (hk : IsCompact K)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x) (hh : ∀ x ∈ K, ContDiffAt ℝ 1 h x) :
    IntegrableOn (fun x => ‖fderiv ℝ h x - fderiv ℝ g x‖ ^ 4) K volume :=
  ContinuousOn.integrableOn_compact hk fun x hx =>
    ((((hh x hx).continuousAt_fderiv one_ne_zero).sub
      ((hg x hx).continuousAt_fderiv one_ne_zero)).norm.pow 4).continuousWithinAt

lemma Close.mono {δ : ℝ} (c : Close ε K g h) (he : ε ≤ δ) : Close δ K g h :=
  ⟨fun x hx => (c.val x hx).trans he, c.der.trans he⟩

lemma Close.subset (c : Close ε K g h) (hk : IsCompact K)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x) (hh : ∀ x ∈ K, ContDiffAt ℝ 1 h x)
    {L} (hl : L ⊆ K) : Close ε L g h :=
  ⟨fun x hx => c.val x (hl hx), (setIntegral_mono_set (integral_ok hk hg hh)
    (.of_forall fun _ => pow_nonneg (norm_nonneg _) _) (.of_forall fun _ h => hl h)).trans c.der⟩

lemma close_of_c1 (hk : IsCompact K) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {g h : V 4 → E},
      (∀ x ∈ K, ‖h x - g x‖ ≤ δ) →
      (∀ x ∈ K, ‖fderiv ℝ h x - fderiv ℝ g x‖ ≤ δ) → Close ε K g h := by
  have c : ContinuousAt (fun δ : ℝ => δ ^ 4 * volume.real K) 0 := by fun_prop
  have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ ε ∧ δ ^ 4 * volume.real K ≤ ε :=
    .and self_mem_nhdsWithin (Eventually.filter_mono nhdsWithin_le_nhds
      (.and (ge_mem_nhds he) (c.eventually (ge_mem_nhds (by simpa using he)))))
  obtain ⟨δ, hδ, h1, h2⟩ := ev.exists
  refine ⟨δ, hδ, fun hv hd => ⟨fun x hx => (hv x hx).trans h1,
    le_trans (le_trans (Real.le_norm_self _)
      (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top ?_)) h2⟩⟩
  intro x hx
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hd x hx) 4

lemma close_eventually {ι : Type} {l : Filter ι} {f : ι → V 4 → E}
    (hk : IsCompact K) (he : 0 < ε) (hf : TendsCOn 1 l f g K) :
    ∀ᶠ i in l, Close ε K g (f i) := by
  have hd : TendsCOn 0 l (fun i => fderiv ℝ (f i)) (fderiv ℝ g) K :=
    fun x hx => (hf x hx).fderiv_right (by simp)
  obtain ⟨δ, hp, h⟩ := close_of_c1 (E := E) hk he
  filter_upwards [tendstoUniformlyOn_iff.mp (hf.tendstoUniformlyOn hk) δ hp,
    tendstoUniformlyOn_iff.mp (hd.tendstoUniformlyOn hk) δ hp] with i hf hd
  exact h (fun x hx => by rw [← dist_eq_norm, dist_comm]; exact (hf x hx).le)
    (fun x hx => by rw [← dist_eq_norm, dist_comm]; exact (hd x hx).le)

lemma close_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hk : IsCompact K) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {g h : V 4 → E},
      (∀ x ∈ K, ContDiffAt ℝ 1 g x) → (∀ x ∈ K, ContDiffAt ℝ 1 h x) →
      Close δ K g h → Close ε K (L ∘ g) (L ∘ h) := by
  let M := ‖L‖ + ‖L‖ ^ 4 + 1
  have hm : 0 < M := by unfold M; positivity
  let δ := ε / M
  have hd : 0 < δ := div_pos he hm
  have hm1 : ‖L‖ ≤ M := (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  have hm2 : ‖L‖ ^ 4 ≤ M := (le_add_of_nonneg_left (by positivity)).trans
    (le_add_of_nonneg_right zero_le_one)
  have hmδ : M * δ ≤ ε := (le_div_iff₀' hm).mp le_rfl
  refine ⟨δ, hd, fun {g h} hg hh c => ⟨fun x hx => ?_, ?_⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, ← map_sub]
    exact (L.le_opNorm _).trans ((mul_le_mul hm1 (c.val x hx) (norm_nonneg _) hm.le).trans hmδ)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left c.der hm.le).trans hmδ)
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
      ((integral_ok hk hg hh).const_mul M)
    refine (ae_restrict_mem hk.measurableSet).mono fun x hx => ?_
    beta_reduce
    rw [fderiv_comp x L.differentiableAt ((hh x hx).differentiableAt one_ne_zero),
      fderiv_comp x L.differentiableAt ((hg x hx).differentiableAt one_ne_zero),
      L.fderiv, L.fderiv, ← ContinuousLinearMap.comp_sub]
    refine (pow_le_pow_left₀ (norm_nonneg _) (L.opNorm_comp_le _) _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hm2 (by positivity)

/-- Regularity for tests. -/
structure Sound (n : ℕ∞ω) (g : Fabric) : Prop where
  good : Good g
  cd : ∀ x ∈ X, ContDiffAt ℝ n g x

lemma Sound.of_le {m n : ℕ∞ω} {g} (h : Sound n g) (hm : m ≤ n) : Sound m g :=
  ⟨h.good, fun x hx => (h.cd x hx).of_le hm⟩

lemma Sound.metric {n : ℕ∞ω} {g} (h : Sound n g) {x} (hx : x ∈ X) :
    IsMetricAt n (met g) x :=
  ⟨EAlg.mat.contDiff.contDiffAt.comp x (h.cd x hx),
   (isOpen_X.eventually_mem hx).mono fun _ hy => (h.good _ hy).isSymm,
   (h.good _ hx).det_ne⟩

lemma robust_met [RobustAPI] {g} (hg : Sound 50 g) {z : V 4} {r : ℝ} (hr : 0 < r)
    (hx : closedBall z r ⊆ X) {hom : Bool} (w : NoSymmetry hom (met g) (ball z r)) :
    ∃ ε > (0 : ℝ), ∀ h, Sound 2 h → Close ε (closedBall z r) g h →
      NoSymmetry hom (met h) (ball z r) := by
  obtain ⟨δ, hp, hd⟩ := RobustAPI.local_ball w hr (fun _ hy => hg.metric (hx hy))
  obtain ⟨ε, hp, he⟩ := close_map EAlg.mat (isCompact_closedBall z r) hp
  refine ⟨ε, hp, fun h hh c => ?_⟩
  have d := he (fun _ hy => (hg.cd _ (hx hy)).of_le (by decide))
    (fun _ hy => (hh.cd _ (hx hy)).of_le (by decide)) c
  exact hd _ (fun _ hy => hh.metric (hx hy)) d.val d.der

lemma scale_x {a : ℝ} (ha : 0 < a) {x} (hx : x ∈ X) : a • x ∈ X :=
  smul_ne_zero ha.ne' hx

lemma Sound.scale {n g} (h : Sound n g) {a : ℝ} (ha : 0 < a) :
    Sound n (g ∘ (a • ·)) :=
  ⟨fun _ hx => h.good _ (scale_x ha hx), fun x hx =>
    (h.cd _ (scale_x ha hx)).comp (f := (a • ·)) x (by fun_prop)⟩

lemma jac_scale (a : ℝ) (x : V 4) : jacmat (a • ·) x = a • 1 := by
  ext i j
  have d : fderiv ℝ (fun y => a • y) x = a • ContinuousLinearMap.id ℝ (V 4) :=
    (a • ContinuousLinearMap.id ℝ (V 4)).fderiv
  simp [jacmat, pd, d, Pi.single_apply, Matrix.one_apply]

lemma pullback_scale (a : ℝ) (g : V 4 → Mat 4 4) :
    pullback (a • ·) g = (a^2) • (g ∘ (a • ·)) := by
  funext x
  simp [pullback, pull, jac_scale, smul_smul, sq]

lemma transfer_scale [KillingAPI] {g} (hg : Sound 2 g) {a : ℝ} (ha : 0 < a)
    {z : V 4} {r : ℝ} (hr : 0 < r) {hom : Bool}
    (w : NoSymmetry hom (met g ∘ (a • ·)) (ball z r))
    (hx : ball (a • z) (a*r) ⊆ X) :
    NoSymmetry hom (met g) (ball (a • z) (a*r)) := by
  refine w.transfer isOpen_ball ⟨z, mem_ball_self hr⟩ isOpen_ball
    (convex_ball _ _).isPreconnected (fun _ hy => hg.metric (hx hy))
    (a • ·) ?_ (fun _ _ => by fun_prop) (fun _ _ => ?_)
    (b := (a^2)⁻¹) (by positivity) ?_
  · intro x h
    rw [mem_ball, dist_smul₀, Real.norm_of_nonneg ha.le]
    exact mul_lt_mul_of_pos_left h ha
  · simp [jac_scale, ha.ne']
  · rw [pullback_scale, inv_smul_smul₀ (by positivity)]
    exact Set.eqOn_refl _ _

lemma shrink {z x : V 4} {a r : ℝ} (ha : 0 < a)
    (hx : x ∈ closedBall (a • z) (a*r)) : a⁻¹ • x ∈ closedBall z r := by
  rw [mem_closedBall, ← mul_le_mul_iff_right₀ ha]
  nth_rw 1 [← Real.norm_of_nonneg ha.le]
  rw [← dist_smul₀, smul_inv_smul₀ ha.ne']
  exact hx

lemma pull_scale [KillingAPI] {g} (hg : Sound 2 g) {a : ℝ} (ha : 0 < a)
    {z : V 4} {r : ℝ} (hr : 0 < r) {hom : Bool}
    (w : NoSymmetry hom (met g) (ball z r))
    (hx : ball (a⁻¹ • z) (a⁻¹*r) ⊆ X) :
    NoSymmetry hom (met (g ∘ (a • ·))) (ball (a⁻¹ • z) (a⁻¹*r)) :=
  transfer_scale (hg.scale ha) (inv_pos.mpr ha) hr
    (by
      rw [show met (g ∘ (a • ·)) ∘ (a⁻¹ • ·) = met g by
        funext; simp [met, smul_inv_smul₀ ha.ne']]
      exact w)
    hx

/-! ## The cap witness -/

open Render

private lemma stable_cap [RobustAPI] {α : ℝ} {g} (w : Witness α g) (hg : Sound 50 g) :
    ∃ K, IsCompact K ∧ K ⊆ {x | x ≠ 0 ∧ α < lat x} ∧
      ∃ ε > (0 : ℝ), ∀ h, Sound 2 h → Close ε K g h → Witness (α+ε) h := by
  obtain ⟨z, r, hr, hx, w⟩ := w
  have hk := isCompact_closedBall z r
  obtain ⟨δ, hp, hd⟩ := robust_met hg hr (fun x h => (hx x h).1) w
  obtain ⟨x, hm, hmin⟩ := hk.exists_isMinOn ⟨z, mem_closedBall_self hr.le⟩
    (f := lat) (fun y h =>
      (contDiffAt_lat (k := 1) (hx y h).1).continuousAt.continuousWithinAt)
  obtain ⟨ε, he, he'⟩ := exists_between (lt_min hp (sub_pos.mpr (hx x hm).2))
  refine ⟨_, hk, fun _ => hx _, ε, he, fun h hh c => ⟨z, r, hr, fun y hy => ⟨(hx y hy).1, ?_⟩,
    hd h hh (c.mono (lt_min_iff.mp he').1.le)⟩⟩
  exact (lt_sub_iff_add_lt'.mp (lt_min_iff.mp he').2).trans_le (hmin hy)

lemma witness_api [KillingAPI] [RobustAPI] : Witness.API where
  stable w hg cg := by
    obtain ⟨_, hk, hs, _, hp, h⟩ := stable_cap w ⟨hg, cg⟩
    exact ⟨_, hk, hs, _, hp, fun _ hh ch v d => h _ ⟨hh, ch⟩ ⟨v, d⟩⟩
  eventually {_ _ _ _} w hg cg {_ _} ha hh := by
    obtain ⟨_, hk, hs, _, hp, h⟩ := stable_cap w ⟨hg, cg⟩
    filter_upwards [close_eventually hk hp (fun x hx => hh x (hs hx).1),
      ha.eventually (ge_mem_nhds (lt_add_of_pos_right _ hp))] with i c hi hh ch
    exact (h _ ⟨hh, ch⟩ c).mono hi
  dilate {α g} w hg cg {a} ha := by
    obtain ⟨z, r, hr, hx, w⟩ := w
    have hs : ∀ x ∈ closedBall (a⁻¹ • z) (a⁻¹*r), x ≠ 0 ∧ α < lat x := by
      intro x h
      obtain ⟨hn, hl⟩ := hx _ (shrink (inv_pos.mpr ha) h)
      exact ⟨fun he => hn (by rw [he, smul_zero]), by simpa [lat_smul ha] using hl⟩
    exact ⟨_, _, mul_pos (inv_pos.mpr ha) hr, hs,
      pull_scale ⟨hg, cg⟩ ha hr w (fun x h => (hs x (ball_subset_closedBall h)).1)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cyl.Ward.witness_api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Ward
