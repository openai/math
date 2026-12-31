module

public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.RecognitionTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Axis.Orbit
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Cone
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical

/-! # Cone and axis recognition on poses

Proof of `RecognitionTheory`. One scale step
is smoothing; use it with compactness and the exclusion of zero to
detect a singularity and get quantitative tail estimates. Undoing
the change of scale, apply `Cone.bound`. Also apply `Axis.zero` to the
compactly contained whole-time scale orbit of a pose.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

open Metric Set Filter _root_.MeasureTheory
open scoped Real Topology

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open FlowTheory
open Real (exp)
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

variable [SpaceTheory] [FlowTheory] (P : ProfileClass)

namespace Recognition

variable {f : E} {T : ℝ} {z : R3}

lemma regular (y : E) (hy : y ∈ P.poses) : Regular 1 y :=
  (P.returning hy).regular _ zero_le_one

lemma smooth {y : E} (hy : y ∈ P.poses) :
    ContinuousAt (fun y => (F 1 y).bcf) y :=
  ((regular P _ hy).continuousAt_bcf one_pos).comp
    (continuousAt_const.prodMk_nhds continuousAt_id)

lemma singular (ht : 0 < T)
    (hp : Tendsto (fun s => infDist (zoom s f T z) P.poses) atTop (𝓝 0)) :
    SingularSite T z (fun t => (S t f).bcf) := by
  intro r hr B
  -- Uniform detection at small length, by compactness.
  have high : ∀ᶠ p : E × ℝ in 𝓝ˢ P.poses ×ˢ 𝓝 0,
      ∃ x, ‖p.2 • x‖ < r ∧ p.2 * B < ‖(F 1 p.1).bcf x‖ := by
    refine P.compact.mem_nhdsSet_prod_of_forall fun y hy => ?_
    obtain ⟨x, hx⟩ : ∃ x, (F 1 y).bcf x ≠ 0 := by
      by_contra! vanishes
      apply ((P.returning hy).shift 1).ne_zero
      refine E.ext (((regular P _ hy).goodRep one_pos).ae.trans ?_)
      rw [funext vanishes]
      exact (Lp.coeFn_zero ..).symm
    rw [← nhds_prod_eq]
    have hc : ContinuousAt (fun p : E × ℝ => (F 1 p.1).bcf) (y, 0) :=
      (smooth P hy).comp_of_eq (f := Prod.fst) continuousAt_fst rfl
    have hd : ContinuousAt (fun p : E × ℝ => ‖p.2 • x‖) (y, 0) :=
      (continuousAt_snd.smul continuousAt_const).norm
    have he : ContinuousAt (fun p : E × ℝ => ‖(F 1 p.1).bcf x‖) (y, 0) :=
      (hc.eval continuousAt_const).norm
    filter_upwards [hd.eventually (Iio_mem_nhds (by simpa using hr)),
      ContinuousAt.eventually_lt (continuousAt_snd.mul_const B) he (by simpa using hx)]
      with p h₁ h₂ using ⟨x, h₁, h₂⟩
  have hz : Tendsto (zoom · f T z) atTop (𝓝ˢ P.poses) :=
    (Metric.tendsto_nhdsSet P.compact P.nonempty).mpr (fun _ he => hp.eventually (Iio_mem_nhds he))
  have step := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id
  have hl : Tendsto (fun s : ℝ => exp (-(s + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp step)
  have near : ∀ᶠ s in atTop, max 0 (T - r) < T - exp (-(s + 1)) ^ 2 / 2 :=
    ((tendsto_zoomTime T).comp step).eventually
      (Ioi_mem_nhds (max_lt ht (sub_lt_self _ hr)))
  obtain ⟨s, hs, hn, x, hx, hi⟩ := (((tendsto_zoomTime T).eventually_const_le ht).and
    (near.and ((hz.prodMk hl).eventually high))).exists
  dsimp only at hi
  rw [← zoom_add hs zero_le_one, zoom, bcf_dilate, bcf_translate, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hi
  rw [max_lt_iff] at hn
  exact ⟨_, ⟨hn.1, zoomTime_lt ..⟩, sub_lt_comm.mp hn.2, _, by simpa using hx,
    (mul_lt_mul_iff_right₀ (Real.exp_pos _)).mp hi⟩

omit [SpaceTheory] in
lemma end_of_site (ht : 0 < T) (hl : ↑T ≤ life f)
    (hs : SingularSite T z (fun t => (S t f).bcf)) : life f = T := by
  refine (hl.eq_or_lt.resolve_right fun longer => ?_).symm
  have hc : ContinuousAt (fun t => ‖(S t f).bcf‖) T :=
    ((analytic_bcf ht longer).continuousAt.comp (f := fun t => (t, f))
      (continuousAt_id.prodMk continuousAt_const)).norm
  obtain ⟨B, hB⟩ := exists_gt ‖(S T f).bcf‖
  obtain ⟨r, hr, low⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (Iic_mem_nhds hB))
  obtain ⟨t, ht, near, x, -, hi⟩ := hs r hr B
  exact hi.not_ge (((S t f).bcf.norm_coe_le_norm _).trans
    (low (by rwa [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.2)])))

lemma tails {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ B > 0, ∀ {y : E}, infDist y P.poses ≤ δ → Cone.Tail 0 ε B 1 (F 1 y).bcf := by
  have h : ∀ᶠ p : E × ℝ in 𝓝ˢ P.poses ×ˢ atTop,
      Cone.Tail 0 ε p.2 1 (F 1 p.1).bcf := by
    refine P.compact.mem_nhdsSet_prod_of_forall fun y hy => ?_
    obtain ⟨C, hC⟩ := exists_gt ‖(F 1 y).bcf‖
    have dec := ((regular P _ hy).decay one_pos).norm
    rw [norm_zero, ← cobounded_eq_cocompact, ← comap_norm_atTop] at dec
    obtain ⟨_, hm, low⟩ := mem_comap.mp (dec.eventually (Iic_mem_nhds (half_pos he)))
    obtain ⟨R, hR⟩ := mem_atTop_sets.mp hm
    filter_upwards [tendsto_fst.eventually ((smooth P hy).norm.eventually (Iic_mem_nhds hC)),
      tendsto_fst.eventually ((smooth P hy).eventually (ball_mem_nhds _ (half_pos he))),
      tendsto_snd.eventually (eventually_ge_atTop C),
      tendsto_snd.eventually (eventually_ge_atTop (R * C))]
      with p bound near cp rp x
    rw [one_mul, sub_zero]
    have b := ((F _ _).bcf.norm_coe_le_norm x).trans bound
    refine ⟨b.trans cp, ?_⟩
    rcases le_total ‖x‖ R with hx | hx
    · exact .inr ((mul_le_mul hx b (norm_nonneg _) ((norm_nonneg _).trans hx)).trans rp)
    · have lo : ‖(F 1 y).bcf x‖ ≤ ε / 2 := low (hR _ hx)
      have hi := (BoundedContinuousFunction.dist_coe_le_dist x).trans (mem_ball.mp near).le
      rw [← dist_zero_right] at lo ⊢
      exact .inl ((dist_triangle ..).trans ((add_le_add hi lo).trans_eq (add_halves ε)))
  obtain ⟨_, hU, _, hV, good⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨δ, hd, nh⟩ := (hasBasis_nhdsSet_thickening P.compact).mem_iff.mp hU
  obtain ⟨B, hB, hb⟩ := ((eventually_gt_atTop 0).and hV).exists
  exact ⟨_, half_pos hd, B, hB, fun {y} hy => good (a := (y, B))
    ⟨nh ((mem_thickening_iff_infDist_lt P.nonempty).mpr (hy.trans_lt (half_lt_self hd))), hb⟩⟩

-- Restart as a bounded mild solution for the pointwise formula.
omit [SpaceTheory] in
lemma restart {t h : ℝ} (ht : ↑t < life f) (hh : 0 < h) (hs : 0 < t - h) (x : R3) :
    (S t f).bcf x = heat h (S (t - h) f).bcf x -
      ∫ r in Ioo 0 h, stokes (h - r) (BoundedMild.tensor (S (t - h + r) f).bcf) x := by
  let v := (S (t - h) f).bcf
  let g : Leb ⊤ R3 := v.memLp_top.toLp _
  have gv : g =ᵐ[volume] v := MemLp.coeFn_toLp _
  have hl := (EReal.coe_lt_coe (sub_lt_self t hh)).trans ht
  have eq := (bcf_ae hs hl).trans gv.symm
  have through : ↑h < life (S (t - h) f) := by rwa [lt_life_S_iff hs.le hl, sub_add_cancel]
  have mt : h ∈ BoundedMild.positiveTimes 1 g := ⟨hh, by rwa [← life_mild eq]⟩
  have vel {r} (hr : 0 < r) (hle : r ≤ h) :
      BoundedMild.velocity 1 g r = (S (t - h + r) f).bcf := by
    rw [S_add _ hs.le hr.le]
    exact (bcf_mild eq hr ((EReal.coe_le_coe hle).trans_lt through)).symm
  have hg : v =ᵐ[volume] BoundedMild.solution 1 g 0 := by rw [BoundedMild.solution_zero one_pos]; exact gv.symm
  have e := (BoundedMild.balance one_pos le_rfl hh mt hg x).eq
  rw [vel hh le_rfl, sub_add_cancel, sub_zero, one_mul] at e
  rw [e]
  refine congrArg (_ - ·) (setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
  rw [BoundedMild.source, one_mul, ← vel hr.1 hr.2.le]

lemma transport {s ε B t : ℝ} (hs : 0 ≤ T - exp (-s) ^ 2 / 2)
    (ht : T - exp (-(s + 1)) ^ 2 / 2 = t)
    (h : Cone.Tail 0 ε B 1 (F 1 (zoom s f T z)).bcf) :
    Cone.Tail z ε B √(T - t) (S t f).bcf := by
  let l := exp (-(s + 1))
  have hl : 0 < l := Real.exp_pos _
  have le : √(T - t) ≤ l := by
    rw [Real.sqrt_le_iff]
    exact ⟨hl.le, by unfold l; linarith [sq_nonneg (exp (-(s + 1)))]⟩
  refine Cone.Tail.mono ?_ le
  intro x
  have v := h (l⁻¹ • (x - z))
  rw [one_mul, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity),
    ← zoom_add hs zero_le_one, zoom, ht, bcf_dilate, bcf_translate,
    smul_inv_smul₀ hl.ne', sub_add_cancel, norm_smul, Real.norm_of_nonneg hl.le,
    mul_mul_mul_comm l⁻¹ _ l, inv_mul_cancel₀ hl.ne', one_mul] at v
  exact v

lemma envelope {m : ℝ} (hm : 0 < m) :
    ∃ δ > 0, ∀ s₀ : ℝ, ∃ C > 0, ∃ τ ∈ Ioo (0 : ℝ) m, ∀ {f : E} {T : ℝ} {z : R3},
      m ≤ T → ↑T ≤ life f →
      (∀ s ≥ s₀, infDist (zoom s f T z) P.poses ≤ δ) →
      ∀ t ∈ Ioo (T - τ) T, ∀ x, ‖(S t f).bcf x‖ ≤ C * (1 + 1 / (√(T - t) + ‖x - z‖)) := by
  obtain ⟨ε, he, cone⟩ := Cone.bound
  obtain ⟨δ, hd, B, hb, tail⟩ := tails P he
  refine ⟨δ, hd, fun s₀ => ?_⟩
  -- Choose τ small enough to undo the scale change for all
  -- t ∈ (T - τ, T), uniformly over T ≥ m.
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((eventually_ge_atTop s₀).and ((tendsto_zoomTime m).eventually_const_le hm))
  obtain ⟨τ, ht, ht'⟩ := exists_between (lt_min hm (by positivity : 0 < exp (-(a + 1)) ^ 2 / 2))
  obtain ⟨tm, ta⟩ := lt_min_iff.mp ht'
  obtain ⟨C, hC, bound⟩ := cone τ ht B hb
  refine ⟨C, hC, τ, ⟨ht, tm⟩, fun {f T z} hT hl hp => bound (u := fun t => (S t f).bcf) ?_⟩
  refine ⟨fun t ht => ?_, fun _ ht _ hh hs => Recognition.restart
    ((EReal.coe_lt_coe ht).trans_le hl) hh ((sub_pos.mpr (tm.trans_le hT)).trans hs)⟩
  -- Represent t as zoom time at some scale time s + 1 with s ≥ a.
  let g (s : ℝ) := T - exp (-(s + 1)) ^ 2 / 2
  have lim : Tendsto g atTop (𝓝 T) :=
    (tendsto_zoomTime T).comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  obtain ⟨b, ab, hib⟩ := ((eventually_ge_atTop a).and (lim.eventually_const_le ht.2)).exists
  have lo : g a ≤ t := ((sub_lt_sub_left ta T).trans ht.1).le
  obtain ⟨s, hs, eq⟩ := intermediate_value_Icc ab (f := g) (by unfold g; fun_prop) ⟨lo, hib⟩
  obtain ⟨ge, pos⟩ := ha s hs.1
  exact transport (pos.trans (sub_le_sub_right hT _)) eq (tail (hp s ge))

lemma unique (ht : 0 < T) (hl : ↑T ≤ life f)
    (hp : Tendsto (fun s => infDist (zoom s f T z) P.poses) atTop (𝓝 0))
    {x} (hs : SingularSite T x (fun t => (S t f).bcf)) : x = z := by
  obtain ⟨δ, hd, later⟩ := envelope P ht
  obtain ⟨s, near⟩ := eventually_atTop.mp (hp.eventually (Iic_mem_nhds hd))
  obtain ⟨C, hC, τ, ht, bound⟩ := later s
  exact hs.eq_of_speed hC (sub_lt_self _ ht.1) (bound le_rfl hl near)

end Recognition

open Recognition in
public theorem recognitionTheory [HarmTheory] : RecognitionTheory where
  envelope := envelope
  recognize P _ _ _ ht hl hp :=
    have hs := singular P ht hp
    ⟨end_of_site ht hl hs, fun _ => ⟨unique P ht hl hp, (· ▸ hs)⟩⟩
  axis {y} hy _ ha inv := by
    let P := hy.profile
    have h := Axis.zero (regular P) (P.F_mem hy.mem_profile) (fun t h _ => (hy.F_add t h).symm)
      P.compact ha (fun t θ => by rw [← hy.F_rotate, inv]) 0
    exact hy.ne_zero (by simpa using h)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
