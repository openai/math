module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraDominated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic

/-!
# Distance scale

In the optical estimates we box at a smooth distance-dependent scale.
We use a local regularization of distance preserving exact echo scaling.
The construction also gives hole masks that track variation of the sites.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow SmoothBranching.Ultra.JGrow
open SmoothBranching SmoothBranching.Rig

open MeasureTheory Metric _root_.Filter _root_.Set SmoothBranching.Cyl
open scoped Topology SmoothBranching.FastInstances

/-! ## Regularization of a Lipschitz radius -/

private abbrev Field := V 4 → ℝ

private def bump (y : V 4) : ℝ :=
  Real.smoothTransition (2 - 20000 * rad y ^ 2)

private def mass (d : ℝ) (y x : V 4) : ℝ :=
  bump (d⁻¹ • (x-y)) / d^3

private def soften (D : Field) (x : V 4) : ℝ :=
  ∫ y, mass (D y) y x

private def magnify (D : Field) (x : V 4) (r : ℝ) : Field :=
  fun y => D (x + r • y) / r

private lemma soften_mag (D : Field) (x : V 4) {r : ℝ} (hr : 0 < r) :
    soften (magnify D x r) = magnify (soften D) x r := by
  funext z
  let G y := mass (D y) y (x + r • z)
  have h (y) : mass (magnify D x r y) y z = r^3 * G (x + r • y) := by
    unfold G mass magnify
    rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, inv_div,
      div_eq_mul_inv r, mul_comm r, div_pow, div_div_eq_mul_div]
    ring
  change _ = (∫ y, G y) / r
  rw [soften]
  simp_rw [h]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y => G (x+y)) r (hR := hr.le),
    integral_add_left_eq_self, smul_eq_mul,
    show Module.finrank ℝ (V 4) = 4 by simp [SmoothBranching.V]]
  field_simp

private def Lip (D : Field) : Prop :=
  ∀ x y, |D x - D y| ≤ 8 * ‖x-y‖

variable {D : Field}

private lemma Lip.continuous (h : Lip D) : Continuous D := by
  have : LipschitzWith 8 D := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm] using h x y
  exact this.continuous

private lemma Lip.mag (h : Lip D) (x : V 4) {r : ℝ} (hr : 0 < r) :
    Lip (magnify D x r) := by
  intro y z
  rw [magnify, magnify, ← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  apply (h _ _).trans
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  exact le_of_eq (by ring)

private abbrev K := closedBall (0 : V 4) 0.04

private def Unit (D : Field) : Prop :=
  Lip D ∧ D 0 ∈ Icc 0.5 2

private lemma Unit.bounds (h : Unit D) {y} (hy : y ∈ K) : D y ∈ Icc 0.1 3 := by
  have b := abs_le.mp (h.1 y 0)
  rw [sub_zero] at b
  have hn := mem_closedBall_zero_iff.mp hy
  constructor <;> linarith [h.2.1, h.2.2]

private lemma restrict_K (h : Unit D) {x} (hx : ‖x‖ ≤ 0.001) :
    ∫ y in K, mass (D y) y x = soften D x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  rw [mass, bump]
  by_cases hz : D y = 0
  · simp [hz]
  have hn : 0.04 < ‖y‖ := lt_of_not_ge fun he => hy (mem_closedBall_zero_iff.mpr he)
  have hn' : 0.01 ≤ rad ((D y)⁻¹ • (x-y)) := by
    rw [rad_smul, abs_inv, ← div_eq_inv_mul, le_div_iff₀ (abs_pos.mpr hz)]
    apply le_trans _ (norm_le_rad _)
    have b := abs_le.mp (h.1 y 0)
    rw [sub_zero] at b
    rcases abs_cases (D y) with e | e <;>
      linarith [h.2.1, h.2.2, norm_sub_norm_le y x, norm_sub_rev x y]
  rw [Real.smoothTransition.zero_of_nonpos, zero_div]
  nlinarith

private def mfun (z : V 4 × V 4 × ℝ) := mass z.2.2 z.2.1 z.1

private lemma cd_mass (n : ℕ) (x y : V 4) {c} (hc : c ∈ Icc 0.1 3) :
    ContDiffAt ℝ n mfun (x,y,c) := by
  have h0 : (x,y,c).2.2 ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ) < 0.1).trans_le hc.1)
  unfold mfun mass bump
  refine ContDiffAt.div (Real.smoothTransition.contDiff.contDiffAt.comp _ ?_) (by fun_prop)
    (pow_ne_zero _ h0)
  exact contDiffAt_const.sub (contDiffAt_const.mul
    (contDiff_sq_rad.contDiffAt.comp _ (by fun_prop (disch := exact h0))))

private lemma mass_bound (n : ℕ) :
    ∃ C : ℝ, ∀ D, Unit D → ∀ y ∈ K, ∀ x ∈ K,
      ContDiffAt ℝ n (mass (D y) y) x ∧ jnorm n (mass (D y) y) x ≤ C := by
  have k : IsCompact K := isCompact_closedBall ..
  obtain ⟨C, hC⟩ := (k.prod (k.prod (isCompact_Icc (a := (0.1:ℝ)) (b := 3))))
    |>.exists_bound_of_continuousOn (f := jnorm n mfun)
      fun _ h => (cd_mass n _ _ h.2.2).continuousAt_jnorm.continuousWithinAt
  refine ⟨C, fun D hD y hy x hx => ?_⟩
  have hs := hD.bounds hy
  have hc := cd_mass n x y hs
  exact ⟨hc.comp (f := fun z => (z,y,D y)) x (contDiffAt_id.prodMk contDiffAt_const),
    (jnorm_partial_left hc).trans ((le_abs_self _).trans (hC _ ⟨hx, hy, hs⟩))⟩

private lemma mass_cont (h : Unit D) (x) : ContinuousOn (fun y => mass (D y) y x) K :=
  fun y hy => ((cd_mass 0 x y (h.bounds hy)).continuousAt.comp
    (f := fun z => (x,z,D z)) (continuousAt_const.prodMk_nhds
      (continuousAt_id.prodMk_nhds h.1.continuous.continuousAt))).continuousWithinAt

private lemma finite_ball (r : ℝ) :
    IsFiniteMeasure (volume.restrict (closedBall (0 : V 4) r)) :=
  ⟨by simpa using (isCompact_closedBall (0 : V 4) r).measure_lt_top (μ := volume)⟩

private lemma rad_four (y : V 4) : rad y ≤ 2 * ‖y‖ := by
  have h := rad_le y
  push_cast at h
  rwa [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at h

private lemma bound (n : ℕ) :
    ∃ B : ℝ, ∀ D, Unit D → ∀ x : V 4, ‖x‖ < 0.001 →
      ContDiffAt ℝ n (soften D) x ∧ jnorm n (soften D) x ≤ B := by
  have : IsFiniteMeasure (volume.restrict K) := finite_ball _
  obtain ⟨C, hC⟩ := mass_bound n
  have hK : MeasurableSet K := measurableSet_closedBall
  refine ⟨∫ _ in K, C, fun D h x hx => ?_⟩
  have hx' : ‖x‖ < 0.04 := hx.trans (by norm_num)
  have hd : JetDominated (volume.restrict K) n (fun y => mass (D y) y) x :=
    ⟨.of_forall fun z => (mass_cont h z).aestronglyMeasurable hK,
      K, closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hx'), fun _ => C,
        integrable_const C, (ae_restrict_mem hK).mono (fun y hy => hC _ h y hy)⟩
  have e : (fun z => ∫ y in K, mass (D y) y z) =ᶠ[𝓝 x] soften D := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with z hz
    exact restrict_K h hz.le
  refine ⟨hd.contDiffAt.congr_of_eventuallyEq e.symm, ?_⟩
  rw [← jnorm_congr e]
  exact hd.jnorm_le.trans (integral_mono_ae hd.integrable_jnorm (integrable_const C)
    ((ae_restrict_mem hK).mono (fun y hy =>
      (hC _ h y hy x (mem_closedBall_zero_iff.mpr hx'.le)).2)))

private lemma lower :
    ∃ c : ℝ, 0 < c ∧ ∀ D, Unit D → c ≤ soften D 0 := by
  let S := closedBall (0 : V 4) 0.0001
  have : IsFiniteMeasure (volume.restrict S) := finite_ball _
  have hS : MeasurableSet S := measurableSet_closedBall
  have hs : S ⊆ K := closedBall_subset_closedBall (by norm_num)
  refine ⟨∫ _ in S, (1/27 : ℝ), ?_, fun D h => ?_⟩
  · have hp : 0 < volume.real S :=
      ENNReal.toReal_pos (measure_closedBall_pos volume _ (by norm_num)).ne'
        (isCompact_closedBall _ _).measure_lt_top.ne
    rw [setIntegral_const, smul_eq_mul]
    positivity
  rw [← restrict_K h (by norm_num)]
  have hi := (mass_cont h 0).integrableOn_compact (μ := volume) (isCompact_closedBall ..)
  apply le_trans _ (setIntegral_mono_set hi _ (Eventually.of_forall hs))
  · refine setIntegral_mono_on (integrable_const _) (hi.mono_set hs) hS fun y hy => ?_
    obtain ⟨lo, hi⟩ := h.bounds (hs hy)
    have hp : 0 < D y := (by norm_num : (0:ℝ) < 0.1).trans_le lo
    rw [mass, bump, Real.smoothTransition.one_of_one_le]
    · exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_left₀ hp.le hi 3).trans
        (by norm_num))
    · rw [rad_smul, abs_of_pos (by positivity), zero_sub, rad_neg]
      have hq := rad_four y
      have hb : (D y)⁻¹ * rad y ≤ 0.002 :=
        (inv_mul_le_iff₀ hp).mpr (by linarith [mem_closedBall_zero_iff.mp hy])
      nlinarith [mul_nonneg (inv_nonneg_of_nonneg hp.le) (rad_nonneg y)]
  · filter_upwards [ae_restrict_mem (show MeasurableSet K from measurableSet_closedBall)]
      with y hy
    exact div_nonneg (Real.smoothTransition.nonneg _) (pow_nonneg
      ((by norm_num : (0:ℝ) ≤ 0.1).trans (h.bounds hy).1) _)

private lemma tends_unit {ι : Type} {l : Filter ι} [NeBot l] [l.IsCountablyGenerated]
    {D' : ι → Field} (h : Unit D) (hu : ∀ᶠ i in l, Unit (D' i))
    (hp : ∀ y, Tendsto (fun i => D' i y) l (𝓝 (D y))) (n : ℕ) :
    TendsCAt n l (fun i => soften (D' i)) (soften D) 0 := by
  have hx : ∀ᶠ x in 𝓝 (0 : V 4), ‖x‖ < 0.001 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨B, hB⟩ := bound (n+1)
  refine .ascoli_of_pointwise (B := B) ?_ ?_
  · push_cast at hB
    filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually hx] with p hp hx
    exact hB _ hp _ hx
  filter_upwards [hx] with x hx
  rw [← restrict_K h hx.le]
  have hK : MeasurableSet K := measurableSet_closedBall
  have : IsFiniteMeasure (volume.restrict K) := finite_ball _
  obtain ⟨C, hC⟩ := mass_bound 0
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (hu.mono fun i hi => (mass_cont hi x).aestronglyMeasurable hK)
    ?_ (integrable_const C) ?_).congr' (hu.mono fun _ hi => restrict_K hi hx.le)
  · filter_upwards [hu] with i hi
    filter_upwards [ae_restrict_mem hK] with y hy
    simpa only [jnorm_zero] using (hC _ hi y hy x
      (mem_closedBall_zero_iff.mpr (hx.le.trans (by norm_num)))).2
  · filter_upwards [ae_restrict_mem hK] with y hy
    have hxy : Tendsto (fun i => (x,y,D' i y)) l (𝓝 (x,y,D y)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hp y))
    have hres := (cd_mass 0 x y (h.bounds hy)).continuousAt.tendsto.comp hxy
    exact hres

private lemma unit_of (h : Lip D) {x} (hx : 0 < D x) : Unit (magnify D x (D x)) := by
  refine ⟨h.mag _ hx, ?_⟩
  rw [magnify, smul_zero, add_zero, div_self hx.ne']
  constructor <;> norm_num

private lemma tends {ι : Type} {l : Filter ι} [NeBot l] [l.IsCountablyGenerated]
    {D' : ι → Field} (h : Lip D) (hu : ∀ᶠ i in l, Lip (D' i))
    (hp : ∀ y, Tendsto (fun i => D' i y) l (𝓝 (D y))) (n : ℕ) {x} (hx : 0 < D x) :
    TendsCAt n l (fun i => soften (D' i)) (soften D) x := by
  have hp' (y) : Tendsto (fun i => magnify (D' i) x (D x) y) l
      (𝓝 (magnify D x (D x) y)) :=
    (hp _).div_const _
  have hu' : ∀ᶠ i in l, Unit (magnify (D' i) x (D x)) := by
    have h0 := hp' 0
    rw [show magnify D x (D x) 0 = 1 by simp [magnify, hx.ne']] at h0
    filter_upwards [hu, h0 (Icc_mem_nhds (a := 0.5) (b := 2) (by norm_num) (by norm_num))]
      with i hi h using ⟨hi.mag _ hx, h⟩
  have ht := tends_unit (unit_of h hx) hu' hp' n
  simp_rw [soften_mag _ _ hx] at ht
  let g z := (D x)⁻¹ • (z-x)
  rw [← show g x = 0 by simp [g]] at ht
  have hg : ContDiffAt ℝ n g x := by unfold g; fun_prop
  have e (f : Field) (z) : magnify f x (D x) (g z) * D x = f z := by
    rw [magnify, div_mul_cancel₀ _ hx.ne']
    unfold g
    rw [smul_inv_smul₀ hx.ne', add_sub_cancel]
  exact ((hg.tendsCAt.andThen ht).mul
    (tendsCAt_const (tendsto_const_nhds (x := D x)))).congr
    (.of_forall (fun _ => e _ _)) (.of_forall (fun _ => e _ _))

/-! ## Distance scale -/

private def radius (d : Kit) (u : ℝ) (x : V 4) : ℝ :=
  u * rad x + d.distTo x

/-- Regularized distance scale with floor u (on relative distance). -/
public def soft (d : Kit) (u : ℝ) : V 4 → ℝ :=
  soften (radius d u)

private lemma lip_radius (d : Kit) {u} (hu : u ∈ Ioc 0 2) :
    Lip (radius d u) := by
  intro x y
  unfold radius
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos hu.1]
  apply (add_le_add (mul_le_mul hu.2 ((abs_rad_sub_rad_le x y).trans (rad_four _))
    (abs_nonneg _) (by norm_num)) (d.abs_distTo_sub_le x y)).trans
  linarith [norm_nonneg (x-y)]

private lemma radius_pos (d : Kit) {u} (hu : 0 < u) {x} (hx : x ∈ X) :
    0 < radius d u x :=
  add_pos_of_pos_of_nonneg (mul_pos hu (rad_pos_iff.mpr hx)) (d.distTo_nonneg _)

public lemma soft_dy (d : Kit) (u : ℝ) (k : ℤ) (x : V 4) :
    soft d u (dy (k * d.period) x) = 2^(k*d.period) * soft d u x := by
  have hr : 0 < (2:ℝ) ^ (k * d.period) := by positivity
  have e : magnify (radius d u) 0 (2 ^ (k * d.period)) = radius d u := by
    funext y
    rw [magnify, zero_add, ← dy, radius, rad_dy, d.distTo_dy_mul, radius,
      div_eq_iff hr.ne']
    ring
  have m := soften_mag (radius d u) 0 hr
  rw [e] at m
  have h := congrFun m.symm x
  rw [magnify, zero_add, div_eq_iff hr.ne', mul_comm _ ((2:ℝ) ^ _)] at h
  exact h

open SmoothBranching.Ultra

public lemma soft_control (d : Hy Kit) {u : Hy ℝ} (hu : Ev (u ∈ Ioc 0 2))
    {x : Hy (V 4)} (hx : Ev (x ∈ X)) (β : Budget) :
    Ev (0 < soft d u x) ∧ soft d u x ≐[β] d.rel u x * rad x ∧
      RawJet β (soft d u x) (d.rel u x) (soft d u) x := by
  let A : Hy ℝ := d.rel u x * rad x
  let M : Hy Field := magnify (soft d u) x A
  have e : Ev (0 < A ∧ Unit (magnify (radius d u) x A) ∧
      soften (magnify (radius d u) x A) = M) := by
    filter_upwards [hu, hx] with i hu hx
    have ea : A = radius d u x := by
      unfold A
      rw [Kit.rel, add_mul, div_mul_cancel₀ _ (rad_pos_iff.mpr hx).ne', radius]
    have hp : 0 < A := ea.trans_gt (radius_pos _ hu.1 hx)
    exact ⟨hp, ea.symm ▸ unit_of (lip_radius d hu) (radius_pos d hu.1 hx), soften_mag _ _ hp⟩
  have jm : AllJetAt β 1 M 0 := by
    intro n
    obtain ⟨B, hB⟩ := bound n
    refine .of_bound (B := B) (by ugrow []) ?_
    filter_upwards [e] with i h
    rw [← h.2.2]
    exact hB _ h.2.1 0 (by norm_num)
  obtain ⟨c, hc, hl⟩ := lower
  have hb : Ev (c ≤ M 0 ∧ M 0 = soft d u x / A) := by
    filter_upwards [e] with i h
    constructor
    · rw [← h.2.2]; exact hl _ h.2.1
    · unfold M magnify
      rw [smul_zero, add_zero]
  have v : M 0 ≲[β] 1 := by ugrow [jm.val]
  have hv : Ev (0 < soft d u x) ∧ soft d u x ≐[β] A := by
    ugrow [hc, hb, v, e.left]
  refine ⟨hv.1, hv.2, ?_⟩
  have j : AllJetAt β (soft d u x) (fun y => M y * A) 0 := by jgrow [jm, hv]
  refine j.congr ?_
  filter_upwards [e.left] with i h
  exact .of_forall fun _ => (div_mul_cancel₀ _ h.ne').symm

/-! ## Continuity under variation -/

private lemma varies {d d' : Kit} (hp : d.period = d'.period)
    (hs : d.slots = d'.slots) (ht : d.tiny = d'.tiny)
    {ε : ℝ} (he : 0 < ε)
    (h : ∀ i ∈ d.slots, ‖(d.v i).x - (d'.v i).x‖ ≤ ε * ‖(d.v i).x‖) (x : V 4) :
    d'.distTo x - d.distTo x ≤ ε * (2 * ‖x‖) := by
  rw [sub_le_comm]
  refine (le_infDist d.sites_nonempty).mpr fun y hy => ?_
  rw [dist_eq_norm]
  by_cases e : ‖x‖ ≤ ‖x-y‖
  · exact (sub_le_self _ (by positivity)).trans ((d'.distTo_le x).trans e)
  rcases hy with rfl | ⟨⟨i,l⟩, hi, rfl⟩
  · simp at e
  have hi' : d'.big (i,l) := by
    unfold Kit.big Kit.has
    rw [← hs, ← ht]
    exact hi
  have b : ‖(d.vertex (i,l)).x‖ ≤ 2 * ‖x‖ := by
    linarith [norm_sub_norm_le (d.vertex (i,l)).x x,
      norm_sub_rev x (d.vertex (i,l)).x]
  have g : ‖(d.vertex (i,l)).x - (d'.vertex (i,l)).x‖ ≤ ε * ‖(d.vertex (i,l)).x‖ := by
    change ‖(2:ℝ) ^ (l * d.period) • (d.v i).x -
      (2:ℝ) ^ (l * d'.period) • (d'.v i).x‖ ≤
        ε * ‖(2:ℝ) ^ (l * d.period) • (d.v i).x‖
    rw [hp, ← smul_sub, norm_smul, norm_smul, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (h i hi.1) (norm_nonneg _)
  rw [sub_le_iff_le_add]
  apply (d'.distTo_le_vertex hi' x).trans
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add le_rfl (g.trans (mul_le_mul_of_nonneg_left b he.le)))

private lemma radius_tends {a : Lot} (ha : a.Steady 0) {t} (ht : t ∈ a.K)
    (hp : ∃ p, ∀ s ∈ a.K, (a.d s).period = p)
    (hv : ∀ i ∈ (a.d t).slots, ((a.d t).v i).x ≠ 0) (u : ℝ) (y : V 4) :
    Tendsto (fun s => radius (a.d s) u y) (𝓝[a.K] t) (𝓝 (radius (a.d t) u y)) := by
  refine tendsto_const_nhds.add (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  obtain ⟨_, hp⟩ := hp
  let δ := ε / (2 * ‖y‖ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have e : ∀ᶠ s in 𝓝[a.K] t, ∀ i ∈ (a.d t).slots,
      ‖((a.d t).v i).x - ((a.d s).v i).x‖ ≤ δ * ‖((a.d t).v i).x‖ ∧
      ‖((a.d s).v i).x - ((a.d t).v i).x‖ ≤ δ * ‖((a.d s).v i).x‖ := by
    rw [eventually_all_finset]
    intro i hi
    have h := Vertex.continuous_x.continuousAt.tendsto.comp
      (ha.v i ((ha.slots t ht) ▸ hi) t ht)
    have hl : ‖((a.d t).v i).x - ((a.d t).v i).x‖ < δ * ‖((a.d t).v i).x‖ := by
      rw [sub_self, norm_zero]
      exact mul_pos hd (norm_pos_iff.mpr (hv i hi))
    exact (((tendsto_const_nhds.sub h).norm.eventually_lt tendsto_const_nhds hl).and
      ((h.sub tendsto_const_nhds).norm.eventually_lt (tendsto_const_nhds.mul h.norm) hl))
      |>.mono fun s he => ⟨he.1.le, he.2.le⟩
  filter_upwards [self_mem_nhdsWithin, e] with s hs e
  have p := (hp _ ht).trans (hp _ hs).symm
  have s₁ := (ha.slots _ ht).trans (ha.slots _ hs).symm
  have t₁ := (ha.tiny _ ht).trans (ha.tiny _ hs).symm
  have h := varies p s₁ t₁ hd (fun i hi => (e i hi).1) y
  have h' := varies p.symm s₁.symm t₁.symm hd (fun i hi => (e i (s₁.symm ▸ hi)).2) y
  rw [Real.dist_eq]
  refine (abs_le.mpr ⟨by rw [neg_le, neg_sub]; exact h', h⟩).trans_lt ?_
  linarith [show δ * (2 * ‖y‖ + 1) = ε from div_mul_cancel₀ _ (by positivity)]

/-! ## Masks -/

open SmoothBranching.Rig.Zoom
open scoped _root_.ContDiff

public lemma raw_rad (β : Budget) {x : Hy (V 4)} (hx : Ev (x ∈ X))
    {s : Hy ℝ} (hs : s ≲[β] 1) : RawJet β (rad x) s rad x := by
  have hm : Ev (rad ((rad x)⁻¹ • x) = 1) := by
    filter_upwards [hx] with i hx
    have hp := rad_pos_iff.mpr hx
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hb : ‖(rad x)⁻¹ • x‖ ≲[β] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (hm.mono fun h => (norm_le_rad _).trans h.le)
  let f : Hy (V 4 → V 4) := fun y => (rad x)⁻¹ • x + s • y
  have j : AllJetAt β 1 (fun y => rad (f y)) 0 := by
    have jf : AllJetAt β 1 f 0 := (.add (.const hb)
      (by jgrow [hs, show Ev (‖(0 : V 4)‖ = 0) from .of_forall (norm_zero)]))
    refine jf.comp_left (.of_compact (isCompact_rad_eq 1)
      (fun y hy => contDiffAt_rad (rad_pos_iff.mp (by rw [show rad y = 1 from hy]; norm_num))) ?_)
    simpa only [f, smul_zero, add_zero]
  have j' : AllJetAt β (rad x) (fun y => rad x * rad (f y)) 0 := by jgrow [j]
  refine j'.congr ?_
  filter_upwards [hx] with i hx
  have hp := rad_pos_iff.mpr hx
  apply Eventually.of_forall
  intro y
  unfold Raw
  rw [show x + (s * rad x) • y = rad x • f y by
    unfold f; rw [smul_add, smul_inv_smul₀ hp.ne', smul_smul, mul_comm s]]
  rw [rad_smul, abs_of_pos hp]

private lemma positive (d : Kit) {u} (hu : u ∈ Ioc 0 2) {x} (hx : x ∈ X) :
    0 < soft d u x := by
  have hp := radius_pos d hu.1 hx
  obtain ⟨c, hc, hh⟩ := lower
  have h := hc.trans_le (hh _ (unit_of (lip_radius d hu) hp))
  rw [soften_mag _ _ hp, magnify, smul_zero, add_zero, div_pos_iff_of_pos_right hp] at h
  exact h

private def ratio (u a : ℝ) (d : Kit) (x : V 4) : ℝ :=
  soft d u x / (soft d u x + a * rad x)

private def clip (v : ℝ) : ℝ := Real.smoothTransition (3*v-1)

private lemma cd_clip : ContDiff ℝ ∞ clip :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private def mask (u a : ℝ) (d : Kit) (x : V 4) : ℝ :=
  clip (ratio u a d x)

private lemma tracks {A : Lot} (hA : A.Steady 0) (hp : ∃ p, ∀ s ∈ A.K, (A.d s).period = p)
    (hv : ∀ t ∈ A.K, ∀ i ∈ (A.d t).slots, ((A.d t).v i).x ≠ 0)
    {u a} (hu : u ∈ Ioc 0 2) (ha : 0 < a) (n : ℕ) :
    Tracks n A.K (fun t => mask u a (A.d t)) := by
  intro t ht x hx
  have := nhdsWithin_neBot_of_mem ht
  have hs : TendsCAt n (𝓝[A.K] t) (fun s => soft (A.d s) u) (soft (A.d t) u) x :=
    tends (lip_radius _ hu) (.of_forall fun _ => lip_radius _ hu)
      (radius_tends hA ht hp (hv _ ht) _) n (radius_pos _ hu.1 hx)
  have hr : ContDiffAt ℝ n (fun y => a * rad y) x :=
    contDiffAt_const.mul (contDiffAt_rad hx)
  have ht : TendsCAt n (𝓝[A.K] t) (fun s => ratio u a (A.d s)) (ratio u a (A.d t)) x :=
    hs.div (hs.add hr.tendsCAt) (add_pos (positive _ hu hx) (mul_pos ha (rad_pos_iff.mpr hx))).ne'
  exact ht.andThen ((cd_clip.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.tendsCAt)

private lemma echo (u a : ℝ) (d : Kit) : Echo d.period (mask u a d) := by
  intro x
  unfold mask ratio
  rw [← one_mul (d.period : ℤ), soft_dy, rad_dy,
    mul_left_comm a, ← mul_add, mul_div_mul_left _ _ (by positivity)]

private lemma outside_dist {Ph : ℕ} {b : ℝ} (hb : b ∈ Ioc 0 1) {d : Kit} {z : V 4}
    (hz : z ∈ unpunctured Ph b d) :
    b^Ph * rad z ≤ 3 * d.distTo z := by
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 3)]
  refine (le_infDist d.sites_nonempty).mpr fun y hy => ?_
  rw [dist_eq_norm, div_le_iff₀' (by norm_num : (0:ℝ) < 3)]
  have h : b^Ph * rad y ≤ ‖z-y‖ := by
    rcases hy with rfl | ⟨i,hi,rfl⟩
    · simp
    · exact hz.2 i hi
  have hu := pow_le_one₀ hb.1.le hb.2 (n := Ph)
  have he := mul_le_mul_of_nonneg_left (rad_sub_rad_le z y) (pow_nonneg hb.1.le Ph)
  linarith [mul_le_mul_of_nonneg_right hu (rad_nonneg (z-y)), rad_four (z-y)]

section
variable [Zoom] [Depth] [Early] [Slow]

private lemma ru : Ev (r ∈ Ioc 0 2) :=
  r_pos.and (r_lt.mono fun h => h.le.trans (by norm_num))

private lemma raw_mask {a : Hy ℝ} (ha : Ev (0 < a)) (d : Hy Kit)
    {x : Hy (V 4)} (hx : Ev (x ∈ X)) :
    RawJet subp 1 (d.rel r x) (mask r a d) x := by
  obtain ⟨hp, _, j⟩ := soft_control d ru hx subp
  have hb : Ev (0 < rad x) := hx.mono rad_pos_iff.mpr
  have hd : d.rel r x ≲[subp] 1 := by
    have h : Ev (0 ≤ d.distTo x ∧ d.distTo x ≤ rad x) :=
      .of_forall ⟨d.distTo_nonneg _, (d.distTo_le _).trans (norm_le_rad _)⟩
    unfold Kit.rel
    tempoR [hb, h]
  let m : Hy (V 4 → V 4) := fun y => x + (d.rel r x * rad x) • y
  have hm : Ev (soft d r (m 0) = soft d r x ∧ rad (m 0) = rad x) := .of_forall (by simp [m])
  change AllJetAt _ _ (fun y => soft d r (m y)) 0 at j
  have jr : AllJetAt subp (rad x) (fun y => rad (m y)) 0 := raw_rad _ hx hd
  have jq : AllJetAt subp 1 (fun y => ratio r a d (m y)) 0 := by
    unfold ratio
    jgrow [j, jr, hm, ha, hp, hb]
  refine jq.comp_left (.of_compact (isCompact_Icc (a := (0:ℝ)) (b := 1))
    (fun _ _ => cd_clip.contDiffAt) ?_)
  filter_upwards [hm, ha, hp, hb] with i hm ha hp hb
  rw [ratio, hm.1, hm.2]
  exact ⟨div_nonneg hp.le (by positivity), div_le_one_of_le₀
    (le_add_of_nonneg_right (by positivity)) (by positivity)⟩

omit [Depth] [Slow] in
private lemma p_tick (n : ℕ) : Ev (0 < b^n) ∧ b^n ≐[poly] 1 := by
  induction n with
  | zero => simp only [pow_zero]; ugrow []
  | succ n ih => simp only [pow_succ]; ugrow [ih,b_tick]

private lemma carve_mask (d : Hy Kit) (Ph : ℕ) :
    Carve d Ph (b^Ph * b * b) (mask r (b^Ph * b) d) where
  echo := .of_forall (echo _ _ _)
  outside := by
    rw [ev_forall]; intro x
    rw [ev_imp]; intro hx
    obtain ⟨hp, hs, _⟩ := soft_control d ru hx.left subp
    have hb : Ev (0 < rad x) := hx.left.mono rad_pos_iff.mpr
    have hu : Ev (b ^ Ph * rad x ≤ 3 * d.distTo x) := by
      filter_upwards [hx, b_pos, b_lt] with i h p q using outside_dist ⟨p, q.le⟩ h
    unfold Kit.rel at hs
    have he : Ev (0 < b^Ph * b * rad x ∧ 2 * (b ^ Ph * b * rad x) ≤ soft d r x) := by
      tempoR [hp, hs, hb, hu, p_tick Ph]
    filter_upwards [he] with i he
    refine Real.smoothTransition.one_of_one_le ?_
    rw [ratio, le_sub_iff_add_le, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    linarith
  ord := by tempoR [p_tick Ph]
  range := by
    have h : Ev (0 < b^Ph ∧ b^Ph ≤ 1) := by
      filter_upwards [b_pos, b_lt] with i p q using ⟨pow_pos p _, pow_le_one₀ p.le q.le⟩
    tempoR [h]
  inside := by
    rw [ev_forall]; intro x
    rw [ev_imp]; intro hx
    rw [ev_imp]; intro hm
    obtain ⟨hp, hs, _⟩ := soft_control d ru hx subp
    have hb : Ev (0 < rad x) := hx.mono rad_pos_iff.mpr
    have hd : Ev (r ≤ d.rel r x) := .of_forall (d.scale_le_rel ..)
    have he : Ev (2 * soft d r x ≤ b ^ Ph * b * rad x) := by
      tempoR [hp, hs, hb, hd, hm]
    filter_upwards [he, hp] with i he hp
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [ratio, sub_nonpos, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  jet _ hx := raw_mask (by tempoR [p_tick Ph]) d hx

public theorem carve (a : Hy Lot) (Ph : ℕ)
    (steady : Ev (a.Steady 0)) (samePeriod : Ev (∃ p, ∀ t ∈ a.K, (a.d t).period = p))
    (base : ∀ t : Hy Param, Ev (t ∈ a.K) → StrongBase (a.d t)) :
    ∃ (τ : Hy ℝ) (χ : Hy (Param → V 4 → ℝ)),
      Ev (∀ n : ℕ, Tracks n a.K χ) ∧
      ∀ t : Hy Param, Ev (t ∈ a.K) → Carve (a.d t) Ph τ (χ t) := by
  refine ⟨_, fun t => mask r (b ^ Ph * b) (a.d t), ?_, fun _ _ => carve_mask _ _⟩
  have hv : Ev (∀ t ∈ a.K, ∀ i ∈ (a.d t).slots, ((a.d t).v i).x ≠ 0) := by
    rw [ev_forall]; intro t
    rw [ev_imp]; intro ht
    filter_upwards [(base t ht).vertex] with j hj i hi
    rw [← Kit.vertex_zero]
    exact (hj (i,0) hi).mem
  filter_upwards [steady, samePeriod, hv, ru, b_pos] with i ha hp hv hu hb
    using tracks ha hp hv hu (by positivity)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic
