module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Profiles
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
import OAI.Analysis.Volterra.Duhamel

/-! # The scale evolution -/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology
open Real (exp log sqrt)

/-! ## The scale clock -/

section

variable {s h T : ℝ}

@[simp] theorem elapsed_zero : elapsed 0 = 0 := by norm_num [elapsed]

theorem elapsed_lt_half (s) : elapsed s < 1/2 :=
  sub_lt_self _ (by positivity)

theorem elapsed_add (s h) :
    elapsed (s + h) = elapsed s + exp (-s)^2 * elapsed h := by
  rw [elapsed, neg_add, Real.exp_add, elapsed, elapsed]; ring

theorem zoomTime_add (T s h : ℝ) :
    T - exp (-(s+h))^2/2 = T - exp (-s)^2/2 + exp (-s)^2 * elapsed h := by
  rw [elapsed, neg_add, Real.exp_add]; ring

@[fun_prop]
theorem continuous_elapsed : Continuous elapsed := by unfold elapsed; fun_prop

theorem strictMono_elapsed : StrictMono elapsed := by
  intro x y hxy
  apply sub_lt_sub_left
  gcongr

@[simp]
theorem elapsed_pos : 0 < elapsed s ↔ 0 < s := by
  simpa using (@StrictMono.lt_iff_lt _ _ _ _ _ strictMono_elapsed 0 s)

@[simp]
theorem elapsed_nonneg : 0 ≤ elapsed s ↔ 0 ≤ s := by
  simpa using (@StrictMono.le_iff_le _ _ _ _ _ strictMono_elapsed 0 s)

theorem zoomTime_lt (T s : ℝ) : T - exp (-s)^2/2 < T :=
  sub_lt_self _ (by positivity)

theorem tendsto_zoomTime (T : ℝ) :
    Tendsto (fun s ↦ T - exp (-s)^2/2) atTop (𝓝 T) := by
  have he : Tendsto (fun s ↦ exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa using ((he.pow 2).div_const 2).const_sub T

theorem tendsto_elapsed : Tendsto elapsed atTop (𝓝 (1/2)) :=
  tendsto_zoomTime _

end

/-! ## The forward scale evolution -/

section

open FlowTheory

variable {f x : E} {s h T r t : ℝ}

theorem F_of_nonneg (hs : 0 ≤ s) (x : E) :
    F s x = dilate (exp (-s)) (S (elapsed s) x) :=
  ite_eq_left hs

variable [FlowTheory]

/-! ### Lifespan -/

theorem regular_zero (x : E) : Regular 0 x :=
  ⟨le_rfl, by simpa using life_pos x⟩

omit [FlowTheory] in
theorem Regular.mono (h : Regular s x) {t} (ht : 0 ≤ t) (hle : t ≤ s) : Regular t x :=
  ⟨ht, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (strictMono_elapsed.monotone hle)) h.2⟩

theorem Regular.add_iff (hs : Regular s x) (hh : 0 ≤ h) :
    Regular (s+h) x ↔ Regular h (F s x) := by
  rw [Regular, Regular, F_of_nonneg hs.1, lt_life_dilate (Real.exp_pos _),
    lt_life_S_iff (elapsed_nonneg.mpr hs.1) hs.2, elapsed_add,
    and_iff_right hh, and_iff_right (add_nonneg hs.1 hh)]

theorem regular_rotate (g : O3) :
    Regular s (rotate g x) ↔ Regular s x := by
  rw [Regular, Regular, life_rotate]

theorem Regular.eventually (hs : Regular s x) : ∀ᶠ y in 𝓝 x, Regular s y :=
  (eventually_lt_life hs.2).mono fun _ h ↦ ⟨hs.1, h⟩

theorem lt_life_restart (ht : 0 ≤ t) (hl : (t : EReal) < life f) (z : R3)
    (hr : 0 < r) :
    (h : EReal) < life (restart t z r f) ↔ ((t + r^2 * h : ℝ) : EReal) < life f := by
  rw [restart, lt_life_dilate hr, life_translate, lt_life_S_iff ht hl]

theorem regular_zoom (z : R3) (ht : 0 ≤ T - exp (-s)^2/2)
    (hl : ((T - exp (-s)^2/2 : ℝ) : EReal) < life f) (hh : 0 ≤ h) :
    Regular h (zoom s f T z) ↔ ((T - exp (-(s+h))^2/2 : ℝ) : EReal) < life f := by
  rw [Regular, and_iff_right hh, zoomTime_add]
  exact lt_life_restart ht hl z (Real.exp_pos _)

omit [FlowTheory] in
theorem all_regular_iff :
    (∀ s, 0 ≤ s → Regular s x) ↔ ((1/2 : ℝ) : EReal) ≤ life x := by
  constructor
  · intro h
    exact le_of_tendsto (EReal.tendsto_coe.mpr tendsto_elapsed)
      ((eventually_ge_atTop 0).mono fun s hs ↦ (h s hs).2.le)
  · exact fun h s hs ↦ ⟨hs, (EReal.coe_lt_coe_iff.mpr (elapsed_lt_half s)).trans_le h⟩

theorem le_life_restart (ht : 0 ≤ t) (hl : (t : EReal) < life f) (z : R3)
    (hr : 0 < r) :
    (h : EReal) ≤ life (restart t z r f) ↔ ((t + r^2 * h : ℝ) : EReal) ≤ life f := by
  have hr2 : 0 < r^2 := by positivity
  have e : Tendsto (fun x ↦ x) (𝓝[<] h) (𝓝 h) := tendsto_id'.mpr nhdsWithin_le_nhds
  constructor
  · intro hh
    apply le_of_tendsto (EReal.tendsto_coe.mpr
      (tendsto_const_nhds.add (e.const_mul _)))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((lt_life_restart ht hl z hr).mp ((EReal.coe_lt_coe_iff.mpr hs).trans_le hh)).le
  · intro hh
    apply le_of_tendsto (EReal.tendsto_coe.mpr e)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : s < h := hs
    exact ((lt_life_restart ht hl z hr).mpr
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by gcongr)) hh)).le

/-! ### Dependence at a fixed scale time -/

theorem Regular.analyticAt (hs : Regular s x) : AnalyticAt ℝ (F s) x := by
  simp_rw [show F s = _ from funext (F_of_nonneg hs.1)]
  exact (dilate _).analyticAt _ |>.comp (analytic_S hs.2)

theorem analyticAt_zoom (z : R3) (ht : 0 < T - exp (-s)^2/2)
    (hl : ((T - exp (-s)^2/2 : ℝ) : EReal) < life f) :
    AnalyticAt ℝ (fun p : E × ℝ × R3 ↦ zoom s p.1 p.2.1 p.2.2) (f,T,z) := by
  have ha : AnalyticAt ℝ (fun p : E × ℝ × R3 ↦
      (p.2.1 - exp (-s)^2/2, p.1, p.2.2)) (f,T,z) :=
    ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_const).prod
      (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd))
  unfold zoom
  have hb := (analytic_translate ht hl z).comp_of_eq ha rfl
  have hc := ((dilate (exp (-s))).analyticAt _).comp hb
  exact hc

variable [SpaceTheory]

@[simp] theorem F_zero (x : E) : F 0 x = x := by
  simp [F_of_nonneg, S_zero]

theorem F_add (hs : 0 ≤ s) (hh : 0 ≤ h) (x : E) :
    F (s+h) x = F h (F s x) := by
  rw [F_of_nonneg (add_nonneg hs hh), F_of_nonneg hh, F_of_nonneg hs,
    S_dilate (Real.exp_pos _), dilate_dilate, elapsed_add, neg_add, Real.exp_add,
    mul_comm (exp (-s)) (exp (-h)),
    S_add x (elapsed_nonneg.mpr hs) (mul_nonneg (sq_nonneg _) (elapsed_nonneg.mpr hh))]

theorem F_rotate (hs : 0 ≤ s) (g : O3) (x : E) :
    F s (rotate g x) = rotate g (F s x) := by
  rw [F_of_nonneg hs, F_of_nonneg hs, S_rotate, rotate_dilate]

theorem zoom_add (ht : 0 ≤ T - exp (-s)^2/2) (hh : 0 ≤ h) (f : E) (z : R3) :
    zoom (s+h) f T z = F h (zoom s f T z) := by
  rw [zoom, zoom, F_of_nonneg hh, S_dilate (Real.exp_pos _), S_translate, zoomTime_add,
    S_add f ht (mul_nonneg (sq_nonneg _) (elapsed_nonneg.mpr hh)),
    neg_add, Real.exp_add, dilate_dilate, mul_comm (exp (-s)) (exp (-h))]

omit [FlowTheory] in
theorem zoom_centered (hs : 0 ≤ s) (f : E) : zoom s f (1/2) 0 = F s f := by
  rw [zoom, F_of_nonneg hs, elapsed, translate_zero]

theorem Regular.tendsto_F {ι : Type*} {u : ι → ℝ} {y : ι → E} {l : Filter ι}
    (hs : Regular s x) (hu : Tendsto u l (𝓝 s)) (hu₀ : ∀ᶠ i in l, 0 ≤ u i)
    (hy : Tendsto y l (𝓝 x)) : Tendsto (fun i ↦ F (u i) (y i)) l (𝓝 (F s x)) := by
  have hv : Tendsto (fun i ↦ S (elapsed (u i)) (y i)) l (𝓝 (S (elapsed s) x)) :=
    (continuousAt_S hs.2).tendsto.comp
      ((continuous_elapsed.continuousAt.tendsto.comp hu).prodMk_nhds hy)
  rw [F_of_nonneg hs.1]
  refine (continuousAt_dilate.tendsto.comp (hu.neg.rexp.prodMk_nhds hv)).congr' ?_
  exact hu₀.mono fun i hi ↦ (F_of_nonneg hi (y i)).symm

open scoped NNReal

/-- Common Lipschitz neighborhood up to a regular scale time. -/
theorem Regular.lipschitz_F (hs : Regular s x) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ h ∈ Icc 0 s,
      (∀ y ∈ U, Regular h y) ∧ LipschitzOnWith K (F h) U := by
  obtain ⟨K, U, hU, hK⟩ := lipschitz_S hs.2
  refine ⟨K, U ∩ {y | Regular s y}, inter_mem hU hs.eventually, fun h hh ↦
    ⟨fun y hy ↦ Regular.mono hy.2 hh.1 hh.2, ?_⟩⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [F_of_nonneg hh.1, F_of_nonneg hh.1, dist_dilate (Real.exp_pos _).le]
  apply le_trans _ ((hK _ (strictMono_elapsed.monotone hh.2)).dist_le_mul y hy.1 z hz.1)
  apply mul_le_of_le_one_left dist_nonneg
  exact Real.rpow_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.1)) (by norm_num)

end

/-!
## The constants in a tracking estimate

`standardize_tracking` puts the tracking constants on a standard scale,
so it's easy to combine bounds or take them uniform on neighborhoods of
compacta.
-/

section

variable {f : E} {a : Settings} {B C : ℝ}

theorem TracksWith.tracks (h : TracksWith B f a) : Tracks f a := ⟨B, h⟩

theorem Tracks.pos (h : Tracks f a) : 0 < a.1 := h.choose_spec.pos

theorem Tracks.existsUntil (h : Tracks f a) : (a.1 : EReal) ≤ life f := h.choose_spec.existsUntil

theorem Tracks.pose (h : Tracks f a) : IsReturning a.2.2 := h.choose_spec.pose

theorem TracksWith.zoom_pos (h : TracksWith B f a) {s : ℝ} (hs : B < s) :
    0 < a.1 - exp (-s)^2/2 := by
  apply lt_of_le_of_lt (h.starts _ le_rfl)
  gcongr

theorem Tracks.zoom_lt_life (h : Tracks f a) (s) :
    ((a.1 - exp (-s)^2/2 : ℝ) : EReal) < life f :=
  (EReal.coe_lt_coe_iff.mpr (zoomTime_lt ..)).trans_le h.existsUntil

theorem TracksWith.mono (h : TracksWith B f a) (hle : B ≤ C) : TracksWith C f a where
  one_le := h.one_le.trans hle
  pos := h.pos
  existsUntil := h.existsUntil
  pose := h.pose
  starts _ hs := h.starts _ (hle.trans hs)
  bound s hs := by
    have hb : 0 < B := lt_of_lt_of_le zero_lt_one h.one_le
    have hc : 0 < C := hb.trans_le hle
    have : 0 < s := hc.trans_le hs
    refine (h.bound s (hle.trans hs)).trans ?_
    rw [neg_div, neg_div]
    gcongr

theorem tendsto_decay {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun s ↦ C * exp (-s/γ)) atTop (𝓝 0) := by
  simp_rw [neg_div]
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_div_const hγ))
  simpa using h.const_mul C

theorem Tracks.tendsto (h : Tracks f a) :
    Tendsto (fun s ↦ dist (zoom s f a.1 a.2.1) (F s a.2.2)) atTop (𝓝 0) := by
  obtain ⟨B, h⟩ := h
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ((eventually_ge_atTop B).mono h.bound) (tendsto_decay (zero_lt_one.trans_le h.one_le))

theorem standardize_bound (s₀ C : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B, 1 ≤ B ∧ s₀ ≤ B ∧ ∀ s ≥ B, C * exp (-γ*s) ≤ B * exp (-s/B) := by
  let B := max (max 1 s₀) (max C (1/γ))
  have hB : 1 ≤ B := le_max_of_le_left (le_max_left ..)
  have hB' := zero_lt_one.trans_le hB
  refine ⟨B, hB, le_max_of_le_left (le_max_right ..), fun s hs ↦ ?_⟩
  have hC : C ≤ B := le_max_of_le_right (le_max_left ..)
  have h : 1 / B ≤ γ := (one_div_le hB' hγ).mpr (le_max_of_le_right (le_max_right ..))
  refine (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans ?_
  rw [show -s/B = -(1/B)*s by ring]
  have := hB'.trans_le hs
  gcongr

theorem standardize_tracking {m : ℝ} (hm : 0 < m) (s₀ C : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B, ∀ (f : E) (a : Settings), m ≤ a.1 → (a.1 : EReal) ≤ life f → IsReturning a.2.2 →
      (∀ s ≥ s₀, 0 ≤ a.1 - exp (-s)^2/2 →
        dist (zoom s f a.1 a.2.1) (F s a.2.2) ≤ C * exp (-γ*s)) →
      TracksWith B f a := by
  obtain ⟨s₁, h₁⟩ := eventually_atTop.mp ((tendsto_zoomTime m).eventually_const_le hm)
  obtain ⟨B, hB, hBs, hbound⟩ := standardize_bound (max s₁ s₀) C hγ
  refine ⟨B, fun f a ha ht hy h ↦ ?_⟩
  have starts : ∀ s ≥ B, 0 ≤ a.1 - exp (-s)^2/2 := fun s hs ↦
    le_trans (h₁ s ((max_le_iff.mp hBs).1.trans hs)) (by gcongr)
  exact ⟨hB, hm.trans_le ha, ht, hy, starts, fun s hs ↦
    (h s ((max_le_iff.mp hBs).2.trans hs) (starts s hs)).trans (hbound s hs)⟩

/-- Tracking as in Paper V §7. -/
theorem tracks_iff :
    Tracks f a ↔ 0 < a.1 ∧ (a.1 : EReal) ≤ life f ∧ IsReturning a.2.2 ∧
      ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ s in atTop,
        dist (zoom s f a.1 a.2.1) (F s a.2.2) ≤ C * exp (-γ*s) := by
  constructor
  · rintro ⟨B, h⟩
    have hB := zero_lt_one.trans_le h.one_le
    refine ⟨h.pos, h.existsUntil, h.pose, B, hB, 1/B, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop B] with s hs
    rw [show -(1/B)*s = -s/B by ring]
    exact h.bound s hs
  · rintro ⟨ha, ht, hy, C, _, γ, hγ, h⟩
    obtain ⟨s₀, h₀⟩ := eventually_atTop.mp h
    obtain ⟨B, hB⟩ := standardize_tracking ha s₀ C hγ
    exact ⟨B, hB f a le_rfl ht hy (fun s hs _ ↦ h₀ s hs)⟩

end

/-! ## Ancient flows in physical and scale coordinates

Agreement at any slice implies agreement everywhere. Thus the scale
evolution `F` acts for all time on the set of ancient states.
-/

open FlowTheory

variable {v w : ℝ → E} {s t r : ℝ}

section
theorem IsAncient.lives (hv : IsAncient v) (ht : t < 0) :
    ((-t : ℝ) : EReal) ≤ life (v t) := by
  have e : Tendsto (fun x : ℝ ↦ x-t) (𝓝[<] 0) (𝓝 (-t)) := by
    simpa using ((show Tendsto (fun x : ℝ ↦ x) (𝓝[<] 0) (𝓝 0) from
      tendsto_id'.mpr nhdsWithin_le_nhds).sub_const t)
  apply le_of_tendsto (EReal.tendsto_coe.mpr e)
  filter_upwards [Ico_mem_nhdsLT ht] with x hx
  exact (hv.evolves hx.1 hx.2).1.le

variable [FlowTheory]

theorem isAncient_iff :
    IsAncient v ↔ ContinuousOn v (Iio 0) ∧
      ∀ s t, s ≤ t → t < 0 → Solves (v s) (t-s) (fun h ↦ v (s+h)) := by
  constructor
  · intro hv
    refine ⟨hv.continuousOn, fun s t h ht ↦
      (solves (hv.evolves h ht).1).congr fun h hh ↦ ?_⟩
    have e := (hv.evolves (le_add_of_nonneg_right hh.1)
      ((le_sub_iff_add_le'.mp hh.2).trans_lt ht)).2
    simpa using e.symm
  · rintro ⟨hc, hv⟩
    refine ⟨hc, fun s t h ht ↦ ?_⟩
    obtain ⟨hl, e⟩ := maximal (hv s t h ht)
    exact ⟨hl, by simpa using (e (right_mem_Icc.mpr (sub_nonneg.mpr h))).symm⟩

theorem IsAncient.goodRep (hv : IsAncient v) (ht : t < 0) : GoodRep (v t) := by
  obtain ⟨s,h⟩ := exists_lt t
  obtain ⟨hl,e⟩ := hv.evolves h.le ht
  rw [← e]
  exact bcf_ae (sub_pos.mpr h) hl

theorem IsAncient.unique (hv : IsAncient v) (hw : IsAncient w) (ht : t < 0)
    (he : v t = w t) : EqOn v w (Iio 0) := by
  intro s hs
  rcases le_total s t with h | h
  · obtain ⟨a, b⟩ := hv.evolves h ht
    obtain ⟨c, d⟩ := hw.evolves h ht
    exact backward_unique a c (b.trans (he.trans d.symm))
  · rw [← (hv.evolves h hs).2, ← (hw.evolves h hs).2, he]

theorem ancient_zero : IsAncient (fun _ ↦ 0) :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ ⟨by rw [life_zero]; exact EReal.coe_lt_top _, S_zero_data _⟩⟩

theorem IsAncient.rotated (hv : IsAncient v) (g : O3) :
    IsAncient (fun t ↦ rotate g (v t)) where
  continuousOn := (rotate g).continuous.comp_continuousOn hv.continuousOn
  evolves _ _ h ht := by
    rw [S_rotate, life_rotate, (hv.evolves h ht).2]
    exact ⟨(hv.evolves h ht).1, rfl⟩

theorem IsAncient.dilated (hv : IsAncient v) (hr : 0 < r) :
    IsAncient (fun t ↦ dilate r (v (r^2 * t))) where
  continuousOn := (dilate r).continuous.comp_continuousOn
    (hv.continuousOn.comp (by fun_prop)
      fun _ ht ↦ mul_neg_of_pos_of_neg (pow_pos hr 2) ht)
  evolves _ _ h ht := by
    obtain ⟨hl, he⟩ := hv.evolves (mul_le_mul_of_nonneg_left h (sq_nonneg r))
      (mul_neg_of_pos_of_neg (by positivity) ht)
    rw [lt_life_dilate hr, S_dilate hr, mul_sub, he]
    exact ⟨hl, rfl⟩

end

theorem scaleTime_neg (s : ℝ) : -(exp (-s)^2/2) < 0 :=
  neg_lt_zero.mpr (by positivity)

theorem state_congr (h : EqOn v w (Iio 0)) (s : ℝ) : state v s = state w s := by
  rw [state, state, h (scaleTime_neg s)]

variable [SpaceTheory]

theorem state_zero (v : ℝ → E) : state v 0 = v (-(1/2)) := by simp [state]

theorem state_rotate (g : O3) (v : ℝ → E) (s : ℝ) :
    state (fun t ↦ rotate g (v t)) s = rotate g (state v s) :=
  (rotate_dilate _ _ _).symm

theorem state_shift (a : ℝ) (v : ℝ → E) (s : ℝ) :
    state (fun t ↦ dilate (exp (-a)) (v (exp (-a)^2 * t))) s = state v (a+s) := by
  unfold state
  rw [dilate_dilate, neg_add, Real.exp_add, mul_comm (exp (-s))]
  ring_nf

theorem IsAncient.continuous_state (hv : IsAncient v) : Continuous (state v) := by
  have h := continuous_dilate.comp ((Real.continuous_exp.comp continuous_neg).prodMk
    (hv.continuousOn.comp_continuous (by fun_prop) scaleTime_neg))
  exact h

variable [FlowTheory]

theorem IsAncient.eq_of_state_eq (hv : IsAncient v) (hw : IsAncient w)
    (he : state v s = state w s) : EqOn v w (Iio 0) :=
  hv.unique hw (scaleTime_neg s)
    ((dilate_bijective (Real.exp_pos _).ne').1 he)

omit [FlowTheory] [SpaceTheory] in
theorem IsAncient.past_spec (hv : IsAncient v) :
    IsAncient (past (state v 0)) ∧ state (past (state v 0)) 0 = state v 0 :=
  Classical.epsilon_spec (p := fun w ↦ IsAncient w ∧ state w 0 = state v 0) ⟨v, hv, rfl⟩

theorem IsAncient.past_eq (hv : IsAncient v) :
    EqOn (past (state v 0)) v (Iio 0) :=
  hv.past_spec.1.eq_of_state_eq hv hv.past_spec.2

theorem IsAncient.F_state_zero (hv : IsAncient v) (s : ℝ) :
    F s (state v 0) = state v s := by
  by_cases h : 0 ≤ s
  · rw [F_of_nonneg h, state_zero, state]
    have hle : -(1/2 : ℝ) ≤ -(exp (-s)^2/2) :=
      neg_le_neg (sub_nonneg.mp (elapsed_nonneg.mpr h))
    rw [show elapsed s = -(exp (-s)^2/2) - -(1/2) by unfold elapsed; ring,
      (hv.evolves hle (scaleTime_neg s)).2]
  rw [F, ite_eq_right h]
  exact state_congr hv.past_eq _

theorem IsAncient.F_state (hv : IsAncient v) (s h : ℝ) :
    F h (state v s) = state v (s+h) := by
  have := (hv.dilated (Real.exp_pos (-s))).F_state_zero h
  simpa only [state_shift, add_zero] using this

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
