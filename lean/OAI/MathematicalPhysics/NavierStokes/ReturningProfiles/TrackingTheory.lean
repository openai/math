module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.RecognitionTheory

open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates


/-! # Tracking and uniqueness of settings -/

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology
open Real (exp log sqrt)

/-! ## Ancient slices with settings -/

section

open FlowTheory

variable [SpaceTheory] [FlowTheory]
variable {y : E} {t T r : ℝ}

theorem IsReturning.past_rotate (hy : IsReturning y) (Q : O3) (ht : t < 0) :
    past (rotate Q y) t = rotate Q (past y t) := by
  have he := hy.ancient.rotated Q
  have := he.past_eq ht
  rwa [state_rotate, hy.state_zero] at this

theorem IsReturning.past_scale (hy : IsReturning y) (hr : 0 < r) (ht : t < 0) :
    past (F (-log r) y) t = dilate r (past y (r^2 * t)) := by
  have := (hy.ancient.dilated (Real.exp_pos (- -log r))).past_eq ht
  rwa [hy.shift_past, neg_neg, Real.exp_log hr] at this

theorem slice_formula (hy : IsReturning y) (hT : 0 < T) (z : R3) :
    slice (T,z,y) =
      translate (-z) (dilate (sqrt (2*T))⁻¹ (F (-log (sqrt (2*T))) y)) := by
  have hr : 0 < sqrt (2*T) := by positivity
  rw [hy.F_eq, state, neg_neg, Real.exp_log hr, dilate_inv_dilate hr.ne',
    Real.sq_sqrt (by positivity), mul_div_cancel_left₀ T (by norm_num)]
  rfl

omit [FlowTheory] in
theorem slice_centered (hy : IsReturning y) :
    slice (1/2,0,y) = y := by
  simp only [slice, neg_zero, translate_zero, hy.slice_zero]

theorem rotate_slice (hy : IsReturning y) (hT : 0 < T) (z : R3) (Q : O3) :
    rotate Q (slice (T,z,y)) = slice (T,Q z,rotate Q y) := by
  simp only [slice, rotate_translate, map_neg, hy.past_rotate Q (neg_neg_of_pos hT)]

omit [FlowTheory] in
theorem translate_slice (T) (z : R3) (y) (w : R3) :
    translate w (slice (T,z,y)) = slice (T,z-w,y) := by
  simp only [slice, translate_translate, neg_sub, ← sub_eq_add_neg]

theorem dilate_slice (hy : IsReturning y) (hT : 0 < T) (z : R3) (hr : 0 < r) :
    dilate r (slice (T,z,y)) = slice (T/r^2, r⁻¹ • z, F (-log r) y) := by
  simp only [slice]
  rw [hy.past_scale hr (by exact neg_neg_of_pos (by positivity)),
    translate_dilate, show r^2 * -(T/r^2) = -T by field_simp,
    smul_neg, smul_inv_smul₀ hr.ne']

omit [SpaceTheory] in
theorem slice_life_le (hy : IsReturning y) (hT : 0 < T) (z : R3) :
    (T : EReal) ≤ life (slice (T,z,y)) := by
  simpa only [slice, life_translate, neg_neg] using hy.ancient.lives (neg_neg_of_pos hT)

omit [SpaceTheory] in
theorem S_slice (hy : IsReturning y) (ht : 0 ≤ t) (ht' : t < T) (z : R3) :
    S t (slice (T,z,y)) = slice (T-t,z,y) := by
  have h₁ : -T ≤ -(T-t) := by linarith
  simp only [slice, S_translate]
  rw [← (hy.ancient.evolves h₁ (by linarith)).2, show -(T-t) - -T = t by ring]

theorem zoom_slice (hy : IsReturning y) {s} (hs : 0 ≤ T - exp (-s)^2/2) (z : R3) :
    zoom s (slice (T,z,y)) T z = F s y := by
  rw [zoom, S_slice hy hs (zoomTime_lt ..), sub_sub_cancel, hy.F_eq]
  simp [slice, state]

theorem ProfileClass.continuousOn_slice (P : ProfileClass) :
    ContinuousOn slice P.settings := by
  let r (a : Settings) := sqrt (2*a.1)
  have cr : ContinuousOn r P.settings := by unfold r; fun_prop
  have hne (a) (ha : a ∈ P.settings) : r a ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos zero_lt_two ha.1)).ne'
  have c : ContinuousOn (fun a ↦ F (-log (r a)) a.2.2) P.settings :=
    P.continuousOn_F.comp
      ((cr.log hne).neg.prodMk continuousOn_snd.snd) fun _ ha ↦ ⟨trivial, ha.2.2⟩
  have c' : ContinuousOn
      (fun a ↦ translate (-a.2.1) (dilate (r a)⁻¹ (F (-log (r a)) a.2.2))) P.settings := by
    fun_prop (disch := exact hne)
  exact c'.congr fun a ha ↦ slice_formula (P.returning ha.2.2) ha.1 _

end

/-! ## Tracking triples under changes of frame -/

section

open FlowTheory

variable [SpaceTheory] [FlowTheory] {f : E} {a : Settings} {B r t : ℝ} {z : R3}

theorem ProfileClass.undo_mem (P : ProfileClass) (ht : 0 ≤ t) (hr : 0 < r)
    (ha : a ∈ P.settings) : undo t z r a ∈ P.settings :=
  ⟨add_pos_of_nonneg_of_pos ht (mul_pos (pow_pos hr _) ha.1), trivial, P.F_mem ha.2.2 _⟩

omit [SpaceTheory] [FlowTheory] in
theorem time_undo (a : Settings) (t z) (hr : 0 < r) (s) :
    (undo t z r a).1 - exp (-s)^2/2 =
      t + r^2 * (a.1 - exp (-(s + log r))^2/2) := by
  simp only [undo]
  rw [neg_add, Real.exp_add, Real.exp_neg (log r), Real.exp_log hr]
  field_simp; ring

theorem zoom_undo (f : E) (ht : 0 ≤ t) (z : R3) (hr : 0 < r) {s : ℝ}
    (hs : 0 ≤ a.1 - exp (-(s + log r))^2/2) :
    zoom s f (undo t z r a).1 (undo t z r a).2.1 =
      zoom (s + log r) (restart t z r f) a.1 a.2.1 := by
  rw [zoom, zoom, time_undo _ _ _ hr, S_add f ht (mul_nonneg (sq_nonneg _) hs),
    restart, S_dilate hr, S_translate, translate_dilate, translate_translate,
    add_comm (r • a.2.1), dilate_dilate]
  have e : exp (-(s + log r)) * r = exp (-s) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (log r), Real.exp_log hr, inv_mul_cancel_right₀ hr.ne']
  rw [e]; rfl

theorem F_undo (ha : IsReturning a.2.2) (t z r s) :
    F s (undo t z r a).2.2 = F (s + log r) a.2.2 := by
  rw [add_comm, ha.F_add]; rfl

omit [SpaceTheory] [FlowTheory] in
private theorem shift {s h B : ℝ} (hb : 0 < B) (hs : 2 * (B + |h|) ≤ s) :
    B ≤ s+h ∧ B * exp (-(s+h)/B) ≤ 2 * (B + |h|) * exp (-s / (2 * (B + |h|))) := by
  have h₁ := abs_nonneg h
  have h₂ := neg_le_abs h
  have e : s/2 ≤ s+h := by linarith
  refine ⟨by linarith, mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (by positivity)⟩
  have : 0 < s := by linarith
  rw [neg_div, neg_div, neg_le_neg_iff, ← div_div]
  gcongr <;> linarith

theorem TracksWith.of_restart (ht : 0 ≤ t) (hl : (t : EReal) < life f) (hr : 0 < r)
    (h : TracksWith B (restart t z r f) a) :
    TracksWith (2 * (B + |log r|)) f (undo t z r a) := by
  have hb := zero_lt_one.trans_le h.one_le
  refine ⟨by linarith [h.one_le, abs_nonneg (log r)], ?_, ?_, h.pose.shift _, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos ht (mul_pos (pow_pos hr _) h.pos)
  · exact (le_life_restart ht hl z hr).mp h.existsUntil
  · intro s hs
    rw [time_undo _ _ _ hr]
    exact add_nonneg ht (mul_nonneg (sq_nonneg _) (h.starts _ (shift hb hs).1))
  · intro s hs
    obtain ⟨hs', he⟩ := shift hb hs
    rw [zoom_undo f ht z hr (h.starts _ hs'), F_undo h.pose]
    exact (h.bound _ hs').trans he

theorem Tracks.of_restart (ht : 0 ≤ t) (hl : (t : EReal) < life f) (hr : 0 < r)
    (h : Tracks (restart t z r f) a) :
    Tracks f (undo t z r a) := by
  obtain ⟨B, h⟩ := h
  exact (h.of_restart ht hl hr).tracks

theorem tracks_restart_iff (ht : 0 ≤ t) (hl : (t : EReal) < life f) (hr : 0 < r)
    (ha : 0 < a.1) (hy : IsReturning a.2.2) :
    Tracks (restart t z r f) a ↔ Tracks f (undo t z r a) := by
  refine ⟨Tracks.of_restart ht hl hr, ?_⟩
  rintro ⟨B, h⟩
  have hb := zero_lt_one.trans_le h.one_le
  let D := 2 * (B + |-log r|)
  have hD : 0 < D := by unfold D; positivity
  rw [tracks_iff]
  refine ⟨ha, (le_life_restart ht hl z hr).mpr h.existsUntil, hy,
    D, hD, 1/D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_zoomTime a.1).eventually_const_le ha] with s hs hs'
  obtain ⟨hs, he⟩ := shift hb hs
  have hz := h.bound _ hs
  rw [zoom_undo f ht z hr, F_undo hy, neg_add_cancel_right] at hz
  · rw [show -(1/D)*s = -s/D by ring]
    exact hz.trans he
  · rwa [neg_add_cancel_right]

theorem Tracks.after_restart (h : Tracks f a) (ht : 0 ≤ t) (ht' : t < a.1)
    (z : R3) (hr : 0 < r) :
    Tracks (restart t z r f)
      ((a.1 - t) / r^2, r⁻¹ • (a.2.1 - z), F (-log r) a.2.2) := by
  have hl : (t : EReal) < life f :=
    (EReal.coe_lt_coe ht').trans_le h.existsUntil
  refine (tracks_restart_iff ht hl hr
    (div_pos (sub_pos.mpr ht') (by positivity)) (h.pose.shift _)).mpr ?_
  simp only [undo, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne'), add_sub_cancel,
    smul_inv_smul₀ hr.ne', h.pose.F_F_neg]
  exact h

/-! ### Ancient slices track -/

theorem tracks_slice (ha : 0 < a.1) (hy : IsReturning a.2.2) :
    Tracks (slice a) a := by
  rcases a with ⟨T, z, y⟩
  change 0 < T at ha
  change IsReturning y at hy
  rw [tracks_iff]
  refine ⟨ha, slice_life_le hy ha z, hy, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
  filter_upwards [(tendsto_zoomTime T).eventually_const_le ha] with s hs
  simp [zoom_slice hy hs, (Real.exp_pos _).le]

theorem IsReturning.tracks {y} (hy : IsReturning y) : Tracks y (1/2, 0, y) := by
  simpa only [slice_centered hy] using tracks_slice (a := (1/2,0,y)) (by norm_num) hy

end

/-!
## Profiles and tracking: API and uniqueness results

`Tracks` identifies the actual singularity via Proposition 7.2. The
evolving poses separate uniformly for different classes; within a class
the shifted distance cannot go to zero unless the poses are identical
(by compactness for the invariant metric). Thus settings are unique.
-/

variable [SpaceTheory] [FlowTheory] {f : E} {a b : Settings}

/-- Two different poses stay uniformly separated. -/
theorem pose_separation {x y : E} (hx : IsReturning x) (hy : IsReturning y) (h : x ≠ y) :
    ∃ ε > 0, ∀ s, ε ≤ dist (F s x) (F s y) := by
  have ax := hx.profile.F_mem hx.mem_profile
  have ay := hy.profile.F_mem hy.mem_profile
  by_cases hp : hx.profile = hy.profile
  · rw [hp] at ax
    obtain ⟨ε, he, hε⟩ := hy.profile.small_poseDist (dist_pos.mpr h)
    refine ⟨ε, he, fun s ↦ le_of_not_gt fun h ↦ ?_⟩
    have := hε _ (ax s) _ (ay s) h
    rw [poseDist_F hx hy] at this
    exact this.not_ge (dist_le_poseDist hx hy)
  · obtain ⟨⟨u,v⟩, ⟨hu,hv⟩, hmin⟩ :=
      (hx.profile.compact.prod hy.profile.compact).exists_isMinOn
        (hx.profile.nonempty.prod hy.profile.nonempty)
        (continuous_fst.dist continuous_snd).continuousOn
    refine ⟨dist u v, dist_pos.mpr ?_, fun s ↦ @hmin (F s x, F s y) ⟨ax s, ay s⟩⟩
    rintro rfl
    exact hp (hx.profile.eq_of_mem hu hv)

variable [RecognitionTheory]

/-- Identification: actual lifespan, singularity, uniqueness of site. -/
theorem Tracks.recognize (h : Tracks f a) :
    life f = a.1 ∧
    ∀ x, SingularSite a.1 x (fun t ↦ (S t f).bcf) ↔ x = a.2.1 :=
  RecognitionTheory.recognize h.pose.profile h.pos h.existsUntil
    (squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun s ↦ Metric.infDist_le_dist_of_mem (h.pose.profile.F_mem h.pose.mem_profile s))
      h.tendsto)

/-- Uniqueness of all the settings. -/
theorem Tracks.unique (ha : Tracks f a) (hb : Tracks f b) : a = b := by
  obtain ⟨hta,hza⟩ := ha.recognize
  obtain ⟨htb,hzb⟩ := hb.recognize
  have ht := EReal.coe_injective (hta.symm.trans htb)
  rw [ht] at hza
  have hz := (hzb _).mp ((hza _).mpr rfl)
  refine Prod.ext ht (Prod.ext hz ?_)
  by_contra h
  obtain ⟨ε, he, hε⟩ := pose_separation ha.pose hb.pose h
  have := ha.tendsto.add hb.tendsto
  rw [ht, hz, add_zero] at this
  apply he.not_ge
  refine ge_of_tendsto' this fun s ↦ (hε s).trans ?_
  rw [dist_comm _ (F s a.2.2)]
  apply dist_triangle

theorem Tracks.settingsMap_eq (h : Tracks f a) : settingsMap f = a :=
  Tracks.unique (Classical.epsilon_spec (p := Tracks f) ⟨a,h⟩) h

namespace ProfileClass
variable (P : ProfileClass)

theorem settingsMap_mem (hf : f ∈ P.basinE) : settingsMap f ∈ P.settings := by
  obtain ⟨_, ha, h⟩ := hf
  rwa [h.settingsMap_eq]

omit [RecognitionTheory] [SpaceTheory] [FlowTheory] in
theorem tracks (hf : f ∈ P.basinE) : Tracks f (settingsMap f) := by
  obtain ⟨_, -, h⟩ := hf
  exact Classical.epsilon_spec (p := Tracks f) ⟨_,h⟩

theorem disjoint_basinE {P' : ProfileClass} (h : P ≠ P') : Disjoint P.basinE P'.basinE :=
  disjoint_left.mpr fun _ hf hf' ↦
    h (P.eq_of_mem (P.settingsMap_mem hf).2.2 (P'.settingsMap_mem hf').2.2)

theorem disjoint_basin {P' : ProfileClass} (h : P ≠ P') : Disjoint P.basin P'.basin :=
  disjoint_left.mpr fun _ hf hf' ↦ disjoint_left.mp (P.disjoint_basinE h) hf hf'

/-- Uniform terminal envelope for tracking. -/
theorem envelope {B : ℝ} (hb : 0 < B) :
    ∃ C > 0, ∃ τ > 0, ∀ (f : E) (a : Settings), a ∈ P.settings → TracksWith B f a →
      τ < a.1 ∧ ∀ t ∈ Ioo (a.1 - τ) a.1, ∀ x, ‖(S t f).bcf x‖ ≤
        C * (1 + 1 / (sqrt (a.1 - t) + ‖x - a.2.1‖)) := by
  have hm : 0 < exp (-B)^2 / 2 := by positivity
  obtain ⟨ε, he, h⟩ := RecognitionTheory.envelope P hm
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp ((tendsto_decay (C := B) hb).eventually_le_const he)
  obtain ⟨C, hC, τ, hτ, h⟩ := h (max B s₀)
  refine ⟨C, hC, τ, hτ.1, fun f a ha hf ↦ ?_⟩
  have hl := sub_nonneg.mp (hf.starts _ le_rfl)
  refine ⟨hτ.2.trans_le hl, h hl hf.existsUntil (fun s hs ↦ ?_)⟩
  obtain ⟨hs,hs'⟩ := max_le_iff.mp hs
  exact (Metric.infDist_le_dist_of_mem (P.F_mem ha.2.2 s)).trans ((hf.bound s hs).trans (hs₀ s hs'))

end ProfileClass

/-! ### Tracking for H launches as in the introduction -/

open _root_.MeasureTheory

theorem tracks_incl_iff {f : H} {T : ℝ} (ht : 0 < T) {z : R3} {y : E} (hy : IsReturning y) :
    Tracks (incl f) (T, z, y) ↔
      SobolevSolution.lifespan 1 1 f.val = T ∧
      (∀ w, SingularSite T w (fun t ↦ SobolevSolution.solution 1 1 f.val t) ↔ w = z) ∧
      ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ s in atTop,
        let r := exp (-s)
        eLpNorm (fun x ↦
            r • SobolevSolution.solution 1 1 f.val (T-r^2/2) (z + r • x) - (F s y).bcf x)
          4 volume ≤ ENNReal.ofReal (C * exp (-γ*s)) := by
  rw [← FlowTheory.life_incl]
  apply (and_iff_right_of_imp fun h ↦ (Tracks.recognize h).1).symm.trans
  refine and_congr_right fun hL ↦ ?_
  have hlt (t : ℝ) (h : t < T) : t < SobolevSolution.lifespan 1 1 f.val := by
    rw [← FlowTheory.life_incl, hL]
    exact EReal.coe_lt_coe h
  have he : EqOn (fun t ↦ ((S t (incl f)).bcf : R3 → R3))
      (fun t ↦ SobolevSolution.solution 1 1 f.val t) (Ioo 0 T) :=
    fun t ht' ↦ funext (FlowTheory.bcf_incl ht'.1.le (hlt t ht'.2))
  apply (and_iff_right_of_imp fun h ↦ (Tracks.recognize h).2).symm.trans
  refine and_congr (forall_congr' fun w ↦
    iff_congr ⟨(·.congr he), (·.congr he.symm)⟩ Iff.rfl) ?_
  rw [tracks_iff]
  simp only [ht, hL, le_refl, hy, true_and]
  refine exists_congr fun C ↦ and_congr_right fun hC ↦
    exists_congr fun γ ↦ and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [(tendsto_zoomTime T).eventually_const_le ht] with s hs
  obtain ⟨g,hg,h⟩ := FlowTheory.S_incl hs (hlt _ (zoomTime_lt ..))
  rw [zoom, h, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.exp_pos _).le),
    ← edist_dist]
  rw [← hg]
  apply iff_of_eq
  congr 1
  refine (Lp.edist_def (dilate _ (translate _ (incl g))).val (F s y).val).trans (eLpNorm_congr_ae ?_)
  filter_upwards [dilate_rep (exp (-s)) (translate_rep z (SpaceTheory.incl_ae g)),
    (hy.shift s).goodRep.ae] with x hx hy'
  rw [Pi.sub_apply, hx, hy', add_comm _ z]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
