module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.RiseLift

/-!
# Incident PEC solve

Propagate the incident field as in ADh4 via constraint-free evolution
with a compensating source. We solve on a fixed region of tags
(`field`) including a fixed collar at negative depths, before recovering
constraints up to the thin spacelike guard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rise

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith
open Set Filter Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Sweep Cartan

section
open Ultra.Extensions
open scoped DecArith
open Lift

section
variable (L : Plan)

def gap (t : V 4) := t 0 - L.b (depth t)

/-- Gently sloping floor. It stays at X<0. -/
def floor (t : V 4) :=
  gap L t / (16 * L.D) - depth t - 1/8

def cut (t : V 4) := t 0 - (L.a + 4) - depth t

/-- Trial test region. -/
def band : Set (V 4) :=
  {t | t ∈ rect (L.b (-1)) (L.a + L.D) (-1/4) 0.46 ∧ t 0 ≤ L.upper 80 t}

/-- Incident solve region. -/
def field : Set (V 4) :=
  {t | ((0 ≤ gap L t ∧ floor L t ≤ 0) ∧ depth t ≤ 0.46) ∧ t 0 ≤ L.upper 72 t}

def early : Set (V 4) :=
  {t ∈ field L | cut L t ≤ 0}

lemma continuous_gap : Continuous (gap L) :=
  (continuous_apply 0).sub (L.continuous_b.comp continuous_depth)

lemma continuous_floor : Continuous (floor L) :=
  (((continuous_gap L).div_const _).sub continuous_depth).sub continuous_const

lemma continuous_cut : Continuous (cut L) :=
  ((continuous_apply _).sub continuous_const).sub continuous_depth

variable {L} {t : V 4}

lemma pos_band (h : t ∈ band L) : 0 < radius t := by
  rw [← one_add_depth]; rarith [h.1.2.1]

lemma early_time (h : t ∈ early L) : t 0 ≤ L.a + 5 := by
  obtain ⟨h, hc⟩ := h
  unfold cut at hc
  darith [hc, h.1.2]

lemma cd_gap {n : ℕ∞ω} (ht : 0 < radius t) : ContDiffAt ℝ n (gap L) t :=
  cd_zero.contDiffAt.sub (contDiffAt_const.add (contDiffAt_const.mul (cd_depth ht)))

variable {l : ℕ} (ho : L.Ok l)
include ho

lemma compact_band : IsCompact (band L) := by
  refine compact_rect.of_isClosed_subset (ho.closed_upper compact_rect.isClosed ?_)
    (fun _ ht => ht.1)
  intro t ht
  rw [← one_add_depth]; rarith [ht.2.1]

lemma ledge_pos (ht : t ∈ band L) (hu : L.a + 2 ≤ t 0) (hg : |gap L t| ≤ 1) :
    0 < depth t ∧ t ∈ L.ledge := by
  have hp : 0 < depth t := by
    apply ho.mono_b.lt_iff_lt.mp
    unfold gap at hg
    unfold Plan.a at hu
    rw [show L.b 0 = L.b₀ by simp [Plan.b]]
    rarith [(abs_le.mp hg).2, hu]
  exact ⟨hp, ⟨hp.le, ht.1.2.2⟩, hg, ht.2⟩

lemma lower (h : 0 ≤ gap L t ∧ floor L t ≤ 0) : -(1/8) ≤ depth t := by
  obtain ⟨hg, hf⟩ := h
  unfold floor at hf
  rarith [div_nonneg hg (show 0 ≤ 16 * L.D by rarith [ho.length]), hf]

lemma pos_field (h : t ∈ field L) : 0 < radius t := by
  rw [← one_add_depth]; rarith [lower ho h.1.1]

lemma shallow (h : t ∈ field L) : depth t < 0.46 := by
  rcases lt_or_ge (depth t) 0 with h' | h'
  · darith [h']
  exact (ho.first_bounds h' (by darith [h.1.2])
    ((sub_nonneg.mp h.1.1.1).trans (by rarith)) h.2 (by rarith)).shallow.trans (by darith)

lemma band_mem (h : t ∈ field L) : ∀ᶠ y in 𝓝 t, y ∈ band L := by
  have hp := pos_field ho h
  have hlo := lower ho h.1.1
  have hd := shallow ho h
  have h₁ := ho.mono_b (show -1 < depth t by rarith [hlo]) |>.trans_le (sub_nonneg.mp h.1.1.1)
  have h₂ : t 0 < L.a + L.D := (h.2.trans_lt
    ((ho.upper_high (by darith [hd]) (show _ ≤ 100 by rarith)).trans
      (ho.high_end (rad_angle hp) le_rfl))).trans (by rarith)
  filter_upwards [(continuous_apply 0).continuousAt.eventually (Icc_mem_nhds h₁ h₂),
    continuous_depth.continuousAt.eventually (Icc_mem_nhds (by rarith [hlo] : -1/4 < depth t) hd),
    (continuous_apply 0).continuousAt.eventually_lt (ho.cd_upper hp).continuousAt
      (h.2.trans_lt (ho.upper_lt (by rarith : (72:ℝ) < 80)))]
    with _ h₁ h₂ h₃ using ⟨⟨h₁, h₂⟩, h₃.le⟩

lemma mem_early (h : t ∈ field L) (he : t 0 ≤ L.a + 3) : t ∈ early L :=
  ⟨h, by unfold cut; rarith [he, lower ho h.1.1]⟩

lemma top_linear {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (ht : 0 < radius t) {f : V 4 → ℝ} (cd : ContDiffAt ℝ 1 f t)
    (diff : ∀ a b, fderiv ℝ f t (tx a (b • angle t)) = p * a - r * b) :
    Patch.TopAt L.first t f := by
  have e : 2 * L.first.t - L.first.C⁻¹ = 0 := by
    change 2 * (2*L.C)⁻¹ - L.C⁻¹ = 0
    rw [mul_inv, mul_inv_cancel_left₀ (by rarith : (2:ℝ) ≠ 0), sub_self]
  have hc : 0 < L.first.C := ho.C_pos
  apply Patch.top_at ht cd diff
  · rarith [hr * inv_pos.mpr hc]
  · rw [e]; rarith [hp * hc]

lemma top_cut (ht : 0 < radius t) : Patch.TopAt L.first t (cut L) := by
  apply top_linear ho zero_lt_one zero_lt_one ht
    ((cd_zero.contDiffAt.sub contDiffAt_const).sub (cd_depth ht))
  intro a b
  have hu := (cd_zero.contDiffAt (x := t)).differentiableAt one_ne_zero
  rw [fderiv_fun_sub (hu.sub_const _) ((cd_depth ht).differentiableAt one_ne_zero),
    fderiv_sub_const, sub_apply, Patch.fderiv_depth_tx ht,
    fderiv_zero_slot, tx_zero, one_mul, one_mul]

lemma top_floor (ht : 0 < radius t) : Patch.TopAt L.first t (floor L) := by
  have h : 0 < (16 * L.D)⁻¹ := inv_pos.mpr (by rarith [ho.length])
  apply top_linear ho h (r := 1 + 2 * L.C^2 * (16 * L.D)⁻¹)
    (by rarith [sq_nonneg L.C * h]) ht
    ((((cd_gap ht).div_const _).sub (cd_depth ht)).sub contDiffAt_const)
  intro a b
  have hu := (cd_zero.contDiffAt (x := t)).differentiableAt one_ne_zero
  have hd := (cd_depth ht).differentiableAt one_ne_zero
  have hg := (cd_gap (L := L) ht).differentiableAt one_ne_zero
  simp only [div_eq_inv_mul]
  rw [fderiv_sub_const, fderiv_fun_sub (hg.const_mul _) hd,
    sub_apply, fderiv_const_mul hg]
  unfold gap Plan.b
  rw [fderiv_fun_sub hu ((hd.const_mul _).const_add _),
    fderiv_const_add, fderiv_const_mul hd, smul_apply,
    sub_apply, smul_apply,
    Patch.fderiv_depth_tx ht, fderiv_zero_slot, tx_zero, smul_eq_mul, smul_eq_mul]
  rarith

lemma top_cap (ht : 0 < radius t) : Patch.TopAt L.first t (L.cap 72) :=
  let h := (ho.steep_cap 72 ht).axial ht
  ⟨(ho.cd_cap ht).of_le (by decide), h.1, h.2⟩

lemma basin : Patch.Basin false L.first (field L) where
  ne := ho.C_pos.ne'
  compact := by
    refine (compact_band ho).of_isClosed_subset (ho.closed_upper ?_ ?_)
      (fun _ ht => (band_mem ho ht).self_of_nhds)
    · exact ((isClosed_le continuous_const (continuous_gap L)).inter
        (isClosed_le (continuous_floor L) continuous_const)).inter
          (isClosed_le continuous_depth continuous_const)
    · intro t ht
      rw [← one_add_depth]; rarith [lower ho ht.1]
  positive _ := pos_field ho
  sub _ _ h := by cases h
  time _ h := ho.first_nonneg.mpr (sub_nonneg.mp h.1.1.1)
  tops t h := by
    refine ⟨{floor L, L.cap 72}, toFinite _, ?_, ?_⟩
    · rintro _ (rfl|rfl)
      · exact top_floor ho (pos_field ho h)
      · exact top_cap ho (pos_field ho h)
    · filter_upwards [continuous_depth.continuousAt.eventually (ge_mem_nhds (shallow ho h))]
        with y hd _ hy
      rw [ho.first_nonneg] at hy
      simp [field, gap, hy, hd, Plan.cap]

lemma basin_early : Patch.Basin false L.first (early L) where
  ne := ho.C_pos.ne'
  compact := (basin ho).compact.inter_right (isClosed_le (continuous_cut L) continuous_const)
  positive _ h := pos_field ho h.1
  sub _ _ h := by cases h
  time _ h := (basin ho).time _ h.1
  tops t h := by
    obtain ⟨F, hf, hc, he⟩ := (basin ho).tops _ h.1
    refine ⟨insert (cut L) F, hf.insert _, ?_, ?_⟩
    · rintro _ (rfl | hf)
      · exact top_cut ho (pos_field ho h.1)
      · exact hc _ hf
    · filter_upwards [he] with y he hy ht
      simp [early, he hy ht, and_comm]

end

section
variable [Request] [Design] [Scene] [Sparse]
variable {L : Plan} {l : ℕ} (ho : L.Ok l)
include ho

lemma tiny : Patch.Tiny √eps :=
  ⟨.of_forall ho.reg_inc.ang, near_sq_eps⟩

lemma zone_band {t : Hy (V 4)} (h : Ev (t ∈ band L)) : ∃ t₀, Zone L t t₀ :=
  let ⟨_, ht, hn⟩ := (compact_band ho).exists_near h
  ⟨_, home ho hn (pos_band ht), ht.1.2.2.trans_lt (by darith)⟩

lemma zone_field {t : Hy (V 4)} (h : Ev (t ∈ field L)) : ∃ t₀, Zone L t t₀ :=
  zone_band ho (h.mono (fun h => (band_mem ho h).self_of_nhds))

end

open Real.smoothTransition
open Sweep.Gauge CEFE.Gauge

/-! ## Compensating source -/

def weight (x : ℝ) := Real.smoothTransition (100 * (1/4 - x^2))
def clip (x : ℝ) := weight x * x + (1 - weight x) * (1/4)

lemma cd_clip : ContDiff ℝ ∞ clip := by
  have h : ContDiff ℝ ∞ weight :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))
  exact (h.mul contDiff_id).add ((contDiff_const.sub h).mul contDiff_const)

lemma clip_mem (x : ℝ) : clip x ∈ Icc (-1/2) (1/2) := by
  rcases le_or_gt (1/4) (x^2) with h | h
  · rw [clip, weight, zero_of_nonpos (by rarith [h])]
    exact ⟨by rarith, by rarith⟩
  · have hw : 0 ≤ weight x := Real.smoothTransition.nonneg _
    have hw' : weight x ≤ 1 := Real.smoothTransition.le_one _
    have hp : -1/2 ≤ x := by rarith [h, sq_nonneg (x+1/2)]
    have hq : x ≤ 1/2 := by rarith [h, sq_nonneg (x-1/2)]
    unfold clip
    exact ⟨by rarith [hw * hp, hw'], by rarith [hw * hq, hw']⟩

lemma clip_pos {x : ℝ} (hx : 0 < x) : 0 < clip x := by
  have hw : 0 ≤ weight x := Real.smoothTransition.nonneg _
  have hw' : weight x ≤ 1 := Real.smoothTransition.le_one _
  unfold clip
  rcases hw.eq_or_lt with h | h
  · rarith [h, h * x]
  · rarith [h * hx, hw']

lemma clip_id {x : ℝ} (hp : -0.47 ≤ x) (hq : x ≤ 0.47) : clip x = x := by
  rw [clip, weight, one_of_one_le (by darith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)])]
  rarith

def adjust (y : V 4 × ℝ) := resetX (y.1, clip y.2)

lemma cd_adjust {y : V 4 × ℝ} (hp : 0 < radius y.1) : ContDiffAt ℝ ∞ adjust y :=
  (cd_resetX (x := (y.1, clip y.2)) hp).comp y (contDiffAt_fst.prodMk (cd_clip.contDiffAt.comp y contDiffAt_snd))

lemma depth_adjust {t : V 4} (hp : 0 < radius t) (x : ℝ) :
    depth (adjust (t, x)) = clip x :=
  depth_label (by rarith [(clip_mem x).1]) (rad_angle hp)

/-- PEC forcing term. At τ=X it supplies exactly the reference residual.
But it also knows to turn off whenever the scale τ is positive, so it
won't interfere with recovering *exact* CEFE. -/
def compensator (b : Boost) (g : V 4 → Kit) (x : V 4 × ℝ) :=
  error g (b.cast (adjust (b.tag x.1, x.2)))

structure Works (b : Boost) (g : V 4 → Kit) (x : V 4) : Prop where
  cd (τ : ℝ) : SmoothNear (compensator b g) (x, τ)
  positive (τ : ℝ) (hp : 0 < τ) : compensator b g (x, τ) = 0
  identity : compensator b g (x, b.Ω x) = error g x

lemma thread_one : Thread 1 0 := by
  refine ⟨timeFrame_one, ?_⟩
  have h := timeFrame_one.dt
  rw [Matrix.one_mulVec]
  rwa [inv_one, show (1 : Mat 4 4) 0 = CEFE.join 1 0 by funext i; fin_cases i <;> rfl] at h

lemma tube_space (x : V 4) : 𝓝[Drum.space.tube] x = 𝓝 x :=
  nhdsWithin_eq_nhds.mpr (Eventually.of_forall fun _ => trivial)

lemma thread_near {k : ℕ∞ω} {g : Hy (V 4 → Kit)} {x : Hy (V 4)}
    (hc : Ev (RegNear k g x)) (h : Near (𝓝 1) (cof (g x))) :
    Ev (∀ᶠ y in 𝓝 x, Thread (cof (g y)) 0) := by
  filter_upwards [hc, h.open isOpen_thread thread_one] with i hc h
  exact ((cd_cof (k := k)).continuous.continuousAt.comp
    hc.self_of_nhds.continuousAt).eventually (isOpen_thread.mem_nhds h)

section
open Ultra.NearJet.Extensions
variable [Request] [Design] [Scene] [Sparse]
variable {L : Plan} {l : ℕ} {B : Hy Rep} {g : Hy (V 4 → Kit)} {t : Hy (V 4)} {t₀ : V 4}
variable (ho : L.Ok l) (hg : Guide L B g)
include ho

lemma zone_reset (hn : Near (𝓝 t₀) t) (hp : 0 < radius t₀)
    {x : Hy ℝ} {x₀ : ℝ} (hx : Near (𝓝 x₀) x) (hb : x₀ ∈ Icc (-1/2) (1/2)) :
    Zone L (resetX (t, x)) (resetX (t₀, x₀)) := by
  have hd : depth (resetX (t₀, x₀)) = x₀ := depth_label (by rarith [hb.1]) (rad_angle hp)
  refine ⟨home ho ((hn.prodMk hx).map_nhds
    (cd_resetX (k := 0) (x := (t₀, x₀)) hp).continuousAt) ?_, by darith [hd, hb.2]⟩
  rw [← one_add_depth, hd]; rarith [hb.1]

include hg

lemma compensator_action (hn : Near (𝓝 t₀) t) (hp : 0 < radius t₀) (τ : Hy ℝ) :
    Ev (SmoothNear (compensator L.inc g) (L.inc.cast t, τ) ∧
      (0 < τ → compensator L.inc g (L.inc.cast t, τ) = 0)) := by
  obtain ⟨x₀, hb, hx⟩ := isCompact_Icc.exists_near (x := clip τ) (.of_forall (clip_mem _))
  have h : Zone L (adjust (t, τ)) _ := zone_reset ho hn hp hx hb
  have hk := hg.key h
  filter_upwards [(home ho hn hp).site, h.home.site, hk,
    thread_near (hk.mono (fun hk => hk.regular)) ((hg.trace h 0).eye)]
    with i h₁ h₂ hk hh
  have et : L.inc.tag (L.inc.cast t) = t := h₁.source.tag_cast
  constructor
  · have hs : SmoothNear (error g) (L.inc.cast (adjust (t, τ))) :=
      (hk.regular.and hh).mono fun _ hz => cd_residual hz.1.fst hz.1.snd hz.2.det
    have hb : SmoothNear (fun y => error g (L.inc.cast (adjust y))) (t, τ) :=
      (SmoothNear.comp (f := L.inc.cast) hs (h₂.eventually.mono fun _ h => h.cd_cast)).comp
        ((((continuous_radius.comp continuous_fst).continuousAt (x := (t, τ))).eventually
          (lt_mem_nhds h₁.source.pos)).mono fun _ => cd_adjust)
    have ht : SmoothNear L.inc.tag (L.inc.cast t) :=
      h₁.source.target.eventually.mono fun _ hx => L.first.cd_tag hx.pos
    unfold compensator
    have hh₁ : SmoothNear (fun y => L.inc.tag y.1) (L.inc.cast t, τ) :=
      ht.comp (f := Prod.fst) (x := (L.inc.cast t, τ)) (Eventually.of_forall fun _ => contDiffAt_fst)
    have hh₂ := hh₁.prodMk (g := Prod.snd) (Eventually.of_forall fun _ => contDiffAt_snd)
    have hh₃ : SmoothNear (fun y => error g (L.inc.cast (adjust y)))
        (L.inc.tag (L.inc.cast t), τ) := by rw [et]; exact hb
    have hh₄ := hh₃.comp (f := fun y => (L.inc.tag y.1, y.2)) (x := (L.inc.cast t, τ)) hh₂
    exact hh₄
  · intro hp
    rw [compensator, et]
    exact (hk.realizes.self_of_nhds (by rw [h₂.omega, depth_adjust h₁.source.pos]; exact clip_pos hp)).residual

lemma works (ht : Ev (t ∈ band L)) :
    Ev (∀ᶠ x in 𝓝 (L.inc.cast t), Works L.inc g x) := by
  obtain ⟨z, hb, hn⟩ := (compact_band ho).exists_near ht
  have hp := pos_band hb
  obtain ⟨s, hs, h⟩ := exists_set_of_near (l := 𝓝 z) (fun y => Works L.inc g (L.inc.cast y))
    (fun y hy => by
      have hw : Ev (∀ τ, SmoothNear (compensator L.inc g) (L.inc.cast y, τ) ∧
          (0 < τ → compensator L.inc g (L.inc.cast y, τ) = 0)) :=
        ev_forall.mpr (compensator_action ho hg hy hp)
      have hd : Ev (depth y ∈ Icc (-0.47) 0.47) :=
        hy.ev (continuous_depth.continuousAt.eventually (Icc_mem_nhds
          (by darith [hb.1.2.1]) (by darith [hb.1.2.2])))
      filter_upwards [hw, (home ho hy hp).site, hd] with i hw hy hd
      refine ⟨fun τ => (hw τ).1, fun τ => (hw τ).2, ?_⟩
      rw [compensator, show L.inc.tag (L.inc.cast y) = y from hy.source.tag_cast,
        hy.omega, adjust, clip_id hd.1 hd.2, resetX, label_depth])
  filter_upwards [h, (home ho hn hp).site, hn.ev (eventually_eventually_nhds.mpr hs)] with i h ht hs
  exact ht.cast_iff.mpr (hs.mono h)

lemma force_bound (k : ℕ) (ht : Ev (t ∈ band L)) {τ : Hy ℝ} (hτ : τ ≲ 1) :
    JetAt .base k 1 (fun y => compensator L.inc g (L.inc.cast y.1, y.2)) (t, τ) := by
  obtain ⟨_, hn⟩ := zone_band ho ht
  obtain ⟨b, hb⟩ := bound_one_iff.mp hτ
  obtain ⟨τ₀, h₀⟩ := exists_near_of_norm_le (x := τ) hb
  have h : Zone L (adjust (t, τ)) (adjust (_, τ₀)) :=
    zone_reset ho hn.near hn.radius_pos (h₀.map_nhds cd_clip.continuous.continuousAt) (clip_mem _)
  refine (jet_of_near (((cd_adjust (y := (_, τ₀)) hn.radius_pos).of_le (le_infOrder k)).nearJet
    (hn.near.prodMk h₀) |>.andThen ((hg.trace h _).error_near h.home le_rfl))).congr ?_
  filter_upwards [hn.home.site] with i ht
  filter_upwards [(continuous_fst.continuousAt (x := (t, τ))).eventually ht.eventually]
    with y hy
  rw [compensator, show L.inc.tag (L.inc.cast y.1) = y.1 from hy.source.tag_cast]
  rfl

end

/-! ## The guide kit with bottom blending -/

def mask (L : Plan) (t : V 4) :=
  Real.smoothTransition (t 0 - L.a - 6) *
    Real.smoothTransition (2 - 4 * gap L t ^ 2)

def mix (y : ℝ × Kit × Kit) : Kit := y.2.2 + y.1 • (y.2.1 - y.2.2)

lemma cd_mix {n : ℕ∞ω} : ContDiff ℝ n mix :=
  contDiff_snd.snd.add (contDiff_fst.smul (contDiff_snd.fst.sub contDiff_snd.snd))

lemma mix_hit (v w : Kit) (s : ℝ) (h : s = 1 ∨ v = w) : mix (s, v, w) = v := by
  rcases h with rfl | rfl <;> simp [mix]

lemma mix_scale {v w : Kit} {x : ℝ} (s : ℝ) (hv : scale v = x) (hw : scale w = x) :
    scale (mix (s, v, w)) = x := by
  change scale w + s • (scale v - scale w) = x
  simp [hv, hw]

variable {L : Plan}

lemma cd_mask {t : V 4} (ht : 0 < radius t) : ContDiffAt ℝ ∞ (mask L) t :=
  (Real.smoothTransition.contDiff.contDiffAt.comp t
    ((cd_zero.contDiffAt.sub contDiffAt_const).sub contDiffAt_const)).mul
    (Real.smoothTransition.contDiff.contDiffAt.comp t
      (contDiffAt_const.sub (contDiffAt_const.mul ((cd_gap ht).pow 2))))

section
variable [Request] [Design] [Moment]

def blend (L : Plan) (A : Rep) (g : V 4 → Kit) (x : V 4) :=
  mix (mask L (L.inc.tag x), positive L.inc A x, g x)

variable {A : Rep} {g : V 4 → Kit} {t : V 4}

lemma tag_near (ht : L.inc.Site t) :
    Tendsto L.inc.tag (𝓝 (L.inc.cast t)) (𝓝 t) := by
  nth_rw 2 [← show L.inc.tag (L.inc.cast t) = t from ht.source.tag_cast]
  exact (L.first.cd_tag (k := 0) ht.source.target.pos).continuousAt

lemma blend_off (ht : L.inc.Site t) (h : t 0 < L.a + 6 ∨ 1 < |gap L t|) :
    blend L A g =ᶠ[𝓝 (L.inc.cast t)] g := by
  have hm : ∀ᶠ y in 𝓝 t, mask L y = 0 := by
    rcases h with h|h
    · filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)] with _ h
      rw [mask, zero_of_nonpos (by rarith [h]), zero_mul]
    · filter_upwards [(continuous_gap L).abs.continuousAt.eventually (lt_mem_nhds h)] with y h
      rw [mask, zero_of_nonpos (show 2 - 4 * gap L y ^ 2 ≤ 0 by
        rarith [h, h*h, sq_abs (gap L y)]), mul_zero]
  filter_upwards [(tag_near ht).eventually hm] with x h
  rw [blend, h, mix, zero_smul, add_zero]

lemma blend_hit (ht : L.inc.Site t) (hz : gap L t = 0)
    (h : t 0 ≤ L.a + 8 → positive L.inc A =ᶠ[𝓝 (L.inc.cast t)] g) :
    blend L A g =ᶠ[𝓝 (L.inc.cast t)] positive L.inc A := by
  rcases le_or_gt (t 0) (L.a + 8) with hu | hu
  · exact (h hu).mono fun _ he => mix_hit _ _ _ (.inr he)
  have hm : ∀ᶠ y in 𝓝 t, mask L y = 1 := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hu),
      ((continuous_gap L).pow 2).continuousAt.eventually
        (gt_mem_nhds (by rw [hz]; rarith : gap L t ^ 2 < 1/4))]
      with y hu hg
    change gap L y ^ 2 < _ at hg
    rw [mask, one_of_one_le (by rarith [hu]), one_of_one_le (by rarith [hg]), one_mul]
  exact ((tag_near ht).eventually hm).mono fun _ h => mix_hit _ _ _ (.inl h)

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma reg_congr {f g : E → F} {x : E} {k : ℕ∞ω} (he : f =ᶠ[𝓝 x] g)
    (hg : RegNear k g x) : RegNear k f x :=
  (he.eventually_nhds.and hg).mono fun _ h => h.2.congr_of_eventuallyEq h.1

lemma key_congr {b : Boost} {k : ℕ∞ω} {G : Rep} {f g : V 4 → Kit} {x : V 4}
    (he : f =ᶠ[𝓝 x] g) (hg : Key b k G g x) : Key b k G f x where
  regular := reg_congr he hg.regular
  scale := (he.fun_comp scale).trans hg.scale
  realizes := (he.eventually_nhds.and hg.realizes).mono fun _ h hp => (h.2 hp).congr h.1

end

variable [Request] [Design] [Scene]
variable {s : Bool} {l j k : ℕ} {A B : Hy Rep} {f g : Hy (V 4 → Kit)}
variable {t : Hy (V 4)} {t₀ : V 4}

/-- Training approximate solution and reference. -/
structure Training (L : Plan) (s : Bool) (j : ℕ) (A B : Hy Rep)
    (f g : Hy (V 4 → Kit)) : Prop where
  high : 2 ≤ j
  guide : Guide L B g
  prep : Ev (∀ t ∈ band L, RegNear (grade s j) f (L.inc.cast t) ∧
    scale ∘ f =ᶠ[𝓝 (L.inc.cast t)] L.inc.Ω)
  early : Ev (∀ t ∈ band L, t 0 ≤ L.a + 5 → f =ᶠ[𝓝 (L.inc.cast t)] g)
  late : Ev (∀ t ∈ band L, L.a + 2 ≤ t 0 → gap L t = 0 →
    Key L.inc (grade s j) A f (L.inc.cast t))
  close {t : Hy (V 4)} {t₀} (ht : Ev (t ∈ band L)) (h : Zone L t t₀) :
    Together L j f g t t₀

section
variable [Sparse] [StateAPI] [DecodeAPI] [ManufacturingAPI] [BridgeAPI] [ConformalAPI]
variable (ho : L.Ok l) (hj : 2 ≤ j) (hl : j+2 ≤ l)
variable (hb : L.IncRef B) (ha : L.Incoming s l B A) (hg : Guide L B g)
include ho hj hl hb ha hg

lemma mix_input (ht : Ev (t ∈ band L)) (h : Zone L t t₀)
    (hm : Ev (L.a + 2 ≤ t 0 ∧ |gap L t| ≤ 1)) :
    Ev (Key L.inc (grade s j) A (positive L.inc A) (L.inc.cast t) ∧
        (t 0 ≤ L.a + 8 → positive L.inc A =ᶠ[𝓝 (L.inc.cast t)] g)) ∧
    Together L j (positive L.inc A) g t t₀ := by
  have hs : Ev (0 < depth t ∧ t ∈ L.ledge) :=
    (ht.and hm).mono (fun h => ledge_pos ho h.1 h.2.1 h.2.2)
  have hp := hs.mono (fun h => h.1)
  have eq := hg.positive h hp
  obtain ⟨hk, hc⟩ := ledge ho hb (h.inc (hp.mono (fun h => h.le))) hp
    (ha.tracks _ (hs.mono (fun h => h.2))) hj hl
  refine ⟨?_, hc.cast_congr h.home (.of_forall .rfl) (eq.mono (fun h => h.symm))⟩
  filter_upwards [hs, hk, eq, ha.early] with i hs hk eq he
    using ⟨hk, fun h => (positive_congr (he _ hs.2 h)).trans eq.symm⟩

lemma prep_close (ht : Ev (t ∈ band L)) (h : Zone L t t₀) :
    Ev (RegNear (grade s j) (blend L A g) (L.inc.cast t) ∧
      scale ∘ blend L A g =ᶠ[𝓝 (L.inc.cast t)] L.inc.Ω) ∧
    Together L j (blend L A g) g t t₀ := by
  by_cases hm : Ev (L.a + 2 ≤ t 0 ∧ |gap L t| ≤ 1)
  · obtain ⟨hk, hc⟩ := mix_input ho hj hl hb ha hg ht h hm
    constructor
    · filter_upwards [hk, hg.key h, h.home.site] with i hk hg ht
      constructor
      · apply ht.cast_iff.mpr
        filter_upwards [ht.eventually,
          ht.continuous.eventually (hk.1.regular.and (hg.regular.of_le (grade_le s j)))]
          with y hy ⟨ha, hb⟩
        have hm : ContDiffAt ℝ (grade s j) (mask L) (L.inc.tag (L.inc.cast y)) := by
          rw [show L.inc.tag (L.inc.cast y) = y from hy.source.tag_cast]
          exact (cd_mask hy.source.pos).of_le (grade_le s j)
        exact cd_mix.contDiffAt.comp _ ((hm.comp _ (L.first.cd_tag hy.source.target.pos)).prodMk
          (ha.prodMk hb))
      · filter_upwards [hk.1.scale, hg.scale] with y h₁ h₂ using mix_scale _ h₁ h₂
    · have md := (cd_mask (L := L) h.radius_pos).of_le (le_infOrder j)
      refine (((Jump.std md h.near).prodMk (hc.prodMk (.refl hc.right))).post
        cd_mix.contDiffAt).congr ?_
        (.of_forall (Eventually.of_forall fun _ => mix_hit _ _ _ (.inr rfl)))
        (Eventually.of_forall fun _ => mix_hit _ _ _ (.inr rfl))
      filter_upwards [h.home.site] with i ht
      filter_upwards [ht.eventually] with y hy
      unfold Boost.atTag blend
      rw [show L.inc.tag (L.inc.cast y) = y from hy.source.tag_cast]
  have eq : Ev (blend L A g =ᶠ[𝓝 (L.inc.cast t)] g) := by
    filter_upwards [h.home.site, ev_not.mpr hm] with i ht hm
    apply blend_off ht
    exact (not_and_or.mp hm).imp (fun h => (lt_of_not_ge h).trans (by rarith)) lt_of_not_ge
  refine ⟨?_, Jump.cast_congr (.refl (hg.trace h j)) h.home (eq.mono (fun h => h.symm))
    (.of_forall .rfl)⟩
  filter_upwards [eq, hg.key h] with i he hg
  exact ⟨reg_congr he (hg.regular.of_le (grade_le s j)), (he.fun_comp scale).trans hg.scale⟩

lemma training : Training L s j A B (blend L A g) g where
  high := hj
  guide := hg
  prep := ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    let ⟨_, h⟩ := zone_band ho ht
    (prep_close ho hj hl hb ha hg ht h).1
  early := ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    let ⟨_, h⟩ := zone_band ho ht
    h.home.site.mono fun h he => blend_off h (.inl (by rarith [he]))
  late := ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_imp.mpr fun he => ev_imp.mpr fun hz =>
    let ⟨_, h⟩ := zone_band ho ht
    have hm := mix_input ho hj hl hb ha hg ht h ((he.and hz).mono
      (fun h => ⟨h.1, by rw [h.2]; simp⟩))
    ((h.home.site.and hz).and hm.1).mono (fun h =>
      key_congr (blend_hit h.1.1 h.1.2 h.2.2) h.2.1)
  close ht h := (prep_close ho hj hl hb ha hg ht h).2

end

/-! ## Repair -/

def problem (b : Boost) (f g : V 4 → Kit) : Problem where
  a := time f
  force := compensator b g

omit [Request] [Design] [Scene] in
lemma coeff_nice {b : Boost} {f g : V 4 → Kit} {x : V 4}
    (hf : ContDiffAt ℝ 2 f x) (hw : Works b g x) :
    (problem b f g).Nice .space x where
  allows := ⟨zero_lt_one, .inl rfl⟩
  cd_a := hf.fst
  cd_force τ := (hw.cd τ).self_of_nhds.of_le (by decide)
  cd_shadow _ := contDiffAt_const
  wallLaw hm := False.elim hm
  smooth_force := hw.cd
  smooth_wall hm := False.elim hm

omit [Request] [Design] [Scene] in
lemma residual_eq {b : Boost} {f g : V 4 → Kit} {x : V 4}
    (hw : Works b g x) (hs : scale (f x) = b.Ω x) :
    (problem b f g).resid (state f) x = error f x - error g x := by
  rw [resid_eq (P := problem b f g) rfl]
  change error f x - compensator b g (x, scale (f x)) = _
  rw [hs, hw.identity]

def small (u : Hy ℝ) := u ≲[P] eps

namespace Training
variable [Sparse]
variable (d : Training L s j A B f g) (ho : L.Ok l)
include d ho

lemma regular (ht : Ev (t ∈ band L)) :
    Ev (∀ᶠ x in 𝓝 (L.inc.cast t), ContDiffAt ℝ 2 f x ∧
      (problem L.inc f g).Nice .space x ∧ Thread (cof (f x)) 0 ∧
      (problem L.inc f g).resid (state f) x = error f x - error g x) := by
  obtain ⟨_, h⟩ := zone_band ho ht
  have hf : Ev (RegNear 2 f (L.inc.cast t)) :=
    (d.prep.and ht).mono fun hh => (hh.1 _ hh.2).1.of_le (le_grade s d.high)
  filter_upwards [d.prep, ht, hf, works ho d.guide ht,
    thread_near hf (Trace.eye (d.close ht h).left)] with i hp ht hf hw hh
  filter_upwards [(hp _ ht).2, hf, hw, hh] with x hs hf hw hh
    using ⟨hf, coeff_nice hf hw, hh, residual_eq hw hs⟩

lemma solution (ht : Ev (t ∈ band L)) :
    Ev (t 0 ≤ L.a + 5 ∨ gap L t = 0 →
      ∀ᶠ x in 𝓝 (L.inc.cast t), (problem L.inc f g).Sol .space (state f) x) := by
  obtain ⟨_, h⟩ := zone_band ho ht
  filter_upwards [d.regular ho ht, d.early, d.late, ht, d.guide.key h, h.home.site]
    with i hr he hl ht hg h ht'
  have heq : ∀ᶠ x in 𝓝 (L.inc.cast t), error f x = error g x := by
    by_cases hu : t 0 ≤ L.a + 5
    · exact (he _ ht hu).eventuallyEq_nhds.mono fun _ he =>
        residual_congr (he.fun_comp Prod.fst) (he.fun_comp Prod.snd)
    have hu' : L.a + 2 ≤ t 0 := by rarith [lt_of_not_ge hu]
    have hz := ht'.resolve_left hu
    have hp := (ledge_pos ho ht hu' (by simp [hz])).1
    filter_upwards [(hl _ ht hu' hz).realizes, hg.realizes, h.omega_pos hp]
      with x hf hg hp
    rw [(hf hp).residual, (hg hp).residual]
  filter_upwards [heq, hr] with x heq ⟨hc, hn, ht, hr⟩
  exact ⟨hn.toValid, hc.snd, ht, by rw [hr, heq, sub_self], fun h => False.elim h⟩

lemma test (ht : Ev (t ∈ band L)) :
    Patch.Test L.first s j small √eps .space (problem L.inc f g) (state f) (state f) t := by
  obtain ⟨_, h⟩ := zone_band ho ht
  have hc := d.close ht h
  have hr := d.regular ho ht
  have hw : ¬ Ev (L.inc.cast t ∈ Drum.space.wall) :=
    ev_not.mp (.of_forall fun h => h)
  refine
    { nice := hr.mono fun h => h.self_of_nhds.2.1
      flat := Trace.eye hc.left
      coeff := jet_of_near (hc.left.post contDiffAt_fst)
      force := fun _ => force_bound ho d.guide j ht
      bound := jet_of_near (hc.left.post contDiffAt_snd)
      shadow := fun h => (hw h).elim
      resid := Patch.err_big.mpr ?_
      gap := fun h => (hw h).elim
      seam := fun hz => ?_
      seam_err := fun _ => Patch.err_big.mpr ?_
      corner := fun _ h => (hw h).elim
      fine := ?_
      fine_seam := ?_ }

  · refine (hc.error h.home (by have := d.high; omega)).congr ?_
    filter_upwards [hr, h.home.site] with i hr ht
    exact (ht.continuous.eventually hr).mono fun _ h => h.2.2.2
  · filter_upwards [hz, d.solution ho ht] with i hz hs
    exact (hs (.inr (sub_eq_zero.mpr (ho.first_zero.mp hz)))).filter_mono nhdsWithin_le_nhds
  · simp only [sub_self]
    exact .zero
  · rintro rfl
    exact (d.prep.and ht).mono fun h => (h.1 _ h.2).1.mono fun _ hf => hf.fst
  · rintro rfl _
    exact (d.prep.and ht).mono fun h => (h.1 _ h.2).1.mono fun _ hf => hf.snd

lemma trial : Patch.Trial false L.first (field L) s j small √eps
    (problem L.inc f g) (state f) (state f) where
  basin := basin ho
  tolerance := Patch.Tolerance.big (.of_forall eps_pos) eps_lt
  tiny := tiny ho
  speed := .of_forall rfl
  c_bound := Bound.refl 1
  tests :=
    ⟨band L, fun _ h =>
      let ⟨_, ht, hn⟩ := h.near
      hn.ev (band_mem ho ht), fun _ => d.test ho⟩

end Training

/-- The incident PEC solution, before recovering constraints.
It agrees with the reference `g` early, and restores the incoming
metric `A` near the later part of the bottom. -/
structure Launched (L : Plan) (s : Bool) (k : ℕ) (A B : Hy Rep)
    (u g : Hy (V 4 → Kit)) : Prop where
  guide : Guide L B g
  sol : Ev (∀ t ∈ field L, RegNear (grade s k) u (L.inc.cast t) ∧
    ∀ᶠ x in 𝓝 (L.inc.cast t), (problem L.inc u g).Sol .space (state u) x)
  close {t : Hy (V 4)} {t₀} (ht : Ev (t ∈ field L)) (h : Zone L t t₀) :
    Together L k u g t t₀
  early : Ev (∀ t ∈ field L, t 0 ≤ L.a + 3 → u =ᶠ[𝓝 (L.inc.cast t)] g)
  late : Ev (∀ t ∈ field L, L.a + 2 ≤ t 0 → gap L t = 0 →
    Key L.inc (grade s k) A u (L.inc.cast t))

section
open SmoothBranching.Extensions
variable [Sparse] [Patch.API] [Propagation]
variable (ho : L.Ok l) (d : Training L s (price k) A B f g)
include ho d

lemma uniqueness {u : Hy (V 4 → State)}
    (h : Patch.Repair false L.first (field L) s k small √eps
      (problem L.inc f g) (state f) (state f) u) :
    Ev (∀ t ∈ early L, u =ᶠ[𝓝 (L.inc.cast t)] state f) := by
  have hd := Patch.API.drained (basin_early ho) (tiny ho)
    (h.sol.mono (fun h t ht => h t ht.1))
    (fun t ht => h.flat t (ht.mono (fun h => h.1)))
  have hs : Ev (∀ t ∈ early L, ∀ᶠ x in 𝓝 (L.inc.cast t),
      (problem L.inc f g).Sol .space (state f) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      ((d.solution ho (ht.mono (fun h => (band_mem ho h.1).self_of_nhds))).and ht).mono
        fun h => h.1 (.inl (early_time h.2))
  filter_upwards [h.sol, hs, h.seam, hd] with i hu hf he hd t ht
  rw [← tube_space]
  refine Propagation.unique (P := problem L.inc f g) rfl hd.toEmpty ?_ ?_ (fun _ h => h.elim)
    _ (mem_image_of_mem _ ht)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hu z hz.1).and ((hf z hz).filter_mono nhdsWithin_le_nhds)
  · rintro x ⟨z, hz, eq⟩
    have hb : L.first.T z = 0 := congrArg (fun y => y 0) eq
    have hs := he z hz.1 hb
    rw [eq, Patch.drum_false, tube_space] at hs
    exact (((continuous_const.tx continuous_id).continuousAt (x := x)).eventually hs).filter_mono
      nhdsWithin_le_nhds

lemma launch_training :
    ∃ u : Hy (V 4 → Kit), Launched L s k A B u g := by
  have hk : k ≤ price k := by unfold price; omega
  obtain ⟨u, h⟩ := Patch.API.solve (d.trial ho)
  refine ⟨fun x => (time f x, u x), d.guide, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.sol, h.cd, d.prep] with i hs hc hp t ht
    have sol := hs t ht
    rw [Patch.drum_false, tube_space] at sol
    have hf := (hp t (band_mem ho ht).self_of_nhds).1.of_le (grade_mono s hk)
    exact ⟨(hf.and (hc t ht)).mono (fun _ h => h.1.fst.prodMk h.2), sol⟩
  · intro t t₀ ht hn
    have hc := (d.close (ht.mono (fun h => (band_mem ho h).self_of_nhds)) hn).of_le hk
    refine (hc.post contDiffAt_fst).prodMk (Jump.of_right (hc.right.post contDiffAt_snd) ?_)
    exact ((Patch.err_big.mp (h.error t ht)).add (hc.post contDiffAt_snd).diff).congr
      (.of_forall (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))
  · filter_upwards [uniqueness ho d h, d.early] with i hu he t ht hearly
    refine EventuallyEq.trans ?_ (he t (band_mem ho ht).self_of_nhds (by rarith [hearly]))
    exact (hu t (mem_early ho ht hearly)).mono fun _ eq => Prod.ext rfl eq
  · filter_upwards [h.seam, d.late] with i he hl t ht hu hg
    have hs := he t ht (ho.first_zero.mpr (sub_eq_zero.mp hg))
    rw [Patch.drum_false, tube_space] at hs
    have h₀ := hl t (band_mem ho ht).self_of_nhds hu hg
    exact key_congr (g := f) (hs.mono (fun _ eq => Prod.ext rfl eq))
      ⟨h₀.regular.of_le (grade_mono s hk), h₀.scale, h₀.realizes⟩

end

theorem launch [Sparse] [StateAPI] [DecodeAPI] [ManufacturingAPI] [BridgeAPI] [ConformalAPI]
    [Seeley.Theory] [Patch.API] [Propagation] (ho : L.Ok l) (hl : price k + 2 ≤ l)
    (hb : L.IncRef B) (ha : L.Incoming s l B A) :
    ∃ u g : Hy (V 4 → Kit), Launched L s k A B u g := by
  obtain ⟨g, hg⟩ := guide ho hb
  obtain ⟨u, hu⟩ := launch_training ho (training ho (by unfold price; omega) hl hb ha hg)
  exact ⟨u, g, hu⟩

end

open scoped PolyFamily
open Lift Sweep.Gauge CEFE.Gauge Matrix

/-! ## The spacelike guard

Guard: Ω ≥ ζ(U−a−1). Without full equations, one couldn't simply
assert that the face remains spacelike (ζ is very small). But we use
the barrier bootstrap of `Patch`, so it suffices to check this at a
point on the face **if already full there**. We then have the exact
Einstein scale identity.
-/

def lam (x : Raw) : V 4 := fun i => (x.A i).lam
def raised (x : Raw) := x.cofᵀ *ᵥ eta 4 *ᵥ x.I.n
def aim (x : Raw) (z : V 4) (r : ℝ) := z + r • lam x

/-- Guard squared norm divided by ζ, on the guard. -/
def checkNorm (x : Raw) (z : V 4) (r k : ℝ) : ℝ :=
  let p := raised x
  let a := aim x z r
  1 - 2 * r * x.I.s - 2 * bil x.metric⁻¹ p a + k * bil x.metric⁻¹ a a

lemma cd_check {y : Raw × V 4 × ℝ × ℝ} {n : ℕ∞ω}
    (hd : y.1.metric.det ≠ 0) :
    ContDiffAt ℝ n (fun u => checkNorm u.1 u.2.1 u.2.2.1 u.2.2.2) y := by
  poly_fam; exact hd

lemma guard_norm {f : V 4 → Raw} {x : V 4} {k r : ℝ}
    (hc : DifferentiableAt ℝ f x) (he : Exact f k x 0) (hs : (f x).I.Ω = k * r)
    (z : V 4) :
    let v := k • z - parts (cap f).Ω x
    bil (f x).metric⁻¹ v v = k * checkNorm (f x) z r k := by
  have hz : ∀ i, ((unsplitAt f x 0).E i).Ω = 0 := by rw [he.eqn]; exact fun _ => rfl
  have eg : parts (cap f).Ω x = raised (f x) - (f x).I.Ω • lam (f x) :=
    parts_cap_Ω hc hz
  have eu := normal_from_scale hc he.det hz
  rw [eg, show (fun i => ((f x).A i).lam) = lam (f x) from rfl, sub_add_cancel] at eu
  have ep : bil (f x).metric⁻¹ (raised (f x)) (raised (f x)) =
      mdot (f x).I.n (f x).I.n := by
    rw [bil, dotProduct_comm]
    nth_rw 2 [raised]
    rw [dotProduct_mulVec, vecMul_transpose, eu, mdot_eq_bil]
    rfl
  have en := he.normEq
  rw [Tcr.dot, hs] at en
  have symm : ((f x).metric⁻¹).IsSymm := ((lorentz_eta 4).pull he.det).isSymm.inv
  have ev : k • z - parts (cap f).Ω x = k • aim (f x) z r - raised (f x) := by
    rw [eg, hs, aim, smul_add, smul_smul]; abel
  dsimp only [checkNorm]
  rw [ev, bil_sub_left, bil_sub_right, bil_sub_right, ep,
    bil_smul_right, bil_smul_left, bil_smul_left, bil_smul_right,
    bil_comm symm (aim (f x) z r) (raised (f x))]
  rarith [en]

variable {L : Plan} {t₀ : V 4} {l : ℕ}

lemma model_metric : (raw (levelKit L.first t₀)).metric = eta 4 := by
  change pull _ (cof _) = _
  rw [levelKit_cof, pull, transpose_one, one_mul, mul_one]

lemma check_model (ho : L.Ok l) (ht : 0 < radius t₀) (r : ℝ) :
    checkNorm (raw (levelKit L.first t₀)) (L.first.dU (angle t₀)) r 0 = -1 := by
  let x := raw (levelKit L.first t₀)
  have hr : raised x = L.first.dD (angle t₀) := by
    have hx : x.cof = 1 := levelKit_cof ..
    rw [raised, hx, transpose_one, one_mulVec,
      show x.I.n = normal L.first t₀ from rfl, normal, mulVec_mulVec, eta_mul_eta, one_mulVec]
  have hz : lam x = 0 := by unfold lam x; rw [levelKit_basis]; rfl
  have ha : eta 4 *ᵥ L.first.dU (angle t₀) = L.first.vD (angle t₀) := by
    funext i; rw [eta_mulVec_apply]
    cases i using Fin.cases
    · rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right (Fin.succ_ne_zero _)]; rfl
  dsimp only [checkNorm]
  rw [model_metric, hr, aim, hz, smul_zero, add_zero, show x.I.s = 0 from rfl, inv_eta,
    bil, ha, Rig.dD_vD (show L.first.C ≠ 0 from ho.C_pos.ne') (rad_angle ht)]
  rarith

variable [Request] [Design]

section
variable [Moment]
def wall (L : Plan) (u : V 4 → Kit) (x : V 4) :=
  zeta * (L.first.U √eps x - L.a - 1) - scale (u x)

lemma cd_wall {t : V 4} (ht : L.inc.Site t) {u : V 4 → Kit}
    (hc : ContDiffAt ℝ 1 u (L.inc.cast t)) :
    ContDiffAt ℝ 1 (wall L u) (L.inc.cast t) :=
  (contDiffAt_const.mul (((L.first.cd_U (α := √eps) ht.source.target.pos).sub contDiffAt_const).sub
    contDiffAt_const)).sub (cd_scale.contDiffAt.comp _ hc)

lemma parts_wall {t : V 4} (ht : L.inc.Site t) {u : V 4 → Kit}
    (hc : ContDiffAt ℝ 1 u (L.inc.cast t)) :
    parts (wall L u) (L.inc.cast t) =
      zeta • L.first.dU (angle t) - parts (scale ∘ u) (L.inc.cast t) := by
  funext i
  have h := pd_sub (i := i) (((
    (L.first.cd_U (α := √eps) ht.source.target.pos).differentiableAt one_ne_zero).sub_const L.a
    |>.sub_const 1).const_mul zeta)
    ((cd_scale.contDiffAt.comp _ hc).differentiableAt one_ne_zero)
  rw [pd_const_mul, pd_sub_const, pd_sub_const] at h
  refine h.trans (congrArg (fun s => zeta * s - _) ?_)
  rw [pd, L.first.fderiv_U ht.source.target.pos, ht.source.angle_cast, dotProduct_single_one]

end

lemma face_wall [Scene] [Sparse] (ho : L.Ok l) {t : Hy (V 4)} {u : Hy (V 4 → Kit)}
    {k : ℕ} (hk : 1 ≤ k)
    (h : Trace L k u t t₀) (ht : Home L t t₀)
    (hc : Ev (ContDiffAt ℝ 1 u (L.inc.cast t))) :
    Ev (wall L u (L.inc.cast t) = 0 →
      Patch.Face (Exact (raw ∘ u) zeta (L.inc.cast t) 0)
        (raw (u (L.inc.cast t))).metric (L.inc.cast t) (wall L u)) := by
  have ha := (ht.near.map_nhds (cd_angle (k := 0) ht.radius_pos).continuousAt).map_nhds
    (L.first.cd_dU (k := 0)).continuous.continuousAt
  have hd : Near (𝓝 (L.first.dD (angle t₀))) (parts (scale ∘ u) (L.inc.cast t)) := by
    rw [show L.first.dD (angle t₀) = L.first.edgeParts depth t₀ by
      funext i
      rw [Rig.edgeParts, Rig.edgeFDeriv_apply, fderiv_depth ht.radius_pos,
        L.first.push_depth ht.radius_pos, dotProduct_single_one]]
    exact (ht.near_parts (f := scale ∘ u) (g := depth) (k := 0)
      (h.post cd_scale.contDiffAt) hk).near
  have hp := ((near_zeta.smul ha).sub hd).apply 0
  have hup := hp.ev_pos (by
    rw [zero_smul, zero_sub, Rig.dD, Pi.neg_apply, tx_zero]
    change 0 < -((2 * L.C)⁻¹ - L.C⁻¹)
    rw [mul_inv]
    rarith [inv_pos.mpr ho.C_pos])
  have hr := ((ht.near.apply 0).sub (.const L.a)).sub (.const (1:ℝ))
  have hn := ((h.post cd_raw.contDiffAt).near.prodMk (ha.prodMk (hr.prodMk near_zeta))).map_nhds
    (cd_check (n := 0) (by rw [model_metric]; exact eta_det_ne)).continuousAt
  have hneg := hn.ev_lt (.const (0:ℝ)) (by
    rw [check_model ho ht.radius_pos]; rarith)
  filter_upwards [hc, ht.site, hup, hneg] with i hc ht hup hneg he
  refine ⟨cd_wall ht hc, (show 0 < parts _ _ 0 by rw [parts_wall ht hc]; exact hup), fun hf => ?_⟩
  have hs : scale (u (L.inc.cast t)) = zeta * (t 0 - L.a - 1) :=
    (sub_eq_zero.mp he).symm.trans (by rw [show L.first.U √eps (L.inc.cast t) = t 0 from ht.source.U_cast])
  rw [parts_wall ht hc]
  exact lt_of_eq_of_lt (guard_norm ((cd_raw.contDiffAt.comp _ hc).differentiableAt one_ne_zero)
      hf hs _) (mul_neg_of_pos_of_neg zeta_pos hneg)

section
variable [Moment]

def protectedSet (L : Plan) (u : V 4 → Kit) : Set (V 4) :=
  {t | (t ∈ field L ∧ L.a + 2 ≤ t 0) ∧ wall L u (L.inc.cast t) ≤ 0}

def stop (L : Plan) (u : V 4 → Kit) :=
  {t ∈ protectedSet L u | L.a + 2 = t 0}

structure Certificate (L : Plan) (u g : V 4 → Kit) (t : V 4) : Prop where
  site : L.inc.Site t
  cd : ContDiffAt ℝ 1 u (L.inc.cast t)
  works : ∀ᶠ x in 𝓝 (L.inc.cast t), Works L.inc g x
  key : L.a + 2 ≤ t 0 → gap L t = 0 ∨ L.a + 2 = t 0 →
    ∃ A n, Key L.inc n A u (L.inc.cast t)
  top : Patch.Face True (raw (u (L.inc.cast t))).metric (L.inc.cast t) (L.cap 72 ∘ L.inc.tag)
  base : Patch.Face True (raw (u (L.inc.cast t))).metric (L.inc.cast t) (floor L ∘ L.inc.tag)
  guard : wall L u (L.inc.cast t) = 0 →
    Patch.Face (Exact (raw ∘ u) zeta (L.inc.cast t) 0)
      (raw (u (L.inc.cast t))).metric (L.inc.cast t) (wall L u)

namespace Certificate
variable {u g : V 4 → Kit} {t : V 4}
variable (c : Certificate L u g t) (ht : t ∈ protectedSet L u)
include c

lemma cont : ContinuousAt (wall L u ∘ L.inc.cast) t :=
  (cd_wall c.site c.cd).continuousAt.comp c.site.continuous

include ht

lemma pos : ∀ᶠ x in 𝓝 (L.inc.cast t), 0 < scale (u x) := by
  refine ((cd_scale.contDiffAt.comp _ c.cd).continuousAt).eventually (lt_mem_nhds ?_)
  refine lt_of_lt_of_le ?_ (sub_nonpos.mp ht.2)
  rw [show L.first.U √eps (L.inc.cast t) = _ from c.site.source.U_cast]
  exact mul_pos zeta_pos (by rarith [ht.1.2])

lemma source : ∀ᶠ x in 𝓝 (L.inc.cast t), (problem L.inc u g).source (state u) x = 0 :=
  ((c.pos ht).and c.works).mono fun _ h => h.2.positive _ h.1

lemma full (he : gap L t = 0 ∨ L.a + 2 = t 0) :
    ∀ᶠ x in 𝓝[Drum.space.tube] (L.inc.cast t),
      (problem L.inc u g).Full (state u) zeta x := by
  rw [tube_space]
  obtain ⟨_, _, h⟩ := c.key ht.1.2 he
  filter_upwards [c.pos ht, h.scale, h.realizes] with x hp hs hr
  have he := hr (lt_of_lt_of_eq hp hs)
  exact ⟨he.full, he.vanishes⟩

lemma barriers (ho : L.Ok l) (hp : L.a + 2 < t 0) (hT : 0 < L.first.T t) :
    Patch.Barriers .space (L.inc.cast '' protectedSet L u)
      ((problem L.inc u g).Full (state u) zeta (L.inc.cast t))
      (raw (u (L.inc.cast t))).metric (L.inc.cast t) := by
  classical
  refine ⟨insert (L.cap 72 ∘ L.inc.tag) (insert (floor L ∘ L.inc.tag)
    {f ∈ ({wall L u} : Set (V 4 → ℝ)) | wall L u (L.inc.cast t) = 0}),
    ((finite_singleton _).sep _ |>.insert _).insert _, ?_, ?_⟩
  · rintro _ (rfl|rfl|⟨rfl, h⟩)
    · exact c.top.mono fun _ => trivial
    · exact c.base.mono fun _ => trivial
    · exact (c.guard h).mono fun h => h.1
  rw [tube_space, c.site.cast_iff]
  have hw : ∀ᶠ z in 𝓝 t, wall L u (L.inc.cast t) < 0 → wall L u (L.inc.cast z) ≤ 0 := by
    by_cases he : wall L u (L.inc.cast t) < 0
    · exact (c.cont.eventually (ge_mem_nhds he)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [c.site.eventually, hw, continuous_depth.continuousAt.eventually
    (ge_mem_nhds (shallow ho ht.1.1)), (continuous_apply 0).continuousAt.eventually
      (le_mem_nhds hp), (L.first.cd_T (k := 0) c.site.source.pos).continuousAt.eventually (le_mem_nhds hT)]
    with z hz hw hd hu hT hall
  have e (f : V 4 → ℝ) (y) (hy : L.inc.Site y) : (f ∘ L.inc.tag) (L.inc.cast y) = f y :=
    congrArg f hy.source.tag_cast
  have ht' := hall _ (.inl rfl)
  have hb := hall _ (.inr (.inl rfl))
  rw [e _ z hz, e _ t c.site] at ht' hb
  refine ⟨z, ⟨⟨⟨⟨⟨sub_nonneg.mpr (ho.first_nonneg.mp hT), hb.trans ht.1.1.1.1.2⟩,
    hd⟩, sub_nonpos.mp (ht'.trans (sub_nonpos.mpr ht.1.1.2))⟩, hu⟩, ?_⟩, rfl⟩
  exact ht.2.lt_or_eq.elim hw fun h =>
    (hall _ (.inr (.inr ⟨rfl, h⟩))).trans ht.2

end Certificate

lemma recover [Patch.API] (ho : L.Ok l) {u g : V 4 → Kit}
    (cert : ∀ t ∈ field L, Certificate L u g t)
    (sol : ∀ t ∈ field L, ∀ᶠ x in 𝓝 (L.inc.cast t), (problem L.inc u g).Sol .space (state u) x) :
    ∀ t ∈ protectedSet L u, ∀ᶠ x in 𝓝 (L.inc.cast t), Exact (raw ∘ u) zeta x 0 := by
  have ck : IsCompact (protectedSet L u) :=
    (basin ho).compact.of_isClosed_subset
      (((basin ho).compact.isClosed.inter (isClosed_le continuous_const (continuous_apply 0))).isClosed_le
        (fun t ht => (cert t ht.1).cont.continuousWithinAt) continuousOn_const)
      (fun _ ht => ht.1.1)
  have ce : IsCompact (stop L u) :=
    ck.inter_right (isClosed_eq continuous_const (continuous_apply 0))
  have hc : ContinuousOn L.inc.cast (protectedSet L u) :=
    fun t ht => (cert t ht.1.1).site.continuous.continuousWithinAt
  have sub : stop L u ⊆ protectedSet L u := fun _ h => h.1
  intro t ht
  rw [← tube_space]
  suffices ∀ᶠ x in 𝓝[Drum.space.tube] (L.inc.cast t), (problem L.inc u g).Full (state u) zeta x from
    this.mono fun _ h => h.1
  refine Patch.API.bootstrap (P := problem L.inc u g) (d := .space) (ck.image_of_continuousOn hc)
    (fun _ _ => trivial) ?_
    (ce.image_of_continuousOn (hc.mono sub)) (image_mono sub) rfl one_ne_zero ?_ ?_ ?_
    _ (mem_image_of_mem _ ht)
  · rintro _ ⟨_, h, rfl⟩
    exact (basin ho).time _ h.1.1
  · rintro _ ⟨z, h, rfl⟩
    rw [tube_space]
    exact (sol z h.1.1).and ((cert z h.1.1).source h)
  · rintro x hx (he|he)
    · obtain ⟨z, h, rfl⟩ := hx
      exact (cert z h.1.1).full h (.inl (sub_eq_zero.mpr (ho.first_zero.mp he)))
    · obtain ⟨z, h, rfl⟩ := he
      exact (cert z h.1.1.1).full h.1 (.inr h.2)
  · rintro _ ⟨⟨z, h, rfl⟩, hn⟩ hT
    exact (cert z h.1.1).barriers h ho (lt_of_le_of_ne h.1.2 (fun e => hn ⟨z, ⟨h, e⟩, rfl⟩)) hT

end

variable [Scene] [Sparse] [Patch.API]

lemma face_top {t : Hy (V 4)} {u : Hy (V 4 → Kit)} {k : ℕ}
    {f : V 4 → ℝ} (ho : L.Ok l) (h : Trace L k u t t₀) (ht : Home L t t₀)
    (hf : Patch.TopAt L.first t₀ f) :
    Ev (Patch.Face True (raw (u (L.inc.cast t))).metric (L.inc.cast t) (f ∘ L.inc.tag)) := by
  refine Patch.API.face_of_top ho.C_pos.ne' ht.radius_pos hf (tiny ho) ht.near ?_ ?_ ?_
  · rw [← model_metric (L := L) (t₀ := t₀)]
    exact (h.post (cd_rawmetric cd_raw.contDiffAt)).near
  · filter_upwards [ht.site, ht.near.ev (hf.cd.eventually (by decide))] with i ht hc
    refine ContDiffAt.comp _ ?_ (L.first.cd_tag ht.source.target.pos)
    change ContDiffAt _ _ _ (L.inc.rig.tag _ (L.inc.rig.cast _ t))
    rwa [ht.source.tag_cast]
  · refine (ht.near.map_nhds (hf.cd.continuousAt_fderiv one_ne_zero)).congr ?_
    filter_upwards [ht.site] with i ht
    apply EventuallyEq.fderiv_eq
    exact ht.eventually.mono fun _ hy => (congrArg f hy.source.tag_cast).symm

namespace Launched
variable {u g : Hy (V 4 → Kit)} {A B : Hy Rep} {s : Bool} {k : ℕ}
variable (h : Launched L s k A B u g) (ho : L.Ok l) (hk : 1 ≤ k)
include h ho hk

lemma certificate : Ev (∀ t ∈ field L, Certificate L u g t) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨_, hn⟩ := zone_field ho ht
  have hc : Ev (ContDiffAt ℝ 1 u (L.inc.cast t)) :=
    (h.sol.and ht).mono fun d => (d.1 _ d.2).1.self_of_nhds.of_le (le_grade s hk)
  have ht' := (h.close ht hn).left
  filter_upwards [ht, hn.home.site, hc, works ho h.guide
    (ht.mono (fun h => (band_mem ho h).self_of_nhds)),
    h.guide.key hn, h.early, h.late,
    face_top ho ht' hn.home (top_cap ho hn.radius_pos),
    face_top ho ht' hn.home (top_floor ho hn.radius_pos), face_wall ho hk ht' hn.home hc]
    with i ht hs hc hw hk he hl ha hb hf
  refine ⟨hs, hc, hw, ?_, ha, hb, hf⟩
  rintro hu (hg | hg)
  · exact ⟨_, _, hl _ ht hu hg⟩
  · exact ⟨_, _, key_congr (he _ ht (by rarith [hg])) hk⟩

lemma exact :
    Ev (∀ t ∈ protectedSet L u, ∀ᶠ x in 𝓝 (L.inc.cast t), Exact (raw ∘ u) zeta x 0) := by
  filter_upwards [h.certificate ho hk, h.sol] with i hc hs
    using recover ho hc (fun t ht => (hs t ht).2)

end Launched

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rise
