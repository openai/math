module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorOptic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold

/-!
# Choosing the trims: fold geometry and the fixed cases

See `Glue.Trims`. We handle here:
* The choice of trim of chamber E when given a radial label on the
  fold centering the horizon graph.
* The resulting control of signs and sizes on that fold.
* Matching through the middle in the reference closed case.
* Matching in the creased case, with the stopping side already fixed.

Perturbing the optical label and continuation in the closed case
is handled separately (using the characteristic flow).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace World.Panel

open Middle Attach

variable {G : RadGraph} {A : V 3 → ℝ} {hi : ℝ} {x z θ : V 3} {s : Trim}

lemma rim_lt : rim < radiusAt 1 :=
  radiusAt_zero ▸ radiusAt_strictMono zero_lt_one

/-! ### Fold labels and levels -/

section

variable {k : ℕ∞ω} (h : Radial k A hi)
include h

/-- On a common ray, compare to a point of known label. -/
lemma compare_ray (hx : A x ≤ hi) (he : angle z = angle x) :
    (A z ≤ A x ↔ rad x ≤ rad z) ∧ (A z < A x ↔ rad x < rad z) := by
  have hs : A (rad x • angle x) ≤ hi := by rwa [rad_smul_angle]
  have b := And.intro (h.ray_le (rad_nonneg x) (rad_nonneg z) hs)
    (h.ray_lt (rad_nonneg x) (rad_nonneg z) hs)
  rwa [rad_smul_angle, ← he, rad_smul_angle] at b

variable {t : ℝ} (ht : t ≤ hi)
  {f : V 3 → ℝ} (hf : ∀ y, rad y = 1 → f y ∈ Ioc (radiusAt 1) stop)
  (he : IsLevel f A t)
include ht hf he

lemma edge :
    (A z ≤ t ↔ 0 ≤ lip f z) ∧ (A z < t ↔ 0 < lip f z) := by
  have hb := rim_lt.le.trans (hf _ (rad_angle z)).1.le
  let y := invert (f (angle z) • angle z)
  have hy : A y = t := he _ (rad_angle z)
  have ha : angle y = angle z := by
    dsimp only [y]
    rw [angle_invert, angle_smul (rim_pos.trans_le hb), angle_eq (rad_angle z)]
  have hr : rad y = 1 / (64 * f (angle z)) := by
    rw [← ha]
    exact sub_eq_zero.mp (lip_edge (rad_angle z) hb)
  rw [lip, sub_nonneg, sub_pos, ← hy, ← hr]
  exact compare_ray h (hy.trans_le ht) ha.symm

lemma signs (hx : x ∈ annulus) :
    (A (invert x) ≤ t ↔ rad x ≤ f (angle x)) ∧ (A (invert x) < t ↔ rad x < f (angle x)) := by
  have hx' := (radClock_annulus hx).1.le
  have hp := (radiusAt_pos _).trans (hf _ (rad_angle x)).1
  obtain ⟨hle, hlt⟩ := edge (z := invert x) h ht hf he
  refine ⟨hle.trans (lip_invert_nonneg hx' hp), hlt.trans ?_⟩
  have hr := rim_pos.trans_le hx.1
  rw [lip, angle_invert, sub_pos, rad_invert hx',
    one_div_lt_one_div (by positivity) (by positivity), mul_lt_mul_iff_right₀ (by norm_num)]

lemma behind (hz : -1 ≤ radClock z) : A z < t := by
  apply (edge h ht hf he).2.mpr
  have hb := (hf _ (rad_angle z)).1
  have hp := radiusAt_pos 1
  have ha : 1 / (64 * radiusAt 1) = radiusAt (-1) := by
    rw [radiusAt, radiusAt, rim, neg_div, Real.exp_neg]
    field_simp
    ring
  rw [lip, sub_pos]
  refine lt_of_lt_of_le ?_ ((le_radClock_iff (by norm_num)).mp hz)
  rw [← ha]
  exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hb (by norm_num))

omit hf he in
lemma labels_pair (hs : s.Good) (he : IsLevel (fun θ => s.r (0, θ)) A t) :
    labels s.ann = {z | A z ≤ t} ∧ labels s.phys = {z | A z < t} := by
  let f (θ) := s.r (0, θ)
  have hf θ (hθ : rad θ = 1) : f θ ∈ Ioc (radiusAt 1) stop := hs.bound le_rfl hθ
  have top (x : V 3) : s.gap (tx 0 x) = rad x - f (angle x) := s.gap_tx ..
  have closed : labels s.ann = {z | A z ≤ t} := by
    have bf y (hy : rad y = 1) : f y ∈ Icc rim (1 / 5) :=
      ⟨rim_lt.le.trans (hf y hy).1.le, (hf y hy).2.trans (by norm_num [stop])⟩
    have eq : {x | tx 0 x ∈ s.ann} = {x | rad x ∈ Icc rim (f (angle x))} := by
      ext x
      simp only [Trim.ann, mem_ofPred_eq, tx_mem_eCoords, le_refl, true_and, top, sub_nonpos]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (hf _ (rad_angle x)).2⟩, h.2⟩⟩
    rw [labels, eq]
    exact Set.ext fun _ => (lip_nonneg_iff bf).symm.trans (edge h ht hf he).1.symm
  refine ⟨closed, Subset.antisymm ?_ ?_⟩
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · exact behind h ht hf he ((by norm_num : (-1 : ℝ) ≤ 0).trans hz)
    · apply (signs h ht hf he (tx_mem_eCoords.mp hx.1).2).2.mpr
      exact sub_neg.mp ((top x).symm.trans_lt hx.2)
  · intro z (hz : A z < t)
    rcases closed.symm.subset hz.le with h0 | ⟨x, hx, rfl⟩
    · exact Or.inl h0
    · have hlt := (signs h ht hf he (tx_mem_eCoords.mp hx.1).2).2.mp hz
      exact invert_mem_labels ⟨hx.1, (top x).trans_lt (sub_neg.mpr hlt)⟩

end

namespace FrontLabel

/-! ### Launching point of a ruling -/

/-- Chamber spatial coordinates of launch from the fold label. -/
@[expose] public def launch (A : V 3 → ℝ) (p : ℝ × V 3) := invert (radialPt A p)

/-- Properties of launch at level `t`, for a given trim. -/
public structure Level (s : Trim) (A : V 3 → ℝ) (t : ℝ) : Prop where
  cd {θ : V 3} : rad θ = 1 → ContDiffAt ℝ 1 (launch A) (t, θ)
  high {θ : V 3} : rad θ = 1 → 1 < radClock (launch A (t, θ))
  phys {θ : V 3} : rad θ = 1 → tx 0 (launch A (t, θ)) ∈ s.phys
  angle {θ : V 3} : rad θ = 1 → angle (launch A (t, θ)) = θ
  eq {θ : V 3} : rad θ = 1 → A (invert (launch A (t, θ))) = t

variable (h : FrontLabel G A hi)
include h

lemma top (hθ : rad θ = 1) : G.r (0, θ) ∈ Ioc (radiusAt 1) stop :=
  let a := h.bound _ le_rfl _ hθ
  ⟨a.1, a.2.le⟩

lemma sign (hx : x ∈ annulus) :
    (A (invert x) ≤ 0 ↔ G.gap (tx 0 x) ≤ 0) ∧
      (A (invert x) < 0 ↔ G.gap (tx 0 x) < 0) := by
  simpa [RadGraph.gap_tx, sub_nonpos, sub_neg] using
    signs h.radial h.pos.le (fun _ => h.top) h.zero hx

public lemma cd_launch {t : ℝ} (ht : t < hi) (hθ : rad θ = 1) :
    ContDiffAt ℝ 1 (launch A) (t, θ) :=
  (contDiff_invert.of_le (by simp)).contDiffAt.comp _ (h.radial.cd_radialPt ht hθ)

lemma angle_launch {t : ℝ} (ht : t ≤ hi) (hθ : rad θ = 1) :
    angle (launch A (t, θ)) = θ := by
  obtain ⟨hx, hd⟩ := h.radial.radialPt_spec ht hθ
  have hn := h.radial.ne_zero (hx.trans_le ht)
  rw [launch, angle_invert, angle_eq_dir hn, hd]

lemma marker {t : ℝ} (ht : t ≤ hi) (he : A (invert x) = t) :
    radialPt A (t, angle x) = invert x := by
  have hn := h.radial.ne_zero (he.trans_le ht)
  rw [← angle_invert, angle_eq_dir hn, ← he]
  exact h.radial.radialPt_self (he.trans_le ht)

public lemma recover {t : ℝ} (hx : x ∈ annulus) (ht : t ≤ hi) (he : A (invert x) = t) :
    launch A (t, angle x) = x := by
  rw [launch, h.marker ht he]
  exact invert_invert (Ioo_subset_Icc_self (radClock_annulus hx))

lemma center (hθ : rad θ = 1) :
    rad (launch A (0, θ)) = G.r (0, θ) ∧
    launch A (0, θ) ∈ annulus ∧ radialPt A (0, θ) = invert (launch A (0, θ)) := by
  have b := h.top hθ
  have hp := (radiusAt_pos _).trans b.1
  let x := G.r (0, θ) • θ
  have hr : rad x = G.r (0, θ) := by rw [rad_smul, hθ, mul_one, abs_of_pos hp]
  have ha : angle x = θ := (angle_smul hp _).trans (angle_eq hθ)
  have hx : x ∈ annulus := ⟨(rim_lt.trans b.1).le.trans hr.ge, hr.trans_le b.2⟩
  have hel := h.zero θ hθ
  have hl : launch A (0, θ) = x := by rw [← ha]; exact h.recover hx h.pos.le hel
  rw [hl]
  refine ⟨hr, hx, ?_⟩
  rw [← ha]
  exact h.marker h.pos.le hel

omit h in
lemma on_strip {Y : Set (V 3)} {P : ℝ → V 3 → Prop} (hk : IsCompact Y)
    (h : ∀ y ∈ Y, ∀ᶠ q in 𝓝[univ ×ˢ Y] ((0 : ℝ), y), P q.1 q.2) :
    ∀ᶠ t in 𝓝 0, ∀ y ∈ Y, P t y := by
  suffices ∀ᶠ t in 𝓝 0, ∀ y ∈ Y, (t, y) ∈ univ ×ˢ Y → P t y from
    this.mono fun _ h y hy => h y hy ⟨trivial, hy⟩
  exact hk.eventually_forall_of_forall_eventually fun y hy =>
    eventually_nhdsWithin_iff.mp (h y hy)

variable (hs : s.Good) (hc : s.Covers G)
include hs hc

lemma band : ∀ᶠ t in 𝓝 0, ∀ y, rad y = 1 →
    rad (launch A (t, y)) ∈ Ioo (radiusAt 1) (s.r (0, y)) ∧
    invert (launch A (t, y)) = radialPt A (t, y) := by
  apply on_strip (isCompact_rad_eq _)
  intro y hy
  obtain ⟨hr, hx, hm⟩ := h.center hy
  -- Inversion identity holds locally.
  have hmk : radClock (radialPt A (0, y)) ∈ Ioo (-75) 75 := by
    have hz := radClock_annulus hx
    rw [hm, radClock_invert (Ioo_subset_Icc_self hz)]
    exact ⟨neg_lt_neg hz.2, neg_lt.mp hz.1⟩
  have he := (h.radial.cd_radialPt h.pos hy).continuousAt.eventually (eventually_invert hmk)
  have hρ := (continuous_rad.continuousAt.comp (h.cd_launch h.pos hy).continuousAt)
  have hw : ContinuousWithinAt (fun p => s.r (0, p.2))
      (univ ×ˢ {y | rad y = 1}) ((0 : ℝ), y) :=
    (hs.cont _ ⟨self_mem_Iic, hy⟩).comp
      ((continuous_const.prodMk continuous_snd).continuousWithinAt)
      (fun _ hp => ⟨self_mem_Iic, hp.2⟩)
  obtain ⟨h₁, h₂⟩ := hc _ le_rfl _ hy
  filter_upwards [hρ.continuousWithinAt.eventually (lt_mem_nhds (h₁.trans_eq hr.symm)),
    hρ.continuousWithinAt.eventually_lt hw (hr.trans_lt h₂),
    he.filter_mono nhdsWithin_le_nhds]
  exact fun _ hl hu he => ⟨⟨hl, hu⟩, he⟩

public lemma levels : ∀ᶠ t in 𝓝 0, Level s A t := by
  filter_upwards [h.band hs hc, gt_mem_nhds h.pos] with t hb (ht : t < hi)
  refine ⟨h.cd_launch ht, ?_, ?_, h.angle_launch ht.le, ?_⟩
  · intro θ hθ
    rw [← not_le, radClock_le_iff (by norm_num)]
    exact (hb _ hθ).1.1.not_ge
  · intro θ hθ
    obtain ⟨hl, hu⟩ := (hb _ hθ).1
    refine ⟨tx_mem_eCoords.mpr
      ⟨le_rfl, (rim_lt.trans hl).le, hu.le.trans (hs.bound le_rfl hθ).2⟩, ?_⟩
    simpa [RadGraph.gap_tx, h.angle_launch ht.le hθ] using hu
  · intro θ hθ
    rw [(hb _ hθ).2]
    exact (h.radial.radialPt_spec ht.le hθ).1

omit h hs hc in
public lemma Level.isLevel {t : ℝ} (h : Level s A t) :
    IsLevel (fun θ => rad (launch A (t, θ))) A t := by
  intro θ hθ
  have he := rad_smul_angle (launch A (t, θ))
  rw [h.angle hθ] at he
  exact (congrArg (A ∘ invert) he).trans (h.eq hθ)

omit h hs hc in
lemma Level.bound {t : ℝ} (h : Level s A t) (hθ : rad θ = 1) :
    rad (launch A (t, θ)) ∈ Ioo (radiusAt 1) (s.r (0, θ)) := by
  refine ⟨?_, ?_⟩
  · rw [← not_le, ← radClock_le_iff (by norm_num), not_le]; exact h.high hθ
  · simpa [RadGraph.gap_tx, h.angle hθ] using (h.phys hθ).2

omit hs hc in
public lemma rear : ∀ᶠ t in 𝓝 0, ∀ z, -1 ≤ radClock z → A z < t := by
  filter_upwards [h.levels Trim.good_full h.bound, Iic_mem_nhds h.pos] with t hlevel ht
  exact fun _ => behind h.radial ht (fun _ hθ =>
    Ioo_subset_Ioc_self (hlevel.bound hθ)) hlevel.isLevel

/-! ### Keeping enough of the expansion chamber -/

lemma exists_trim : ∀ᶠ t in 𝓝[>] 0, ∃ m : Trim,
    m.Good ∧ m.Covers G ∧ m.ann ⊆ s.ann ∧
      labels m.ann = {z | A z ≤ t} ∧ labels m.phys = {z | A z < t} := by
  filter_upwards [(h.levels hs hc).filter_mono nhdsWithin_le_nhds,
    Ioc_mem_nhdsGT h.pos] with t l ht
  -- The new top extends beyond the horizon. Use its excess width
  -- also for times below the fold, capping at the existing wide trim.
  let top (θ) := rad (launch A (t, θ))
  let m : Trim := {r := fun p => min (s.r p) (G.r p + (top p.2 - G.r (0, p.2)))}
  have hm : m.Covers G := by
    intro a ha θ hθ
    obtain ⟨hl, hu⟩ := hc _ ha _ hθ
    have hgap : 0 < G.gap (tx 0 (launch A (t, θ))) := by
      have hx := (tx_mem_eCoords.mp (l.phys hθ).1).2
      rw [← not_le, ← (h.sign hx).1, l.eq hθ]
      exact ht.1.not_ge
    have hw : 0 < top θ - G.r (0, θ) := by
      simpa only [RadGraph.gap_tx, l.angle hθ] using hgap
    exact ⟨hl, lt_min hu (lt_add_of_pos_right _ hw)⟩
  have hg : m.Good := by
    constructor
    · refine hs.cont.inf (h.cont.add (ContinuousOn.sub ?_ ?_))
      · intro p hp
        have hc : ContinuousAt (fun q => (t, q.2)) p :=
          continuousAt_const.prodMk continuousAt_snd
        exact (continuous_rad.continuousAt.tendsto.comp
          ((l.cd hp.2).continuousAt.tendsto.comp hc)).mono_left nhdsWithin_le_nhds
      · exact h.cont.comp (continuous_const.prodMk continuous_snd).continuousOn
          (fun _ hp => ⟨self_mem_Iic, hp.2⟩)
    · intro a θ ha hθ
      obtain ⟨hl, hu⟩ := hm _ ha _ hθ
      exact ⟨hl.trans hu, (min_le_left ..).trans (hs.bound ha hθ).2⟩
  have level : IsLevel (fun θ => m.r (0, θ)) A t := by
    intro θ hθ
    have eq : m.r (0, θ) = top θ := by
      change min _ (_ + (_ - _)) = _
      rw [add_sub_cancel, min_eq_right (l.bound hθ).2.le]
    change A (invert (m.r (0, θ) • θ)) = t
    rw [eq]
    exact l.isLevel θ hθ
  exact ⟨m, hg, hm,
    fun _ hx => ⟨hx.1, sub_nonpos.mpr ((sub_nonpos.mp hx.2).trans (min_le_left ..))⟩,
    labels_pair h.radial ht.2 hg level⟩

omit hs hc

/-! ### Comparability for an optical strip -/

open scoped NNReal

def markLevel (A : V 3 → ℝ) (ε : ℝ) (p : ℝ × V 3) :=
  max (-ε) (min ε (A (invert (p.1 • p.2))))

variable {ε : ℝ} (he : 0 < ε) (he' : ε < hi)

include he' in
lemma mark_lip :
    ∃ K, LipschitzOnWith K (markLevel A ε) (Icc rim stop ×ˢ {θ | rad θ = 1}) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_rad_eq _))
  intro p _
  let f (p : ℝ × V 3) := invert (p.1 • p.2)
  have hf : ContDiffAt ℝ 1 f p :=
    (contDiff_invert.of_le (by simp)).contDiffAt.comp _ (contDiffAt_fst.smul contDiffAt_snd)
  rcases le_or_gt (A (f p)) hi with hp|hp
  · obtain ⟨K, s, hs, hl⟩ := ((h.radial.cd hp).comp p hf).exists_lipschitzOnWith
    exact ⟨_, s, nhdsWithin_le_nhds hs,
      ((LipschitzWith.id.const_min ε).const_max _).comp_lipschitzOnWith hl⟩
  · have near := (h.radial.cont.continuousAt.tendsto.comp hf.continuousAt).eventually
      (Ici_mem_nhds (he'.trans hp))
    refine ⟨0, _, nhdsWithin_le_nhds near, ?_⟩
    intro q (hq : ε ≤ _) r (hr : ε ≤ _)
    change ε ≤ A (invert (q.1 • q.2)) at hq
    change ε ≤ A (invert (r.1 • r.2)) at hr
    rw [markLevel, markLevel, min_eq_left hq, min_eq_left hr, edist_self]
    exact bot_le

include he' in
lemma radius_lip :
    ∃ K, LipschitzOnWith K (rad ∘ launch A) (Icc (-ε) ε ×ˢ {θ | rad θ = 1}) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_rad_eq _))
  rintro ⟨t, θ⟩ ⟨ht, hθ⟩
  have ht' := ht.2.trans_lt he'
  have hn := h.radial.ne_zero ((h.radial.radialPt_spec ht'.le hθ).1.trans_le ht'.le)
  have hn' : launch A (t, θ) ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' hn
  obtain ⟨K, s, hs, hl⟩ :=
    ((contDiffAt_rad hn').comp _ (h.cd_launch ht' hθ)).exists_lipschitzOnWith
  exact ⟨_, s, nhdsWithin_le_nhds hs, hl⟩

omit h in
lemma ratio {a b C : ℝ} (hc : 1 ≤ C) (sign : a < 0 ↔ b < 0)
    (hle : |a| ≤ C * |b|) (hge : |b| ≤ C * |a|) :
    ∃ r ∈ Icc C⁻¹ C, a = r * b := by
  by_cases hb : b = 0
  · subst b
    exact ⟨1, ⟨inv_le_one_of_one_le₀ hc, hc⟩, by simpa using hle⟩
  have hp := abs_pos.mpr hb
  refine ⟨|a| / |b|, ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr hle⟩, ?_⟩
  · rwa [inv_mul_le_iff₀ (zero_lt_one.trans_le hc)]
  · rcases lt_or_ge a 0 with ha|ha
    · rw [abs_of_neg ha, abs_of_neg (sign.mp ha), neg_div, div_neg, neg_neg, div_mul_cancel₀ _ hb]
    rw [abs_of_nonneg ha, abs_of_nonneg (not_lt.mp (sign.not.mp (not_lt.mpr ha))),
      div_mul_cancel₀ _ hb]

include he he' in
public lemma comparable :
    ∃ C > 0, ∀ x ∈ annulus, ∃ r ∈ Icc C⁻¹ C,
      max (-ε) (min ε (A (invert x))) = r * G.gap (tx 0 x) := by
  obtain ⟨K, hK⟩ := h.mark_lip he'
  obtain ⟨L, hL⟩ := h.radius_lip he'
  obtain ⟨C, hC, hcK, hcL, hc⟩ :
      ∃ C : ℝ, 1 ≤ C ∧ K ≤ C ∧ L ≤ C ∧ stop ≤ C * ε := by
    simp_rw [← div_le_iff₀ he]
    exact ⟨max 1 (max K (max L (stop / ε))), by simp⟩
  refine ⟨C, zero_lt_one.trans_le hC, fun x hx => ?_⟩
  have hn := neg_lt_zero.mpr he
  let θ := angle x
  have hθ : rad θ = 1 := rad_angle x
  let r := G.r (0, θ)
  have hr : r ∈ Icc rim stop := ⟨rim_lt.le.trans (h.top hθ).1.le, (h.top hθ).2⟩
  have eg : G.gap (tx 0 x) = rad x - r := G.gap_tx ..
  apply ratio hC
  · rw [max_lt_iff, min_lt_iff, or_iff_right he.not_gt, and_iff_right hn]
    exact (h.sign hx).2
  · have ha := hK.dist_le_mul (x := (rad x, θ)) (y := (r, θ)) ⟨hx, hθ⟩ ⟨hr, hθ⟩
    have hz : markLevel A ε (r, θ) = 0 := by
      simp only [markLevel, r, h.zero θ hθ, min_eq_right he.le, max_eq_right hn.le]
    rw [hz, Real.dist_eq, sub_zero, Prod.dist_eq] at ha
    simp only [markLevel, θ, rad_smul_angle, dist_self, max_eq_left dist_nonneg] at ha
    rw [eg, ← Real.dist_eq]
    exact ha.trans (mul_le_mul_of_nonneg_right hcK dist_nonneg)
  · let t := A (invert x)
    let u := max (-ε) (min ε t)
    rw [eg]
    rcases le_or_gt ε |u| with hu|hu
    · have hb : |rad x - r| ≤ stop := by
        rw [abs_sub_le_iff]
        exact ⟨(sub_le_self _ (rim_pos.le.trans hr.1)).trans hx.2,
          (sub_le_self _ (rad_nonneg x)).trans hr.2⟩
      exact (hb.trans hc).trans (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hC))
    have heq : A (invert x) = u := by
      have hl := (lt_max_iff.mp (abs_lt.mp hu).1).resolve_left (lt_irrefl _)
      have hr := (min_lt_iff.mp ((le_max_right ..).trans_lt (abs_lt.mp hu).2)).resolve_left
        (lt_irrefl _)
      exact ((max_eq_right hl.le).trans (min_eq_right hr.le)).symm
    have ht := abs_le.mp hu.le
    have hl := hL.dist_le_mul (x := (u, θ)) (y := (0, θ))
      ⟨ht, hθ⟩ ⟨⟨hn.le, he.le⟩, hθ⟩
    have he : launch A (u, θ) = x := h.recover hx (ht.2.trans he'.le) heq
    rw [Function.comp_apply, Function.comp_apply, he, (h.center hθ).1, Real.dist_eq,
      Prod.dist_eq] at hl
    simp only [dist_self, max_eq_left dist_nonneg] at hl
    rw [Real.dist_eq, sub_zero] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hcL (abs_nonneg _))

end FrontLabel

/-! ### A simple label (for use at a wall) -/

lemma wall (hc : G.Reg 1 (Iic 0)) (hb : Trim.full.Covers G) :
    FrontLabel G (wallLabel G) (1 / 200) := by
  have pos z := hc.pos (show 0 ∈ Iic (0 : ℝ) from self_mem_Iic) (rad_angle z)
  have lo z : rim < G.r (0, angle z) :=
    rim_lt.trans (hb _ le_rfl _ (rad_angle z)).1
  let f (z : V 3) := rim ^ 2 / G.r (0, angle z) - rad z
  have center z (hz : rad z < 1/100) : wallLabel G z = 1/100 := by
    have hi : G.r (0, angle z) < stop := (hb _ le_rfl _ (rad_angle z)).2
    have h : 1/20 ≤ rim ^ 2 / G.r (0, angle z) := by
      rw [le_div_iff₀ (pos z)]
      unfold stop at hi
      unfold rim
      linarith only [hi]
    exact min_eq_left (by linarith only [hz, h])
  have high : 1 / 200 < wallLabel G 0 := by rw [center _ (by norm_num)]; norm_num
  have cd {z} (hz : z ≠ 0) : ContDiffAt ℝ 1 f z :=
    (contDiffAt_const.div
      ((hc.cd self_mem_Iic (rad_angle z)).comp (f := fun z => (0, angle z)) z
        (contDiffAt_const.prodMk (contDiffAt_angle hz)))
      (pos z).ne').sub (contDiffAt_rad hz)
  have agree {z} (hz : wallLabel G z ≤ 1/200) :
      z ≠ 0 ∧ wallLabel G =ᶠ[𝓝 z] f := by
    have hn : z ≠ 0 := by rintro rfl; exact high.not_ge hz
    have hz' : wallLabel G z < 1/100 := hz.trans_lt (by norm_num)
    have hf : f z < 1/100 := (min_lt_iff.mp hz').resolve_left (lt_irrefl _)
    refine ⟨hn, ?_⟩
    filter_upwards [(cd hn).continuousAt.eventually (Iic_mem_nhds hf)] with _ hy
    exact min_eq_right hy
  refine ⟨by norm_num, ⟨le_rfl, ?_, high, ?_, ?_, ?_⟩, ?_, hb,
    fun _ hp => (hc.cd hp.1 hp.2).continuousAt.continuousWithinAt⟩
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      apply (continuousAt_const (y := 1/100)).congr
      filter_upwards [continuous_rad.continuousAt.eventually
        (gt_mem_nhds (by norm_num : rad (0 : V 3) < 1/100))] with y hy
      exact (center y hy).symm
    exact continuousAt_const.min (cd hz).continuousAt
  · rw [tendsto_atBot]
    intro b
    filter_upwards [(isCompact_rad_le (rim - b)).compl_mem_cocompact] with z hz
    have hr : rim - b < rad z := not_le.mp hz
    apply (min_le_right ..).trans
    have : rim ^ 2 / G.r (0, angle z) ≤ rim := by
      rw [div_le_iff₀ (pos z), sq]
      exact mul_le_mul_of_nonneg_left (lo z).le rim_pos.le
    exact sub_le_iff_le_add.mpr (this.trans (by linarith only [hr]))
  · exact fun hz => (cd (agree hz).1).congr_of_eventuallyEq (agree hz).2
  · intro z hz
    obtain ⟨hn, he⟩ := agree hz
    have hd : HasDerivAt (fun t : ℝ => t • z) z 1 := by
      simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const z
    have h1 : HasDerivAt (fun t : ℝ => f (t • z)) (fderiv ℝ f z z) 1 :=
      ((cd hn).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _
        hd (one_smul ..).symm
    have h2 : HasDerivAt (fun t : ℝ => rim ^ 2 / G.r (0, angle z) - t * rad z) (-rad z) 1 := by
      simpa using ((hasDerivAt_id' (1 : ℝ)).mul_const _).const_sub _
    have heq : fderiv ℝ f z z = -rad z := by
      apply h1.unique
      apply h2.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
      simp only [f, angle_smul ht, rad_smul, abs_of_pos ht]
    rw [he.fderiv_eq, heq]
    exact neg_neg_of_pos (rad_pos_iff.mpr hn)
  · intro θ hθ
    let r (θ) := G.r (0, θ)
    let y := invert (r θ • θ)
    have hz : lip r y = 0 := lip_edge hθ (rim_lt.le.trans (hb _ le_rfl _ hθ).1.le)
    have e : f y = 0 := by
      change rim ^ 2 / r _ - _ = 0
      rw [show rim ^ 2 = 1 / 64 by norm_num [rim], ← div_mul_eq_div_div, sub_eq_zero]
      exact (sub_eq_zero.mp hz).symm
    exact (congrArg (min _) e).trans (min_eq_right (by norm_num))

public theorem makeFrontLabelAPI : FrontLabelAPI where
  labels_eq hs h ht he := labels_pair h ht hs he
  trim h _ hw hw' := FrontLabel.exists_trim h hw hw'
  wall hc hb := wall hc hb

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.Panel.makeFrontLabelAPI

end World.Panel

namespace Glue

open World World.Panel Middle

/-- A neighborhood of a closed sublevel works with some slack. -/
public theorem tighten {X : Type*} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    {f : X → ℝ} (hf : ContinuousOn f K) {x : ℝ} {P : X → Prop}
    (h : ∀ p ∈ K, f p ≤ x → ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ y in 𝓝 x, ∀ p ∈ K, f p ≤ y → P p := by
  let S := interior {q | P q}
  by_cases he : (K \ S).Nonempty
  · obtain ⟨p, hp, hmin⟩ := (hc.diff isOpen_interior).exists_isMinOn he (hf.mono sdiff_subset)
    have ht : x < f p := not_le.mp fun ht =>
      hp.2 (mem_interior_iff_mem_nhds.mpr (h p hp.1 ht))
    filter_upwards [gt_mem_nhds ht] with y hy q hq hqy
    have hqs : q ∈ S := by_contra fun hs => (hqy.trans_lt hy).not_ge (hmin ⟨hq, hs⟩)
    exact interior_subset hqs
  · have hs : K ⊆ S := fun p hp => by_contra fun h' => he ⟨p, hp, h'⟩
    exact .of_forall fun _ _ hp _ => interior_subset (hs hp)

/-! ### Choosing aligned cuts -/

variable {B : Base} {gm : V 4 → Mat 4 4} {s wide : Trim}
  {side : V 4 → ℝ} {Z : V 3 → V 3} {t : ℝ}

theorem cut
    (hs : s.Good) (ht : t < B.low)
    (hb : labels s.ann = {z | side (tx 0 z) ≤ t})
    (hb' : labels s.phys = {z | side (tx 0 z) < t})
    (hc : Continuous side)
    (hsu : ∀ p : V 4, p 0 ∈ Icc 0 1 → side p ≤ t → B.A (sp p) < B.mid)
    (ho : ∀ p : V 4, p 0 ∈ Icc 0 1 → side p = t →
      ∀ᶠ q in 𝓝 p, (Lor.ofSlice gm).WTimeAt side q)
    (hg : ∀ z, B.A z < B.mid → side (tx 1 z) = L (Z z) ∨
      (side (tx 1 z) < t ∧ L (Z z) < t)) :
    CutOK B gm Z s side t := by
  have b {z} (hz : side (tx 1 z) ≤ t) : B.A z < B.mid := by
    simpa only [sp_tx] using hsu (tx 1 z) (by simp) hz
  refine ⟨hs, ht, hc, hsu, ho, ?_, ?_, fun z => by rw [hb]; rfl, fun z => by rw [hb']; rfl⟩
  · intro z
    by_cases hz : B.A z < B.mid
    · rw [and_iff_right hz]
      rcases hg z hz with e|e
      · rw [e]
      · exact iff_of_true e.1.le e.2.le
    · exact iff_of_false (fun hy => hz (b hy)) fun hy => hz hy.1
  · intro z
    by_cases hz : B.A z < B.mid
    · rw [and_iff_right hz]
      rcases hg z hz with e|e
      · rw [e]
      · exact iff_of_true e.1 e.2
    · exact iff_of_false (fun hy => hz (b hy.le)) fun hy => hz hy.1

/-- A cut for small enough positive level after continuing
a front. The eikonal requirement is a germ at zero; in particular,
no uniform **lower** bound for the trim level is needed. -/
public theorem opt_cut {G : RadGraph} {δ : ℝ}
    (hl : 0 < B.low)
    (hw : wide.Good)
    (hw' : wide.Covers G)
    (hf : FrontLabel G (side ∘ tx 0) δ)
    (hc : Continuous side)
    (hsu : ∀ p : V 4, p 0 ∈ Icc 0 1 → side p ≤ δ → B.A (sp p) < B.mid)
    (hg : ∀ z, B.A z < B.mid → side (tx 1 z) = L (Z z) ∨
      (side (tx 1 z) < -δ ∧ L (Z z) < -δ))
    (hk : IsCompact {p | p 0 ∈ Icc 0 1 ∧ |side p| ≤ δ})
    (ho : ∀ p : V 4, p 0 ∈ Icc 0 1 → side p = 0 →
      ∀ᶠ q in 𝓝 p, Sliced (gm q) ∧ ContDiffAt ℝ 2 side q ∧ Bichar.Optical gm side q) :
    ∀ᶠ t in 𝓝[>] 0, ∃ s : Trim, s.ann ⊆ wide.ann ∧
      CutOK B gm Z s side t ∧ ∃ a, OptCut G gm Z s side t a := by
  let P q := Sliced (gm q) ∧ ContDiffAt ℝ 2 side q ∧ Bichar.Optical gm side q
  have he := tighten hk hc.abs.continuousOn (x := 0) (P := fun p => ∀ᶠ q in 𝓝 p, P q)
    fun p hp hz => (ho p hp.1 (abs_nonpos_iff.mp hz)).eventually_nhds
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT hf.pos, Ioo_mem_nhdsGT hl, FrontLabel.exists_trim hf hw hw'] with t hte ht ht' h
  have hp {p : V 4} (hp : p 0 ∈ Icc (0 : ℝ) 1) (he : |side p| ≤ t) : ∀ᶠ q in 𝓝 p, P q :=
    hte p ⟨hp, he.trans ht.2.le⟩ he
  obtain ⟨s, hs, hsv, hsa, hb, hb'⟩ := h
  let a := t / 2
  have ha : a < t := half_lt_self ht.1
  have hna : -δ < -a := neg_lt_neg (ha.trans ht.2)
  refine ⟨s, hsa, cut hs ht'.2 hb hb' hc
    (fun _ h h' => hsu _ h (h'.trans ht.2.le)) ?_ ?_,
    a, hsv, half_pos ht.1, ha, { hf with pos := ht.1, radial := hf.radial.mono ht.2.le },
    ?_, ?_, ?_, ?_⟩
  · intro p h he
    filter_upwards [hp h (by rw [he, abs_of_pos ht.1])] with q hq
    exact ((Lor.opticAt_iff_optical hq.1).mpr hq.2).wTimeAt
  · have hd := (neg_neg_of_pos hf.pos).trans ht.1
    exact fun z hz => (hg z hz).imp_right fun h => ⟨h.1.trans hd, h.2.trans hd⟩
  · intro z hz
    have h := hsu (tx 1 z) (by simp) (hz.trans ht.2.le)
    rw [sp_tx] at h
    exact (hg z h).imp_right fun h => ⟨h.1.trans hna, h.2.trans hna⟩
  · exact hk.of_isClosed_subset
      ((isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_le hc.abs continuous_const))
      (fun _ h => ⟨h.1, h.2.trans (ha.trans ht.2).le⟩)
  · exact fun _ h e => (hp h (e.trans ha.le)).self_of_nhds.2.1
  · exact fun _ h e => (hp h (e.trans ha.le)).mono fun _ h => h.2.2

public theorem shell_compact {A : V 3 → ℝ} {k : ℕ∞ω} {hi : ℝ}
    (h : Radial k A hi) (a b d : ℝ) :
    IsCompact {p : V 4 | p 0 ∈ Icc a b ∧ |A (sp p)| ≤ d} :=
  compact_tx isCompact_Icc ((h.compact (-d)).of_isClosed_subset
    (isClosed_le h.cont.abs continuous_const) fun z hx => (abs_le.mp (show |A z| ≤ d from hx)).1)

/-- Recover the universal bounds on the graph from a covering trim. -/
public theorem full_covers {G : RadGraph} (hw : wide.Good) (hc : wide.Covers G) :
    Trim.full.Covers G := by
  intro t ht x hx
  have hb := hc t ht x hx
  exact ⟨hb.1, hb.2.trans_le (hw.bound ht hx).2⟩

public theorem makeRefOptAPI : RefOptAPI where
  trim {B k} hk G hb ho hg wide hw hw' := by
    let δ := min B.last (-B.lo)
    have hd : 0 < δ := lt_min ho.last_pos (neg_pos.mpr ho.lo_neg)
    have ht : δ ≤ B.last := min_le_left ..
    have hf : FrontLabel G ((B.A ∘ sp) ∘ tx 0) δ := by
      rw [show (B.A ∘ sp) ∘ tx 0 = B.A by ext; simp]
      exact ⟨hd, (hb.radial.of_le le_rfl hb.radial.one).mono (ht.trans hb.gap.le),
        ho.zero, full_covers hw hw', fun _ hp =>
          (hg.cd hp.1 hp.2).continuousAt.continuousWithinAt⟩
    refine opt_cut (ho.last_pos.trans hb.last_low) hw hw' hf
      (hb.radial.cont.comp continuous_sp)
      (fun _ _ hp => hp.trans_lt (ht.trans_lt hb.last_mid)) ?_
      (shell_compact hb.radial ..) ?_
    · intro z hz
      have he : B.lo ≤ -δ := le_neg.mpr (min_le_right ..)
      rw [Function.comp_apply, sp_tx]
      exact (hb.match_side (hz.trans hb.mid_hi)).imp_right fun h =>
        ⟨h.1.trans_le he, h.2.trans_le he⟩
    · intro p hp he
      have ht : B.A (sp p) < B.hi := he.trans_lt (ho.last_pos.trans hb.gap)
      have hc : ContDiffAt ℝ 2 (B.A ∘ sp) p :=
        ((hb.radial.cd ht.le).of_le (by exact_mod_cast hk)).comp p contDiff_sp.contDiffAt
      filter_upwards [hc.eventually (by decide), hb.vac ⟨hp, ht⟩, ho.optical p hp he]
        with q h1 h2 h3
      exact ⟨h2.sliced, h1, h3⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.makeRefOptAPI

/-! ### Cut at the stopping side -/

open scoped Matrix.Norms.Elementwise

lemma exit_wTime [Lor.PathTheory] {A : V 3 → ℝ} {p : V 4}
    (hc : ContDiffAt ℝ 1 A (sp p))
    (hg : ∀ᶠ q in 𝓝 p, Sliced (gm q) ∧ ContinuousAt gm q)
    (he : ExitAt A (gm p) p) :
    ∀ᶠ q in 𝓝 p, (Lor.ofSlice gm).WTimeAt (A ∘ sp) q := by
  have ht : (Lor.ofSlice gm).TemporalAt (A ∘ sp) p := by
    refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
      (hc.comp p contDiff_sp.contDiffAt), ?_⟩
    intro v hv hn
    rw [jac_mulVec]
    change 0 < fderiv ℝ (A ∘ sp) p v
    have hd : HasFDerivAt sp (spCLM 3) p := (spCLM 3).hasFDerivAt
    rw [((hc.differentiableAt one_ne_zero).hasFDerivAt.comp p hd).fderiv]
    exact he _ hv hn
  obtain ⟨U, hs, hu, hp⟩ := mem_nhds_iff.mp hg
  have hgu : (Lor.ofSlice gm).GoodOn U :=
    Lor.goodOn_ofSlice (fun _ hx => (hs hx).1)
      fun _ hx => (hs hx).2.continuousWithinAt
  rw [← hu.nhdsWithin_eq hp]
  exact (ht.eventually hgu hp).mono fun _ h => h.wTimeAt

lemma fixed_cut [Lor.PathTheory] {k j : ℕ} (hb : B.Ok 1 k)
    (he : IsLevel (fun _ => stop) B.A B.last)
    {m : ℕ → V 4 → Mat 4 4} (hm : Runs B 1 j m) :
    ∀ᶠ n in atTop, CutOK B (m n) B.Z Trim.full (B.A ∘ sp) B.last := by
  obtain ⟨ε, _, hε, -, -, hm⟩ := hm
  obtain ⟨h1, h2⟩ := labels_pair hb.radial hb.gap.le Trim.good_full he
  filter_upwards [hm] with n hn
  refine cut Trim.good_full hb.last_low (by simpa) (by simpa) (hb.radial.cont.comp continuous_sp)
    (fun _ _ h => h.trans_lt hb.last_mid) ?_ ?_
  · intro p hp he
    have hs : p ∈ B.slab 1 B.mid ε :=
      Base.box_subset hε ⟨hp, he.trans_lt hb.last_mid⟩
    refine exit_wTime ((hb.radial.cd (he.trans_le hb.gap.le)).of_le hb.radial.one)
      ?_ ((hn p hs).2.2 zero_lt_one he.ge)
    filter_upwards [(hb.slab_open ..).mem_nhds hs] with q hq
    have h := (hn q hq).1
    exact ⟨h.sliced, h.cd.continuousAt⟩
  · intro z hz
    rw [Function.comp_apply, sp_tx]
    exact (hb.match_side (hz.trans hb.mid_hi)).imp_right fun h =>
      ⟨h.1.trans_le hb.lo_le, h.2.trans_le hb.lo_le⟩

open scoped Assembly.Target in
public theorem fixedTrimsOK [Run] [Deck] [Mids] [DeckOK] [DeckStop] [MidsOK] [Lor.PathTheory] :
    @TrimsOK _ _ fixedLabels fixedTrims :=
  letI := fixedLabels
  letI := fixedTrims
  ⟨fixed_cut DeckOK.geom DeckStop.at_stop MidsOK.runs⟩

public theorem fixedTrimsFit [Deck] : @TrimsFit Crease.wideTrims fixedTrims :=
  letI := Crease.wideTrims
  letI := fixedTrims
  ⟨.of_forall fun _ => subset_rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Glue.fixedTrimsOK SmoothBranching.Glue.fixedTrimsFit

end Glue

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
