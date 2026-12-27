module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery.Table

/-! # The two fields

We prepare F, heading from p towards cusp-dependent targets q at
speed O(δ), and B, the gauge-preimage of O (truncated).
Both retain finite period; in particular we choose the targets so
as not to distinguish equivalent ends.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
open Set _root_.Filter Filter Topology MeasureTheory
open RS CAT
open scoped ENNReal NNReal
open RS.Modular
open scoped UpperHalfPlane

abbrev ht := arena.height

lemma ht_lt {τ : ℍ} {a : ℝ} (h : ht τ < a) : ∀ᶠ w in 𝓝 τ, ht w < a :=
  arena.continuous_height.continuousAt (gt_mem_nhds h)

lemma ht_gt {τ : ℍ} {a : ℝ} (h : a < ht τ) : ∀ᶠ w in 𝓝 τ, a < ht w :=
  arena.continuous_height.continuousAt (lt_mem_nhds h)

lemma clip_lo {a : ℝ} (ha : a ≤ 0) : clip a = 0 :=
  max_eq_left (le_trans (min_le_right ..) ha)

lemma clip_hi {a : ℝ} (ha : 1 ≤ a) : clip a = 1 := by
  unfold clip
  rw [min_eq_left ha, max_eq_right zero_le_one]

lemma clip_nonexp (a b : ℝ) : dist (clip a) (clip b) ≤ dist a b := by
  simpa using lipschitz_clip.dist_le_mul a b

lemma in_page {τ : ℍ} (hh : 2 ≤ ht τ) :
    ∃ i γ z, 2 ≤ Complex.im z ∧ page i γ z = τ := by
  have h : τ ∈ arena.tail (arena.bottom+1/2) :=
    (arena.mem_tail_iff le_rfl).mpr (by rw [law.bottom]; change _ < ht τ; linarith)
  obtain ⟨i,z,hz,γ,rfl⟩ := h
  refine ⟨i,γ,z,?_,rfl⟩
  rwa [ht, arena.height_smul, arena.height_tube i (by linarith), max_eq_right hz.le] at hh


variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
namespace Ready

variable {G : ℍ → X → Y} {p o : X} {O : Y} {δ L : ℝ}
  (h : Ready G p o O δ L) {i j : arena.Cusp} {γ σ : group} {τ : ℍ}
  {K : Subgroup group}

include h in
lemma length_pos : 0 < L := zero_lt_one.trans_le h.one_le

def Pred (_h : Ready G p o O δ L) (i : arena.Cusp) (γ : group) (q : X) : Prop :=
  dist p q ≤ δ*L ∧ dist o q ≤ δ*L ∧ dist p q ^ 2 ≤ dist o q ^ 2 + δ*L ∧
    ∀ z : ℂ, z.im ∈ Icc (L+2) (L+3) → dist (G (page i γ z) q) O ≤ δ

def target (i : arena.Cusp) (γ : group) : X :=
  @Classical.epsilon X ⟨p⟩ (h.Pred i γ)

lemma tar (i : arena.Cusp) (γ : group) : h.Pred i γ (h.target i γ) :=
  Classical.epsilon_spec (h.cusp i γ)

/-- The target only depends on the end: an overlap of pages implies they
parameterize the same collar, up to horizontal translation. -/
private lemma transport {z w : ℂ} (hz : arena.bottom < z.im) (hw : arena.bottom < w.im)
    (e : page i γ z = page j σ w)
    {q : X} (hq : h.Pred j σ q) : h.Pred i γ q := by
  obtain ⟨ha,hb,hc,hd⟩ := hq
  refine ⟨ha,hb,hc,fun u hu => ?_⟩
  obtain ⟨rfl,n,_,hn⟩ := (arena.tube_eq hz hw i j (σ⁻¹*γ)).mp
    (by rw [mul_smul, inv_smul_eq_iff]; exact e)
  have hu' := bot_lt (show 2 ≤ u.im by linarith [hu.1,h.length_pos])
  have he : page i γ u = page i σ (u + n * arena.width i) := by
    rw [page, page, ← arena.delta_tube i hu' n, ← hn, ← mul_smul]
    simp
  rw [he]
  apply hd
  simpa using hu

def Q (τ : ℍ) : X :=
  @Classical.epsilon X ⟨p⟩ fun q =>
    ∀ i γ (z : ℂ), arena.bottom < z.im → page i γ z = τ → q = h.target i γ

lemma Q_page {z : ℂ} (hz : arena.bottom < z.im) :
    h.Q (page i γ z) = h.target i γ := by
  have hex : ∃ q, ∀ j σ (w : ℂ), arena.bottom < w.im →
      page j σ w = page i γ z → q = h.target j σ := by
    refine ⟨h.target i γ, fun j σ w hw e => ?_⟩
    have : h.Pred i γ = h.Pred j σ := by
      ext q
      exact ⟨h.transport hw hz e, h.transport hz hw e.symm⟩
    rw [target, target, this]
  exact Classical.epsilon_spec hex i γ z hz rfl

lemma target_mul (hp : IsPeriod K G) (hσ : σ ∈ K) :
    h.target i (σ * γ) = h.target i γ := by
  have : h.Pred i (σ*γ) = h.Pred i γ := by
    unfold Pred page
    simp_rw [mul_smul, hp σ hσ]
  rw [target, target, this]

lemma ev_Q (hh : 2 ≤ ht τ) :
    ∀ᶠ w in 𝓝 τ, h.Q w = h.Q τ := by
  obtain ⟨i,γ,z,hz,rfl⟩ := in_page hh
  rw [← (ét_page i γ (bot_lt hz)).map_nhds_eq, eventually_map, h.Q_page (bot_lt hz)]
  have : ∀ᶠ u in 𝓝 z, arena.bottom < u.im :=
    Complex.continuous_im.continuousAt (lt_mem_nhds (bot_lt hz))
  exact this.mono fun _ hu => h.Q_page hu

/-- Geodesic ramp. -/
def F (τ : ℍ) : X := mix ((ht τ - 2)/L) p (h.Q τ)

lemma F_lo (hh : ht τ ≤ 2) : h.F τ = p := by
  rw [F, ← mix_clip, clip_lo
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) h.length_pos.le), mix_zero]

lemma F_hi (hh : L+2 ≤ ht τ) : h.F τ = h.Q τ := by
  have : 1 ≤ (ht τ - 2) / L := (le_div_iff₀ h.length_pos).mpr (by linarith)
  rw [F, ← mix_clip, clip_hi this, mix_one]

lemma perF (hp : IsPeriod K G) : IsPeriod K h.F := by
  intro σ hσ τ
  have hh : ht (σ • τ) = ht τ := arena.height_smul ..
  rcases le_total (ht τ) 2 with hl|hu
  · rw [h.F_lo hl, h.F_lo (hh.trans_le hl)]
  rw [F, F, hh]
  obtain ⟨i,γ,z,hz,rfl⟩ := in_page hu
  have he : σ • page i γ z = page i (σ*γ) z := (mul_smul ..).symm
  rw [he, h.Q_page (bot_lt hz), h.Q_page (bot_lt hz), h.target_mul hp hσ]

lemma regF : arena.Reg h.F := by
  obtain ⟨K,_,_,hp⟩ := h.period
  apply arena.reg_of_locally_constant_tail (h:=L+2) _ (h.perF hp).finPeriod
  · intro τ hx
    have hh : L+2 < ht τ :=
      not_le.mp (fun hh => (height_low (by linarith [h.one_le]) τ).mp hh hx)
    filter_upwards [ht_gt hh, h.ev_Q (by linarith [h.one_le])] with w hw he
    rw [h.F_hi hh.le, h.F_hi hw.le, he]
  · intro τ
    rcases lt_or_ge (ht τ) 2 with hl|hu
    · exact niceAt_const.congr ((ht_lt hl).mono fun _ hw => (h.F_lo hw.le).symm)
    have hQ : NiceAt h.Q τ :=
      niceAt_const.congr ((h.ev_Q hu).mono fun _ hw => hw.symm)
    have ht : NiceAt (fun τ => (ht τ - 2)/L) τ := by
      simp_rw [div_eq_mul_inv]
      exact ((arena.nice_height τ).sub niceAt_const).mul niceAt_const
    exact ht.mix niceAt_const hQ

lemma F_end {z : ℂ} (hz : L+2 ≤ z.im) :
    h.F (page i γ z) = h.target i γ := by
  have hz' : 2 ≤ z.im := by linarith [h.one_le]
  rw [h.F_hi (hz.trans_eq (height_page _ _ hz').symm), h.Q_page (bot_lt hz')]

lemma F_vert {z w : ℂ} (hz : 2 ≤ z.im) (hw : 2 ≤ w.im) :
    dist (h.F (page i γ z)) (h.F (page i γ w)) ≤
      dist p (h.target i γ) / L * dist z.im w.im := by
  rw [F,F,h.Q_page (bot_lt hz), h.Q_page (bot_lt hw), ht,
    height_page _ _ hz, height_page _ _ hw,
    ← mix_clip, ← mix_clip ((w.im - 2)/L),
    dist_mix_mix (clip_mem _) (clip_mem _), ← Real.dist_eq]
  apply (mul_le_mul_of_nonneg_right (clip_nonexp ..) dist_nonneg).trans
  rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
    abs_div, abs_of_pos h.length_pos, ← Real.dist_eq]
  exact le_of_eq (by ring)

lemma near_F {H : ℝ} (hH : 2 ≤ H) (hh : ht τ ≤ H) :
    dist (h.F τ) p ≤ H * δ := by
  rcases le_total (ht τ) 2 with hl|hu
  · rw [h.F_lo hl, dist_self]
    exact mul_nonneg (by linarith) h.pos.le
  obtain ⟨i,γ,z,hz,rfl⟩ := in_page hu
  rw [ht, height_page i γ hz] at hh
  let w : ℂ := ⟨0,2⟩
  have hw : 2 ≤ w.im := le_rfl
  have e : h.F (page i γ w) = p := h.F_lo (height_page _ _ hw).le
  calc
    _ ≤ dist p (h.target i γ) / L * dist z.im w.im := by
      simpa only [e] using h.F_vert (i:=i) (γ:=γ) hz hw
    _ ≤ δ * H := by
      apply mul_le_mul ((div_le_iff₀ h.length_pos).mpr (h.tar ..).1) _ dist_nonneg h.pos.le
      change dist z.im 2 ≤ H
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz)]
      linarith
    _ = _ := mul_comm ..

include h in
lemma iso (τ : ℍ) : Isometry (G τ) := by
  obtain ⟨_,hu,hg⟩ := h.gauge τ
  exact hg.isometry τ (mem_of_mem_nhds hu)

/-- A choice of preimage, valid over the truncated part. -/
def pre (_h : Ready G p o O δ L) (τ : ℍ) :=
  @Classical.epsilon X ⟨o⟩ (fun x => G τ x = O)

lemma G_pre (hh : ht τ ≤ L+6) : G τ (h.pre τ) = O :=
  Classical.epsilon_spec (h.range τ ((height_low (by linarith [h.one_le]) τ).mp hh))

lemma nice_pre (hh : ht τ < L+6) : NiceAt h.pre τ := by
  obtain ⟨u, hu, hg⟩ := h.gauge τ
  obtain ⟨N,hn⟩ := hg.lip
  rw [niceAt_iff_lipAt]
  refine ⟨N, u ∩ {z | ht z < L+6}, inter_mem hu (ht_lt hh),
    LipschitzOnWith.of_dist_le_mul (fun z hz w hw => ?_)⟩
  rw [← (h.iso w).dist_eq, h.G_pre (le_of_lt hw.2)]
  rw [dist_comm]
  simpa only [h.G_pre (le_of_lt hz.2)] using
    (hn (h.pre z)).dist_le_mul z hz.1 w hw.1

include h in
lemma nice_gauge {f : ℍ → X} (hf : NiceAt f τ) :
    NiceAt (fun z => G z (f z)) τ := by
  obtain ⟨u, hu, hg⟩ := h.gauge τ
  obtain ⟨N,hn⟩ := hg.lip
  obtain ⟨M,v,hv,hm⟩ := niceAt_iff_lipAt.mp hf
  rw [niceAt_iff_lipAt]
  refine ⟨M+N, u ∩ v, inter_mem hu hv,
    LipschitzOnWith.of_dist_le_mul (fun z hz w hw => ?_)⟩
  refine (dist_triangle _ (G z (f w)) _).trans ?_
  rw [(h.iso z).dist_eq, NNReal.coe_add, add_mul]
  exact add_le_add (hm.dist_le_mul z hz.2 w hw.2)
    ((hn (f w)).dist_le_mul z hz.1 w hw.1)

/-- The preimage field with truncation. -/
def B (τ : ℍ) := mix (ht τ - (L+4)) (h.pre τ) o

lemma G_B (hh : ht τ ≤ L+4) : G τ (h.B τ) = O := by
  rw [B, ← mix_clip, clip_lo (sub_nonpos.mpr hh), mix_zero, h.G_pre (by linarith)]

lemma B_hi (hh : L+5 < ht τ) : h.B τ = o := by
  rw [B, ← mix_clip, clip_hi (by linarith), mix_one]

lemma perB (hp : IsPeriod K G) : IsPeriod K h.B := by
  intro γ hγ τ
  unfold B pre ht
  rw [arena.height_smul, hp γ hγ]

lemma regB : arena.Reg h.B := by
  obtain ⟨K,_,_,hp⟩ := h.period
  apply arena.reg_of_locally_constant_tail (h:=L+5) _ (h.perB hp).finPeriod
  · intro τ hx
    have hh : L+5 < ht τ :=
      not_le.mp (fun hh => (height_low (by linarith [h.one_le]) τ).mp hh hx)
    filter_upwards [ht_gt hh] with w hw
    rw [h.B_hi hh, h.B_hi hw]
  · intro τ
    rcases lt_or_ge (L+5) (ht τ) with hu|hl
    · exact niceAt_const.congr ((ht_gt hu).mono fun _ hw => (h.B_hi hw).symm)
    exact ((arena.nice_height τ).sub niceAt_const).mix
      (h.nice_pre (by linarith)) niceAt_const

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
