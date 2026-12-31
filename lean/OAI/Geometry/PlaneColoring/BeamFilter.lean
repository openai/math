module

public import Mathlib.Analysis.Normed.Module.Normalize

public import OAI.Geometry.PlaneColoring.LocalPalettes
public import OAI.Geometry.PlaneColoring.PolarInnerProduct

/-!
# Beam filter and sectors

-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring

/-- Open sector at x. -/
def sector (x : ℂ) (t ε : ℝ) : Set ℂ :=
  {y | ∃ r ∈ Ioo 0 ε, ∃ s ∈ Ioo (t - ε) (t + ε), y = x + r • ray s}

variable (x : ℂ) (t : ℝ)

instance : (beam x t).NeBot := by unfold beam; infer_instance

lemma beam_basis : (beam x t).HasBasis (0 < ·) (sector x t) := by
  unfold beam
  refine (((nhdsGT_basis 0).prod Metric.nhds_basis_ball).map _).to_hasBasis ?_ ?_
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro _ ⟨r, ⟨hr₁, hr₂⟩, s, hs, rfl⟩
    rw [← Real.ball_eq_Ioo] at hs
    exact ⟨⟨r,s⟩, ⟨⟨hr₁, lt_min_iff.mp hr₂ |>.1⟩, Metric.ball_subset_ball (min_le_right ..) hs⟩, rfl⟩
  · intro ε hε
    refine ⟨⟨ε, ε⟩, ⟨hε, hε⟩, ?_⟩
    rintro _ ⟨⟨r,s⟩, ⟨hr, (hs : s ∈ Metric.ball t ε)⟩, rfl⟩
    rw [Real.ball_eq_Ioo] at hs
    exact ⟨r, hr, s, hs, rfl⟩

lemma isPreconnected_sector (ε : ℝ) : IsPreconnected (sector x t ε) := by
  have he : sector x t ε =
      (fun p : ℝ × ℝ => x + p.1 • ray p.2) '' (Ioo 0 ε ×ˢ Ioo (t - ε) (t + ε)) := by
    ext y
    constructor
    · rintro ⟨r, hr, s, hs, rfl⟩
      exact ⟨⟨r,s⟩, ⟨hr, hs⟩, rfl⟩
    · rintro ⟨⟨r,s⟩, ⟨hr,hs⟩, rfl⟩
      exact ⟨r, hr, s, hs, rfl⟩
  rw [he]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

lemma beam_le_nhds : beam x t ≤ 𝓝 x := by
  change Tendsto (fun p : ℝ × ℝ => x + p.1 • ray p.2) (𝓝[>] 0 ×ˢ 𝓝 t) (𝓝 x)
  have : Tendsto (fun p : ℝ × ℝ => x + p.1 • ray p.2) (𝓝[>] 0 ×ˢ 𝓝 t)
      (𝓝 (x + (0 : ℝ) • ray t)) :=
    tendsto_const_nhds.add ((tendsto_fst.mono_right nhdsWithin_le_nhds).smul
      (continuous_ray.continuousAt.tendsto.comp tendsto_snd))
  simpa only [zero_smul, add_zero] using this

lemma sector_mem_beam {ε : ℝ} (hε : 0 < ε) : sector x t ε ∈ beam x t :=
  (beam_basis x t).mem_of_mem hε

lemma vertex_mem_closure_sector {ε : ℝ} (hε : 0 < ε) : x ∈ closure (sector x t ε) := by
  have he : ∀ᶠ y in beam x t, y ∈ sector x t ε := sector_mem_beam x t hε
  exact mem_closure_iff_frequently.mpr (he.frequently.filter_mono (beam_le_nhds x t))

local notation "N" => NormedSpace.normalize

lemma tendsto_normalize_beam :
    Tendsto (fun y => N (y - x)) (beam x t) (𝓝 (ray t)) := by
  rw [beam, tendsto_map'_iff]
  refine (continuous_ray.continuousAt.tendsto.comp tendsto_snd).congr' ?_
  have he : ∀ᶠ p in (𝓝[>] (0:ℝ) ×ˢ 𝓝 t), (p : ℝ × ℝ).1 ∈ Ioi 0 :=
    tendsto_fst self_mem_nhdsWithin
  filter_upwards [he] with p hp
  change ray p.2 = N (x + p.1 • ray p.2 - x)
  rw [add_sub_cancel_left, NormedSpace.normalize_smul_of_pos hp,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_ray _)]

variable {x t} {ι : Type*} {l : Filter ι} {f : ι → ℂ}

private lemma eventually_ne_aux (hn : Tendsto (fun i => N (f i - x)) l (𝓝 (ray t))) :
    ∀ᶠ i in l, f i ≠ x := by
  filter_upwards [hn.eventually (eventually_ne_nhds (ray_ne_zero t))] with i hi
  exact sub_ne_zero.mp ((NormedSpace.normalize_eq_zero_iff _).not.mp hi)

lemma beam_le_nhdsNE (x t) : beam x t ≤ 𝓝[≠] x :=
  tendsto_id'.mp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_id'.mpr (beam_le_nhds x t), eventually_ne_aux (tendsto_normalize_beam x t)⟩)

lemma eventually_ray_of_tendsto_normalize
    (hn : Tendsto (fun i => N (f i - x)) l (𝓝 (ray t))) {S : Set ℝ} (hS : S ∈ 𝓝 t) :
    ∀ᶠ i in l, ∃ s ∈ S, f i = x + ‖f i - x‖ • ray s := by
  have hm : Tendsto (fun i => N (f i - x)) l (map ray (𝓝 t)) := by
    rw [map_ray_nhds, tendsto_nhdsWithin_iff]
    exact ⟨hn, (eventually_ne_aux hn).mono fun _ hi =>
      NormedSpace.norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hi)⟩
  have : ∀ᶠ z in map ray (𝓝 t), z ∈ ray '' S :=
    show ∀ᶠ s in 𝓝 t, ray s ∈ ray '' S from
      (eventually_mem_set.mpr hS).mono fun s hs => ⟨s, hs, rfl⟩
  filter_upwards [hm.eventually this] with i hi
  obtain ⟨s, hs, he⟩ := hi
  exact ⟨s, hs, by rw [he, NormedSpace.norm_smul_normalize, add_sub_cancel]⟩

lemma tendsto_beam_iff :
    Tendsto f l (beam x t) ↔
      Tendsto f l (𝓝 x) ∧ Tendsto (fun i => N (f i - x)) l (𝓝 (ray t)) := by
  constructor
  · exact fun h => ⟨h.mono_right (beam_le_nhds x t), (tendsto_normalize_beam x t).comp h⟩
  rintro ⟨hf, hn⟩
  rw [(beam_basis x t).tendsto_right_iff]
  intro ε hε

  have hi : Ioo (t - ε) (t + ε) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [(Metric.tendsto_nhds.mp hf) ε hε, eventually_ne_aux hn,
    eventually_ray_of_tendsto_normalize hn hi] with i hd he hs
  rw [dist_eq_norm] at hd
  exact ⟨‖f i - x‖, ⟨norm_pos_iff.mpr (sub_ne_zero.mpr he), hd⟩, hs⟩

lemma beam_eq_comap (x : ℂ) (t : ℝ) :
    beam x t = comap (fun y => (y, N (y - x))) (𝓝 (x, ray t)) := by
  apply le_antisymm
  · exact map_le_iff_le_comap.mp ((tendsto_id'.mpr (beam_le_nhds x t)).prodMk_nhds
      (tendsto_normalize_beam x t))
  · rw [← tendsto_id', tendsto_beam_iff]
    rw [nhds_prod_eq]
    have h := tendsto_comap (f := fun y => (y, N (y - x))) (x := 𝓝 x ×ˢ 𝓝 (ray t))
    exact ⟨h.fst, h.snd⟩

lemma beam_congr_ray {s : ℝ} (h : ray s = ray t) : beam x s = beam x t := by
  rw [beam_eq_comap, beam_eq_comap, h]

lemma isOpen_sector (x : ℂ) (t ε : ℝ) : IsOpen (sector x t ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨r, hr, s, hs, h⟩
  have he : y - x = r • ray s := by rw [h, add_sub_cancel_left]
  have hd : ‖y - x‖ = r := by
    rw [he, norm_smul, norm_ray, mul_one, Real.norm_of_nonneg hr.1.le]

  have fd : ContinuousAt (fun z => ‖z - x‖) y := by fun_prop
  have fn : ContinuousAt (fun z => N (z - x)) y :=
    (fd.inv₀ (by dsimp; rw [hd]; exact hr.1.ne')).smul (by fun_prop)
  unfold ContinuousAt at fn fd
  dsimp only at fn fd
  rw [hd] at fd
  rw [he, NormedSpace.normalize_smul_of_pos hr.1,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_ray _)] at fn
  filter_upwards [fd.eventually (isOpen_Ioo.eventually_mem hr),
    eventually_ray_of_tendsto_normalize (f := id) fn (isOpen_Ioo.mem_nhds hs)] with z hz hs'
  exact ⟨_, hz, hs'⟩

end OAI.Geometry.PlaneColoring
