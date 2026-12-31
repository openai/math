module

public import OAI.Geometry.PlaneColoring.Cover.BeamTangents
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Circles, continua, reading arcs
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

variable {K : Set ℂ}

theorem arc_continuum {U : Set ℂ} (h : ∀ᶠ s in 𝓝 t, x + ray s ∈ U) :
    ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ K.Nontrivial ∧ K ⊆ U ∧
      x + ray t ∈ K ∧ K ⊆ Metric.sphere x 1 := by
  obtain ⟨u, htu, hlt, hu⟩ : ∃ u, t < u ∧ u < t+6 ∧ ∀ s ∈ Icc t u, x + ray s ∈ U := by
    obtain ⟨⟨l,r⟩, ⟨hl,hr⟩, hs⟩ := (nhds_basis_Ioo t).eventually_iff.mp h
    obtain ⟨u, htu, hu⟩ := exists_between (lt_min hr (show t < t+6 by linarith))
    obtain ⟨hur, hlt⟩ := lt_min_iff.mp hu
    exact ⟨u, htu, hlt, fun s hs' => hs ⟨hl.trans_le hs'.1, hs'.2.trans_lt hur⟩⟩
  let K := (fun s => x + ray s) '' Icc t u
  have hf : Continuous (fun s => x + ray s) := continuous_const.add continuous_ray
  have ht : x + ray t ∈ K := mem_image_of_mem _ (left_mem_Icc.mpr htu.le)
  have hr : x + ray u ∈ K := mem_image_of_mem _ (right_mem_Icc.mpr htu.le)
  refine ⟨K, isCompact_Icc.image hf, isPreconnected_Icc.image _ hf.continuousOn,
    ⟨_, ht, _, hr, ?_⟩, image_subset_iff.mpr hu, ht, ?_⟩
  · exact fun he => htu.ne (ray_inj (abs_lt.mpr ⟨by linarith, by linarith⟩)
      (add_left_cancel he))
  · rintro _ ⟨s,-,rfl⟩
    exact dist_add_ray' x s

theorem eventually_angle_lift {U : Set ℝ} (hU : U ∈ 𝓝 t) (x : ℂ) :
    ∀ᶠ z in 𝓝 (x + ray t), dist z x = 1 → ∃ s ∈ U, z = x + ray s := by
  have hr : ∀ᶠ w in map ray (𝓝 t), ∃ s ∈ U, w = ray s :=
    eventually_map.mpr ((eventually_mem_set.mpr hU).mono fun s hs => ⟨s, hs, rfl⟩)
  rw [map_ray_nhds, eventually_nhdsWithin_iff] at hr
  have hd : Tendsto (fun z => z-x) (𝓝 (x + ray t)) (𝓝 (ray t)) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 (x + ray t))).sub
      (tendsto_const_nhds (x := x))
  filter_upwards [hd.eventually hr] with z hz he
  rw [dist_eq_norm] at he
  obtain ⟨s,hs,hs'⟩ := hz he
  exact ⟨s, hs, by rw [← hs', add_sub_cancel]⟩

theorem freq_read_of_arcs
    (h : ∀ V ∈ 𝓝 (x + ray t), ∃ K, IsPreconnected K ∧ Set.Nontrivial K ∧ K ⊆ V ∧
      K ⊆ Metric.sphere x 1 ∧ K ⊆ H a ∩ H b) :
    ∃ᶠ s in 𝓝 t, ∃ p, H.Reading x s p ∧ a ∈ p ∧ b ∈ p := by
  rw [frequently_nhds_iff]
  intro U ht hU
  obtain ⟨K, hc, hnt, hV, hd, hk⟩ := h _ (eventually_angle_lift (hU.mem_nhds ht) x)
  obtain ⟨u, hu⟩ := ray_relInterior hc hnt hd
  obtain ⟨s, hs, hz⟩ := ((H.frequently_regular x u).and_eventually hu).exists
  obtain ⟨v, hv, he⟩ := hV hz (hd hz)
  exact ⟨v, hv, _, hs.reading.congr_ray (add_left_cancel he.symm),
    H.mem_M.mpr (hk hz).1, H.mem_M.mpr (hk hz).2⟩

end OAI.Geometry.PlaneColoring.Cover
