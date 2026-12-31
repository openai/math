module

public import OAI.Geometry.PlaneColoring.Cover.BeamTransfer
public import OAI.Geometry.PlaneColoring.Cover.BeamArcs

/-!
# Probe lemma
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

private theorem bulb (he : ∀ᶠ z in beam x t, H.M z ⊆ p) :
    ∃ S ∈ beam x t, IsPreconnected S ∧ x ∈ S ∧ ∀ z ∈ S, z = x ∨ H.M z ⊆ p := by
  obtain ⟨ε, hε, hs⟩ := (beam_basis x t).eventually_iff.mp he
  refine ⟨insert x (sector x t ε), mem_of_superset (sector_mem_beam x t hε) (subset_insert ..),
    (isPreconnected_sector x t ε).subset_closure (subset_insert ..)
      (insert_subset (vertex_mem_closure_sector x t hε) subset_closure),
    mem_insert _ _, ?_⟩
  rintro z (rfl|hz)
  · left; rfl
  · right; exact hs hz

private theorem two_bulbs (he : ∃ t, H.Binary x p t) (hd : dist x y = 1) :
    ∃ S, IsPreconnected S ∧ (∀ z ∈ S, z = x ∨ H.M z ⊆ p) ∧
      (∃ z ∈ S, dist z y < 1) ∧ (∃ z ∈ S, 1 < dist z y) := by
  obtain ⟨t, ht⟩ := he
  have hn : ‖y-x‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
  obtain ⟨u, hu, hne⟩ :=
    ((ht.eventually.filter_mono nhdsWithin_le_nhds).and (avoid_orth t hn)).exists
  have hex : ∃ l r, (∀ᶠ z in beam x l, H.M z ⊆ p) ∧ (∀ᶠ z in beam x r, H.M z ⊆ p) ∧
      0 < ⟪ray l, y-x⟫_ℝ ∧ ⟪ray r, y-x⟫_ℝ < 0 := by
    rcases lt_or_gt_of_ne hne.symm with h|h
    · exact ⟨_, _, hu.1, hu.2, h, by rwa [ray_add_three, inner_neg_left, neg_lt_zero]⟩
    · exact ⟨_, _, hu.2, hu.1, by rwa [ray_add_three, inner_neg_left, neg_pos], h⟩
  obtain ⟨l,r,hl,hr,hd₁,hd₂⟩ := hex
  obtain ⟨L,hL,hLc,hLx,hLp⟩ := bulb hl
  obtain ⟨R,hR,hRc,hRx,hRp⟩ := bulb hr
  obtain ⟨z,hz,hz'⟩ := ((eventually_mem_set.mpr hL).and (dist_closer hd hd₁)).exists
  obtain ⟨w,hw,hw'⟩ := ((eventually_mem_set.mpr hR).and (dist_farther hd hd₂)).exists
  exact ⟨L ∪ R, IsPreconnected.union x hLx hRx hLc hRc,
    fun z hm => hm.elim (hLp z) (hRp z), ⟨z, .inl hz, hz'⟩, w, .inr hw, hw'⟩

theorem R.probe (h : H.R x a b) (hd : dist x y = 1) :
    ∀ᶠ z in 𝓝 y, H.Edge z a b → dist x z = 1 := by
  obtain ⟨S, hc, hs, ⟨l,hl,hl'⟩, r, hr, hr'⟩ := two_bulbs h.binary hd
  filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually (gt_mem_nhds hl'),
    (continuous_const.dist continuous_id).continuousAt.eventually (lt_mem_nhds hr')]
    with z hz hz' he
  have hi : (1:ℝ) ∈ Icc (dist l z) (dist r z) := ⟨le_of_lt hz, le_of_lt hz'⟩
  obtain ⟨w, hw, hwz⟩ := hc.intermediate_value hl hr (f := fun w => dist w z) (by fun_prop) hi
  rcases hs _ hw with rfl|hsub
  · exact hwz
  · exact (he.live.2 w ((dist_comm z w).trans hwz) hsub).elim

private theorem R.probe_circle (h : H.R x a b) (hd : dist x y = 1) :
    ∃ V ∈ 𝓝 y, ∀ K : Set ℂ, IsCompact K → IsPreconnected K → K.Nontrivial →
      K ⊆ V → K ⊆ H a ∩ H b → K ⊆ Metric.sphere x 1 := by
  refine ⟨_, h.probe hd, ?_⟩
  intro K hk hc hnt hV hs z hz
  rw [Metric.mem_sphere, dist_comm]
  exact hV hz (H.edge_of_presubset h.1 hk hc hnt hs hz)

theorem R.arcs (h : H.R x a b) (he : H.Edge (x + ray t) a b) :
    ∃ᶠ s in 𝓝 t, ∃ p, H.Reading x s p ∧ a ∈ p ∧ b ∈ p := by
  apply freq_read_of_arcs
  intro U hU
  obtain ⟨V,hV,hv⟩ := h.probe_circle (dist_add_ray x t)
  obtain ⟨K,hk,hc,hnt,hkuv,hs⟩ := he.exists_continuum (inter_mem hU hV)
  obtain ⟨hu,hv'⟩ := subset_inter_iff.mp hkuv
  exact ⟨K,hc,hnt,hu,hv K hk hc hnt hv' hs,hs⟩

theorem R.unique (h : H.R x a b) (hd : dist x y = 1) (he : H.Edge y a b)
    (hz : H.R z a b) (hd' : dist z y = 1) : x = z := by
  obtain ⟨U,hU,hu⟩ := h.probe_circle hd
  obtain ⟨V,hV,hv⟩ := hz.probe_circle hd'
  obtain ⟨K,hk,hc,hnt,hkuv,hs⟩ := he.exists_continuum (inter_mem hU hV)
  obtain ⟨hu',hv'⟩ := subset_inter_iff.mp hkuv
  exact circle_center_unique hc hnt (hu K hk hc hnt hu' hs) (hv K hk hc hnt hv' hs)

theorem O.on_circle (h : H.O (x + ray t) a b)
    (hw : ∃ᶠ s in 𝓝 t, ∃ p, H.Reading x s p ∧ a ∈ p ∧ b ∈ p) : H.R x a b := by
  obtain ⟨-, -, y, hd, hr⟩ := h
  suffices x = y by rwa [this]
  rw [dist_comm] at hd
  obtain ⟨V,hV,hv⟩ := hr.probe_circle hd
  have he : ∀ᶠ s in 𝓝 t, x + ray s ∈ V := (continuous_const.add continuous_ray).continuousAt hV
  obtain ⟨s,⟨p,hp,ha,hb⟩,hs⟩ := (hw.and_eventually (eventually_eventually_nhds.mpr he)).exists
  have hu : ∀ᶠ u in 𝓝 s, x + ray u ∈ V ∩ (H a ∩ H b) := by
    filter_upwards [hp.eventually, hs] with u hu hus
    rw [← hu.eq] at ha hb
    exact ⟨hus,H.mem_M.mp ha,H.mem_M.mp hb⟩
  obtain ⟨K,hk,hc,hnt,hku,-,hkd⟩ := arc_continuum hu
  obtain ⟨hv',hs'⟩ := subset_inter_iff.mp hku
  exact circle_center_unique hc hnt hkd (hv K hk hc hnt hv' hs')

end OAI.Geometry.PlaneColoring.Cover
