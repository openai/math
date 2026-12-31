module

public import OAI.Geometry.PlaneColoring.Cover.BlockerProperties
public import OAI.Geometry.PlaneColoring.PolarArc
import Mathlib.Topology.Perfect

/-!
# Straddle Rule, arc contacts and basic liveness

-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

variable (H : Cover) {x y : ℂ} {a b c : Color} {K L U : Set ℂ} {p : Palette} {s t : ℝ}

lemma interior_dist_ne (hx : x ∈ interior (H a)) (hy : y ∈ H a) : dist x y ≠ 1 := by
  have ht : Tendsto (fun z => x - y + z) (𝓝 y) (𝓝 x) := by
    simpa only [id_eq, sub_add_cancel] using
      (tendsto_const_nhds (x := x-y)).add (tendsto_id (x := 𝓝 y))
  obtain ⟨z, hz, hz'⟩ := ((H.frequently_interior hy).and_eventually
    (ht.eventually (isOpen_interior.eventually_mem hx))).exists
  simpa only [dist_eq_norm, add_sub_cancel_right] using H.proper hz' hz

/-- Distances to a connected subset of a color cannot straddle one
when measured from that same color. -/
lemma straddle (h : IsPreconnected K) (hK : K ⊆ H a)
    (h₁ : ∃ z ∈ K, dist x z < 1) (h₂ : ∃ z ∈ K, 1 < dist x z) : x ∉ H a := by
  intro hx
  obtain ⟨y, hy, hlt⟩ := h₁
  obtain ⟨z, hz, hgt⟩ := h₂
  have hlt' : ∀ᶠ w in 𝓝 x, dist w y < 1 :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hlt
  have hgt' : ∀ᶠ w in 𝓝 x, 1 < dist w z :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hgt
  obtain ⟨w, hw, hwy, hwz⟩ :=
    ((H.frequently_interior hx).and_eventually (hlt'.and hgt')).exists
  obtain ⟨_, hv, he⟩ := h.intermediate_value hy hz
    (show ContinuousOn (dist w) K from (continuous_const.dist continuous_id).continuousOn)
    ⟨hwy.le, hwz.le⟩
  exact H.interior_dist_ne hw (hK hv) he

lemma dist_le_one (h : IsPreconnected K) (hK : K ⊆ H a) (hx : x ∈ K) (hy : y ∈ K) :
    dist x y ≤ 1 := le_of_not_gt fun hgt =>
  H.straddle h hK ⟨x, hx, by simp⟩ ⟨y, hy, hgt⟩ (hK hx)

lemma component_compact (a : Color) (x : ℂ) :
    IsCompact (connectedComponentIn (H a) x) := by
  by_cases hx : x ∈ H a
  · rw [Metric.isCompact_iff_isClosed_bounded, Metric.isBounded_iff]
    constructor
    · rw [connectedComponentIn_eq_image hx]
      exact (H.closed a).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    · exact ⟨1, fun _ hu _ hv => H.dist_le_one isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) hu hv⟩
  · rw [connectedComponentIn_eq_empty hx]
    exact isCompact_empty

/-- Two connected sets of a color are 'near' or 'far' as wholes. -/
lemma dist_dichotomy (h : IsPreconnected K) (hK : K ⊆ H a)
    (g : IsPreconnected L) (hL : L ⊆ H a) :
    (∀ x ∈ K, ∀ y ∈ L, dist x y ≤ 1) ∨ (∀ x ∈ K, ∀ y ∈ L, 1 ≤ dist x y) := by
  by_contra! hn
  obtain ⟨⟨u, hu, y, hy, hgt⟩, x, hx, v, hv, hlt⟩ := hn
  let A := Metric.ball v 1 ∩ K
  let B := {y | 1 < dist u y} ∩ L
  have unit : ∀ p ∈ A, ∀ q ∈ B, dist p q = 1 := by
    rintro p ⟨hpv, hp⟩ q ⟨(huq : 1 < dist u q), hq⟩
    refine le_antisymm ?_ ?_
    · exact le_of_not_gt fun hf => H.straddle g hL ⟨v, hv, hpv⟩ ⟨q, hq, hf⟩ (hK hp)
    · rw [dist_comm] at huq ⊢
      exact le_of_not_gt fun hf => H.straddle h hK ⟨p, hp, hf⟩ ⟨u, hu, huq⟩ (hL hq)
  have hxy := unit x ⟨hlt,hx⟩ y ⟨hgt,hy⟩
  have hnK : K.Nontrivial := ⟨x, hx, u, hu, by rintro rfl; exact hgt.ne' hxy⟩
  have hnL : L.Nontrivial := ⟨y, hy, v, hv, by rintro rfl; exact hlt.ne hxy⟩
  have hA : A.Infinite := .of_accPt ((h.preperfect_of_nontrivial hnK x hx).nhds_inter
    (Metric.isOpen_ball.mem_nhds hlt))
  have hB : B.Infinite := .of_accPt ((g.preperfect_of_nontrivial hnL y hy).nhds_inter
    ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).mem_nhds hgt))
  obtain ⟨p, hp, q, hq, hne⟩ := hB.nontrivial
  exact hA ((sphere_inter_finite hne 1 1).subset
    (fun z hz => ⟨unit z hz p hp, unit z hz q hq⟩))

lemma arc_radial_general {r : ℝ} (hr : r ≠ 0)
    (h : ∀ᶠ s in 𝓝 t, a ∈ H.M (x + r • ray s))
    (hy : a ∈ H.M y) (hd : dist (x + r • ray t) y = 1) :
    y = x + (r - 1) • ray t ∨ y = x + (r + 1) • ray t := by
  by_contra! hn
  simp only [H.mem_M] at h hy
  obtain ⟨K, -, hc, -, hK, he⟩ := arc_continuum hr h
  obtain ⟨hf, hg⟩ := arc_straddles hr hd hn.1 hn.2
  obtain ⟨u, hlt, hu⟩ := (hf.and_eventually he).exists
  obtain ⟨v, hgt, hv⟩ := (hg.and_eventually he).exists
  rw [dist_comm] at hlt hgt
  exact H.straddle hc hK ⟨_, hu, hlt⟩ ⟨_, hv, hgt⟩ hy

lemma arc_radial
    (h : ∀ᶠ s in 𝓝 t, a ∈ H.M (x + ray s))
    (hy : a ∈ H.M y) (hd : dist (x + ray t) y = 1) :
    y = x ∨ y = x + (2 : ℝ) • ray t := by
  simpa [one_add_one_eq_two] using
    (H.arc_radial_general (x := x) (t := t) one_ne_zero (by simpa) hy (by simpa))

lemma Reading.disjoint {H : Cover} (h : H.Reading x t p)
    (hd : dist (x + ray t) y = 1)
    (hne : y ≠ x) (hne' : y ≠ x + (2 : ℝ) • ray t) :
    Disjoint p (H.M y) := by
  rw [Finset.disjoint_left]
  intro a ha hy
  have he : ∀ᶠ s in 𝓝 t, a ∈ H.M (x + ray s) :=
    h.eventually.mono fun _ h' => h'.eq.symm ▸ ha
  exact (H.arc_radial he hy hd).elim hne hne'

lemma Reading.disjoint_ray {H : Cover} (h : H.Reading x t p)
    (hd : dist (ray t) (ray s) = 1) :
    Disjoint p (H.M (x + ray s)) := by
  apply h.disjoint
  · rwa [dist_add_left]
  · exact (dist_pos.mp (by rw [dist_add_ray']; norm_num))
  · intro eq
    have he := dist_add_ray x s
    rw [eq, dist_two] at he
    norm_num at he

/-- At a unit pair sharing a color both palettes are nonsingletons. -/
lemma two_le_of_contact (hd : dist x y = 1) (hx : a ∈ H.M x) (hy : a ∈ H.M y) :
    2 ≤ (H.M x).card := by
  by_contra! h
  have he : H.M x = {a} := Eq.symm (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hx) (by rw [Finset.card_singleton]; omega))
  exact H.interior_dist_ne (H.M_eq_singleton.mp he) (H.mem_M.mp hy) hd

lemma two_le_of_nested_unit_pair (hd : dist x y = 1) (h : H.M x ⊆ H.M y) :
    2 ≤ (H.M x).card := by
  obtain ⟨a, ha⟩ := H.M_nonempty x
  exact H.two_le_of_contact hd ha (h ha)

lemma live_singleton (h : a ∈ H.M x) : H.Live x {a} := by
  have ha := Finset.singleton_subset_iff.mpr h
  refine ⟨ha, fun y hd hy => ?_⟩
  rw [dist_comm] at hd
  have := (H.two_le_of_nested_unit_pair hd (hy.trans ha)).trans (Finset.card_le_card hy)
  simp at this

lemma live_iff (hp : p ⊆ H.M x) :
    H.Live x p ↔ ∀ q, H.Blocker x q → ¬ q ⊆ p := by
  constructor
  · exact fun h q hq hqp => hq.not_live (h.mono hqp)
  intro h
  rw [live_iff_ray]
  refine ⟨hp, fun t ht => ?_⟩
  have hc : Continuous (fun t => x + ray t) := continuous_const.add continuous_ray
  obtain ⟨s, hs, hs'⟩ := ((H.frequently_regular x t).and_eventually <|
    hc.continuousAt.eventually (H.eventually_M_subset _)).exists
  exact h _ (hs.reading.blocker
    (H.two_le_of_nested_unit_pair (dist_add_ray' x s) ((hs'.trans ht).trans hp))) (hs'.trans ht)

lemma live_pair_iff (ha : a ∈ H.M x) (hb : b ∈ H.M x) :
    H.Live x {a,b} ↔ ¬ H.Blocker x {a,b} := by
  constructor
  · exact fun h hb => hb.not_live h
  intro h
  rw [H.live_iff (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))]
  intro q hq hqp
  have hc : ({a,b} : Palette).card ≤ 2 := by
    simpa using Finset.card_insert_le a ({b} : Palette)
  obtain rfl := Finset.eq_of_subset_of_card_le hqp (hc.trans hq.card_ge)
  exact h hq

end OAI.Geometry.PlaneColoring.Cover
