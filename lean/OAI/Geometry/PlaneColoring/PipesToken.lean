module

import Mathlib.Topology.Separation.Connected
public import OAI.Geometry.PlaneColoring.PipesDefinitions
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Samples and tokens

For synchronized letters we prove pair occurrence and the token bound for crown
payees.
-/

public section

noncomputable section

open Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring

open Pipes

variable {H : Cover} {x y : ℂ} {p : Palette} {a : Ang} {c d : Color} {t : ℝ}

namespace Pipes.Sample

variable (s : Sample H)

lemma sync_one (x : ℂ) (t : ℝ) (b : Bool) :
    ∃ᶠ e in 𝓝[>] (0:ℝ), H.Reading x (t+(if b then e else -e)) (s.letter x t b) := by
  refine (s.sync t b {(x, 0)}).mono fun _ h => ?_
  simpa using h x 0 (by simp)

lemma frequently_letter (x : ℂ) (t : ℝ) (b : Bool) :
    ∃ᶠ u in 𝓝 t, H.Reading x u (s.letter x t b) := by
  have hh : Continuous (fun e : ℝ => t + (if b then e else -e)) := by
    split_ifs <;> fun_prop
  have ht := hh.continuousAt.tendsto (x := 0)
  simp at ht
  exact (tendsto_nhdsWithin_of_tendsto_nhds ht).frequently (s.sync_one x t b)

lemma letter_reading (b : Bool) (h : H.Reading x t p) : s.letter x t b = p := by
  obtain ⟨u, h₁, h₂⟩ := ((s.frequently_letter x t b).and_eventually h.eventually).exists
  exact h₁.eq.symm.trans h₂.eq

lemma letter_mem (x : ℂ) (a : Ang) (b : Bool) : H.Letter x (s.letter x a b) := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    exact (s.frequently_letter x t b).exists

lemma letter_subset (x : ℂ) (a : Ang) (b : Bool) :
    s.letter x a b ⊆ H.M (x + dir a) := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    obtain ⟨u, h₁, h₂⟩ := ((s.frequently_letter x t b).and_eventually
      ((continuous_const.add continuous_ray).continuousAt.eventually
        (H.eventually_M_subset (x+ray t)))).exists
    exact h₁.eq ▸ h₂

lemma letter_disjoint_add_one (x : ℂ) (a : Ang) (b : Bool) :
    Disjoint (s.letter x a b) (s.letter x (a+1) b) := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    obtain ⟨e, he⟩ := (s.sync t b {(x, 0), (x, 1)}).exists
    have h := he x 0 (by simp)
    have h' := he x 1 (by simp)
    simp only [Int.cast_zero, Int.cast_one, add_zero] at h h'
    rw [add_right_comm t 1] at h'
    rw [← h'.eq]
    exact h.disjoint_ray (dist_ray_add_one _)

lemma letter_disjoint (hxy : dist x y = 1) (a : Ang) (b : Bool) :
    Disjoint (s.letter x a b) (s.letter y a b) := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    obtain ⟨e, he⟩ := (s.sync t b {(x, 0), (y, 0)}).exists
    have h := he x 0 (by simp)
    have h' := he y 0 (by simp)
    simp only [Int.cast_zero, add_zero] at h h'
    obtain ⟨u, ⟨hu, hu'⟩, ha, hb⟩ := ((((h.eventually.and h'.eventually).filter_mono
      nhdsWithin_le_nhds).and ((eventually_ray_ne _ (x-y)).and (eventually_ray_ne _ (y-x))))).exists
    rw [← hu'.eq]
    refine hu.disjoint (by simpa) ?_ ?_
    · exact mt (fun e => by rw [← e]; abel) ha
    · rw [two_smul ℝ]
      intro e
      apply hb
      rw [show y = x + (ray u + ray u) - ray u by rw [← e]; abel]
      abel

end Pipes.Sample

namespace Cover

lemma pay_iff : H.Pay x t p ↔ p.card = 2 ∧ ∃ᶠ u in 𝓝 t, H.Reading x u p := by
  constructor
  · rintro ⟨h, t', e, ht⟩
    let f (u : ℝ) := u-t'+t
    have hm : Tendsto f (𝓝 t') (𝓝 t) := by
      have hh : Continuous f := by unfold f; fun_prop
      simpa [f] using hh.continuousAt.tendsto (x := t')
    refine ⟨h, hm.frequently <| ht.mono fun u hu => hu.congr_ray <|
      ray_eq_ray_iff_coe.mpr ?_⟩
    simp [f, e]
  · exact fun h => ⟨h.1, t, rfl, h.2⟩

lemma Pay.blocker (h : H.Pay x a p) : H.Blocker x p := by
  rcases h with ⟨h, _, _, hu⟩
  exact ⟨hu.exists, h.ge⟩

lemma Pay.edge (h : H.Pay x a {c, d}) : H.Edge (x + dir a) c d := by
  rcases h with ⟨hne, t, rfl, ht⟩
  have hn : c ≠ d := by rintro rfl; simp at hne
  refine (H.isClosed_edge c d).mem_of_frequently_of_tendsto ?_
    ((continuous_const.add continuous_ray).continuousAt (x := t))
  exact ht.mono fun u hu => H.edge_of_pair hn hu.eq

variable [H.Good] [H.HasParity]

-- Witness of a short arc carrying the pair, even for a prescribed angle lift.
lemma small_arc_pair_reading {U : Set ℝ} (ho : IsOpen U)
    (hne : c ≠ d) {K : Set ℂ} (hc : IsPreconnected K) (hnt : K.Nontrivial)
    (hK : K ⊆ H c ∩ H d) (hs : K ⊆ (fun u => x + ray u) '' U) :
    ∃ u ∈ U, H.Reading x u {c, d} := by
  have hk : K ⊆ Metric.sphere x 1 := by
    intro y hy
    obtain ⟨v, _, rfl⟩ := hs hy
    exact dist_add_ray' _ _
  obtain ⟨v, hv⟩ := ray_relInterior hc hnt hk
  obtain ⟨u, hu, he⟩ := hs hv.self_of_nhds
  have hu' : ∀ᶠ s in 𝓝 u, x + ray s ∈ K := by
    have he : map ray (𝓝 u) = map ray (𝓝 v) := by
      rw [map_ray_nhds, map_ray_nhds, add_left_cancel he]
    change ∀ᶠ z in map ray (𝓝 u), x + z ∈ K
    rw [he]
    exact hv
  obtain ⟨s, hr, hs, hs'⟩ := ((H.frequently_regular x u).and_eventually
    ((ho.eventually_mem hu).and hu')).exists
  have hp : ({c, d} : Palette) ⊆ H.M (x+ray s) :=
    Finset.insert_subset_iff.mpr ⟨H.mem_M.mpr (hK hs').1,
      Finset.singleton_subset_iff.mpr (H.mem_M.mpr (hK hs').2)⟩
  have he : ({c, d} : Palette) = H.M (x+ray s) := by
    apply Finset.eq_of_subset_of_card_le hp
    have hh := Finset.card_le_card hp
    rw [Finset.card_pair hne] at hh ⊢
    exact (hr.reading.blocker hh).card.le
  exact ⟨s, hs, he.symm ▸ hr.reading⟩

omit [H.Good] [H.HasParity] in
lemma edge_locus_unit (hn : H.Near x y c) (hf : H.Far x y d) :
    ∀ᶠ z in 𝓝 y, z ∈ H c ∩ H d → z ∈ Metric.sphere x 1 := by
  filter_upwards [hn.eventually, hf.eventually] with z ha hb hz
  rw [Metric.mem_sphere, dist_comm]
  exact le_antisymm (ha (H.mem_M.mpr hz.1)) (hb (H.mem_M.mpr hz.2))

lemma pay_of_edge_near_far (he : H.Edge (x+dir a) c d)
    (hn : H.Near x (x+dir a) c) (hf : H.Far x (x+dir a) d) :
    H.Pay x a {c, d} := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    refine pay_iff.mpr ⟨Finset.card_pair he.ne, ?_⟩
    intro hnot
    obtain ⟨U, hU, ho, ht⟩ := mem_nhds_iff.mp hnot
    have hl : ∀ᶠ z in 𝓝 (x+ray t), z ∈ H c ∩ H d → z ∈ (fun u => x + ray u) '' U := by
      have hm := image_mem_map (m := ray) (ho.mem_nhds ht)
      rw [map_ray_nhds, mem_nhdsWithin_iff_eventually] at hm
      have hsub : Tendsto (· - x) (𝓝 (x+ray t)) (𝓝 (ray t)) := by
        have hc : Continuous (· - x) := by fun_prop
        simpa using hc.continuousAt.tendsto (x := x + ray t)
      filter_upwards [hsub.eventually hm, edge_locus_unit hn hf] with z ha hb hz
      obtain ⟨v, hv, e⟩ := ha (by rw [← dist_eq_norm]; exact hb hz)
      exact ⟨v, hv, by dsimp; rw [e, add_sub_cancel]⟩
    obtain ⟨_, _, hc, hnt, hV, hK⟩ := he.exists_continuum hl
    obtain ⟨_, hu, hr⟩ := small_arc_pair_reading ho he.ne hc hnt hK (fun _ hz => hV hz (hK hz))
    exact hU hu hr

omit [H.Good] [H.HasParity] in
private lemma pay_bothsides (h : H.Pay x a {c, d}) (K : Set ℂ)
    (hi : ∀ z ∈ Metric.sphere x 1, z ∉ interior K)
    (hc : ∀ᶠ z in 𝓝 (x+dir a), c ∈ H.M z → z ∈ K)
    (hd : ∀ᶠ z in 𝓝 (x+dir a), d ∈ H.M z → z ∈ K) :
    False := by
  rcases h with ⟨_, t, rfl, ht⟩
  obtain ⟨u, hu, hv⟩ := (ht.and_eventually
    ((continuous_const.add continuous_ray).continuousAt.eventually
      (eventually_eventually_nhds.mpr (hc.and hd)))).exists
  apply hi (x+ray u) (dist_add_ray' _ _)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [H.eventually_M_subset (x+ray u), hv] with z hz hk
  obtain ⟨c', hc'⟩ := H.M_nonempty z
  rw [hu.eq] at hz
  rcases (show c' = c ∨ c' = d by simpa using hz hc') with rfl | rfl
  · exact hk.1 hc'
  · exact hk.2 hc'

lemma Crown.pay_iff (hx : H.Crown x) :
    H.Pay x a {c, d} ↔ H.Edge (x+dir a) c d ∧
      (H.Near x (x+dir a) c ∧ H.Far x (x+dir a) d ∨
       H.Far x (x+dir a) c ∧ H.Near x (x+dir a) d) := by
  constructor
  · intro h
    refine ⟨h.edge, ?_⟩
    have hd : dist x (x+dir a) = 1 := by simp [dist_eq_norm]
    have hs := h.blocker.subset
    rcases hx.signed ⟨hd, hs (by simp), h.edge.left⟩ with hc | hc <;>
      rcases hx.signed ⟨hd, hs (by simp), h.edge.right⟩ with he | he
    · exfalso
      apply pay_bothsides h (Metric.closedBall x 1)
      · intro z hz
        rw [interior_closedBall _ one_ne_zero]
        exact not_lt.mpr (Metric.mem_sphere.mp hz).ge
      · simpa only [Metric.mem_closedBall, dist_comm _ x] using hc.eventually
      · simpa only [Metric.mem_closedBall, dist_comm _ x] using he.eventually
    · exact Or.inl ⟨hc, he⟩
    · exact Or.inr ⟨hc, he⟩
    · exfalso
      apply pay_bothsides h (Metric.ball x 1)ᶜ
      · intro z hz
        rw [interior_compl, closure_ball _ one_ne_zero, Set.notMem_compl_iff]
        exact (Metric.mem_sphere.mp hz).le
      · simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_comm _ x, not_lt] using hc.eventually
      · simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_comm _ x, not_lt] using he.eventually
  · rintro ⟨he, h|h⟩
    · exact pay_of_edge_near_far he h.1 h.2
    · rw [Finset.pair_comm]
      exact pay_of_edge_near_far he.symm h.2 h.1

private lemma pay_loc (hx : H.Crown x) (h : H.Pay x a {c, d}) :
    ∀ᶠ z in 𝓝 (x+dir a), z ∈ H c ∩ H d → z ∈ Metric.sphere x 1 := by
  rcases (hx.pay_iff.mp h).2 with h | h
  · exact edge_locus_unit h.1 h.2
  · rw [Set.inter_comm]
    exact edge_locus_unit h.2 h.1

lemma pay_exclusive {b : Ang} (hx : H.Crown x) (he : x+dir a = y+dir b)
    (h : H.Pay x a p) (h' : H.Pay y b p) : x = y := by
  by_contra hne
  obtain ⟨c, d, _, rfl⟩ := Finset.card_eq_two.mp h.1
  obtain ⟨_, t, rfl, ht⟩ := h'
  have hl := pay_loc hx h
  rw [he] at hl
  have hu := ((continuous_const (y := y) |>.add continuous_ray).tendsto t).eventually hl
  obtain ⟨u, hr, hu⟩ := (ht.and_eventually (eventually_eventually_nhds.mpr hu)).exists
  have arc : ∀ᶠ s in 𝓝 u, y + ray s ∈ Metric.sphere x 1 ∩ Metric.sphere y 1 := by
    filter_upwards [hr, hu] with s eq loc
    exact ⟨loc ⟨H.mem_M.mp (by simp [eq]), H.mem_M.mp (by simp [eq])⟩, dist_add_ray' ..⟩
  obtain ⟨K, _, hc, hnt, hK, _⟩ := LocalGeometry.unit_arc_continuum arc
  exact hc.infinite_of_nontrivial hnt ((sphere_inter_finite hne 1 1).subset hK)

lemma pay_unique {b : Ang} (hx : H.Crown x) (hy : H.Crown y)
    (he : x+dir a = y+dir b) (h : H.Pay x a p) (h' : H.Pay y b p) : x = y :=
  let _ := hy
  pay_exclusive hx he h h'

end Cover
end OAI.Geometry.PlaneColoring
