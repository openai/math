module

public import OAI.Geometry.PlaneColoring.Cover.InterfaceSeparations
public import OAI.Geometry.PlaneColoring.Cover.CleanArc

/-!
# Leaves in the interface graph

-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

variable (H : Cover) {x y : ℂ} {a b c : Color} {K L U : Set ℂ} {p : Palette} {s t : ℝ}

variable [H.Good]

/-- Contacts of a leaf are among two antipodes, both contact points of its
neighboring color c. -/
private lemma leaf_contacts (hm : 3 ≤ (H.M x).card) (he : H.Edge x a c)
    (hu : ∀ b, H.Edge x a b → b = c) :
    ∃ t, ∀ y, dist x y = 1 → a ∈ H.M y →
      (y = x - ray t ∨ y = x + ray t) ∧ c ∈ H.M y := by
  have hs : ({a} : Palette) ⊆ (H.M x).erase c :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨he.ne, he.left⟩)
  have d : H.EdgeCut x c {a} ((H.M x).erase c \ {a}) := by
    refine ⟨⟨he.right, Finset.singleton_nonempty _, Finset.sdiff_nonempty_of_card_lt_card ?_,
      Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs⟩, ?_⟩
    · rw [Finset.card_singleton, Finset.card_erase_of_mem he.right]; omega
    · intro a' ha b hb hab
      obtain rfl := Finset.mem_singleton.mp ha
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1 (hu b hab)
  obtain ⟨t, h₁, h₂⟩ := d.arcs
  have ht : Tendsto (fun s => x - ray t + ray s) (𝓝 t) (𝓝 x) := by
    simpa only [sub_add_cancel] using
      (tendsto_const_nhds (x := x - ray t)).add
        (continuous_ray.continuousAt (x := t) |>.tendsto)
  have harc : ∀ᶠ s in 𝓝 t, a ∈ H.M (x - ray t + ray s) := by
    filter_upwards [ht.eventually h₁.covered] with s hs
    obtain ⟨_, ha, ha'⟩ := hs (dist_add_ray' ..)
    obtain rfl := Finset.mem_singleton.mp ha
    exact ha'
  refine ⟨t, fun y hd hy => ?_⟩
  have h := H.arc_radial harc hy (by rwa [sub_add_cancel])
  rw [two_smul, ← add_assoc, sub_add_cancel] at h
  exact ⟨h, h.elim (fun e => e.symm ▸ h₁.contact) (fun e => e.symm ▸ h₂.contact)⟩

/-- At multiplicity ≤3, any contact of one endpoint of a missing interface edge
is also a contact of the third color. -/
lemma missing_edge_contact (hm : (H.M x).card ≤ 3) (ha : a ∈ H.M x) (hb : b ∈ H.M x)
    (hne : a ≠ b) (h : ¬ H.Edge x a b) (hd : dist x y = 1) (hay : a ∈ H.M y) :
    ∃ c ∈ H.M x, c ≠ a ∧ c ≠ b ∧ c ∈ H.M y := by
  have hc : 2 ≤ (H.M x).card := Finset.one_lt_card.mpr ⟨_, ha, _, hb, hne⟩
  obtain ⟨c, he⟩ := H.exists_edge hc ha
  have hcb : c ≠ b := by rintro rfl; exact h he
  have hc3 : ({a,b,c} : Palette).card = 3 := by simp [hne, he.ne, hcb.symm]
  have hs : ({a,b,c} : Palette) ⊆ H.M x :=
    Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr he.right))
  have hM : H.M x = {a,b,c} :=
    (Finset.eq_of_subset_of_card_le hs (by omega)).symm
  have hu : ∀ d, H.Edge x a d → d = c := by
    intro d hd
    have hd' := hd.right
    rw [hM, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd'
    exact (hd'.resolve_left hd.ne.symm).resolve_left (by rintro rfl; exact h hd)
  obtain ⟨_, he'⟩ := H.leaf_contacts (by rw [hM, hc3]) he hu
  exact ⟨c, he.right, he.ne.symm, hcb, (he' y hd hay).2⟩

lemma degree_of_contacts (hm : 3 ≤ (H.M x).card) (ha : a ∈ H.M x) {z : ℂ}
    (hd : dist x y = 1) (hd' : dist x z = 1) (hy : a ∈ H.M y) (hz : a ∈ H.M z)
    (hne : y ≠ z) (hne' : y + z ≠ x + x) :
    ∃ b c, b ≠ c ∧ H.Edge x a b ∧ H.Edge x a c := by
  obtain ⟨b, hb⟩ := H.exists_edge (by omega) ha
  by_cases hu : ∀ c, H.Edge x a c → c = b
  · obtain ⟨t, ht⟩ := H.leaf_contacts hm hb hu
    exfalso
    rcases (ht y hd hy).1 with rfl | rfl <;> rcases (ht z hd' hz).1 with rfl | rfl
    · exact hne rfl
    · exact hne' (by abel)
    · exact hne' (by abel)
    · exact hne rfl
  · push Not at hu
    obtain ⟨c, hc, hne⟩ := hu
    exact ⟨c, b, hne, hc, hb⟩

lemma Blocker.degree {H : Cover} [H.Good] (h : H.Blocker x p) (ha : a ∈ p) :
    ∃ b c, b ≠ c ∧ H.Edge x a b ∧ H.Edge x a c := by
  have hm : 3 ≤ (H.M x).card := by
    have := h.two_more
    have := h.card_ge
    omega
  obtain ⟨t, ht⟩ := h.letter
  have hn : ray t ≠ -ray t := by
    intro e
    apply ray_ne_zero t
    linear_combination (1/2 : ℂ) * e
  obtain ⟨s, hst, hs, hanti⟩ := ((frequent_ray_ne t).and_eventually
    (ht.eventually.and (continuous_ray.continuousAt.eventually (eventually_ne_nhds hn)))).exists
  refine H.degree_of_contacts hm (h.subset ha) (dist_add_ray x s) (dist_add_ray x t)
    (by rwa [hs.eq]) (by rwa [ht.eq]) (fun e => hst (add_left_cancel e)) ?_
  intro e
  apply hanti
  linear_combination (norm := abel) e

end OAI.Geometry.PlaneColoring.Cover
