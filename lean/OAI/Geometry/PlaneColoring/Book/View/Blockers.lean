module

public import OAI.Geometry.PlaneColoring.Book.View.PaletteReadings
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-! Basic geometry of blockers and crown edges in views. -/

public section
namespace OAI.Geometry.PlaneColoring.Book.View
open Pipes
variable {H : Cover} {s : Score H} (v : View s) {p : Palette}

theorem t_live [H.Good] (h : v.ty = 2) : H.Live v.x (H.M v.x) :=
  H.live_card_le_three (by rw [v.card, h]; decide)

theorem s_blocker (h : v.ty = 3) :
    H.Blocker v.x p ↔ p = v.pal v.ty.mark := by
  have hx : ¬ H.Crown v.x := mt v.crown.mpr (by rw [h]; decide)
  have hm : (H.mark v.x).card = 2 := by
    rw [← v.pal_mark, v.pal_card, h]; decide
  rw [v.pal_mark]
  have f {q} (hq : H.Blocker v.x q) : q = H.mark v.x := by
    refine Finset.eq_of_subset_of_card_le ?_ (hm.le.trans hq.card_ge)
    intro c hc
    simp only [Cover.mark, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx, _, hq, hc⟩
  refine ⟨f, ?_⟩
  rintro rfl
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hm]; decide)
  simp only [Cover.mark, Finset.mem_filter] at hc
  obtain ⟨_, _, q, hq, _⟩ := hc
  exact (f hq) ▸ hq

theorem s_live (h : v.ty = 3) (m : Mask) :
    H.Live v.x (v.pal m) ↔ m &&& v.ty.pal = m ∧ v.ty.mark &&& m ≠ v.ty.mark := by
  rw [← v.pal_subset, Ne, ← v.pal_subset, v.pal_ty]
  by_cases hsub : v.pal m ⊆ H.M v.x
  · rw [H.live_iff hsub]
    simp only [v.s_blocker h, forall_eq, hsub, true_and]
  · exact iff_of_false (fun l => hsub l.1) (fun l => hsub l.1)

theorem crown_edge_iff {i j : Color} (h : v.ty.crown) :
    H.Edge v.x i j ↔
      v.ty.sig.next (v.f.frame.perm i) (v.f.frame.perm j) ∨
      v.ty.sig.next (v.f.frame.perm j) (v.f.frame.perm i) := by
  suffices H.Edge v.x i j ↔ s.next v.x i j ∨ s.next v.x j i by
    rw [this, v.next_rel, v.next_rel]
    split
    · exact or_comm
    · rfl
  have hx := v.crown.mp h
  let S := s.sectors v.x hx
  constructor
  · intro he
    obtain ⟨a, ha⟩ := S.edge_iff.mp he
    have hi : i ∈ ({S.color a, S.color (a+1)} : Palette) := by rw [← ha]; simp
    have hj : j ∈ ({S.color a, S.color (a+1)} : Palette) := by rw [← ha]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (he.ne rfl).elim
    · exact .inl ⟨hx, a, rfl, rfl⟩
    · exact .inr ⟨hx, a, rfl, rfl⟩
    · exact (he.ne rfl).elim
  · rintro (⟨_, a, rfl, rfl⟩ | ⟨_, a, rfl, rfl⟩)
    · exact S.edge_iff.mpr ⟨a, rfl⟩
    · exact S.edge_iff.mpr ⟨a, Finset.pair_comm ..⟩

end OAI.Geometry.PlaneColoring.Book.View
