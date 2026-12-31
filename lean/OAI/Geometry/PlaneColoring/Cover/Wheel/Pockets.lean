module

public import OAI.Geometry.PlaneColoring.Cover.Token.ProtectedPockets

/-!
# Wheel pockets
-/

public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}
variable {I : Palette} {i j : ℤ}

namespace Wheel

structure Rich (W : H.Wheel) (I : Palette) : Prop where
  period : W.period = 3
  center : W.center ∈ I
  labels : ∀ ⦃a⦄, a ∈ I → W.center ≠ a → ∃ i, W.label i = a

/-- Test by the center and all relevant spoke endpoints. -/
private def testers (W : H.Wheel) (I : Palette) : Set H.Token :=
  insert W.boss {s | Step W.boss s ∧ s.color ∈ I}

theorem Rich.neighbor (h : W.Rich I) (ha : a ∈ I) (hne : W.center ≠ a)
    (hi : W.label i ≠ a) : ∃ j, Nbr i j ∧ W.label j = a := by
  obtain ⟨k,rfl⟩ := h.labels ha hne
  rw [Ne, W.label_eq, h.period, Int.ModEq] at hi
  by_cases e : W.label (i-1) = W.label k
  · exact ⟨_, .prev, e⟩
  · rw [W.label_eq, h.period, Int.ModEq] at e
    refine ⟨_, .next, ?_⟩
    rw [W.label_eq, h.period, Int.ModEq]
    omega

variable [H.Knots] [H.Shapes]

private theorem jump_mem (hi : W.label i ∈ I) : W.jump i ∈ W.testers I :=
  .inr ⟨(W.jump_special i).step, W.jump_color i ▸ hi⟩

private theorem arc_mem (hi : W.label i ∈ I) : W.arc i ∈ W.testers I :=
  .inr ⟨(W.arc_special i).step, W.arc_color i ▸ hi⟩

theorem spoke_label (h : Step W.boss s) : ∃ i, W.label i = s.color := by
  rcases W.edge_boss.mp h with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨i,(W.jump_color i).symm⟩
  · exact ⟨i,(W.arc_color i).symm⟩

private theorem tester_pos (h : s ∈ W.testers I) : ∃ j, s.Pos (W.vert j).x := by
  rcases h with (rfl : s = W.boss)|⟨e,_⟩
  · exact ⟨_, (boss_pos W).mpr (W.sg_vertex (W.vert_mem 0))⟩
  rcases W.edge_boss.mp e with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact ⟨_, (W.jump_occ j).pos⟩
  · exact ⟨_, (W.arc_occ Nbr.next.symm).pos⟩

private theorem tester_adj (h : W.Rich I) (hs : s ∈ W.testers I)
    (ha : a ∈ I) (hne : s.color ≠ a) :
    ∃ t ∈ W.testers I, t.color = a ∧ Special s t := by
  rcases hs with (rfl : s = W.boss)|⟨e,_⟩
  · obtain ⟨i,rfl⟩ := h.labels ha (W.boss_color ▸ hne)
    exact ⟨_, jump_mem ha, W.jump_color i, W.jump_special i⟩
  by_cases hc : W.center = a
  · exact ⟨_, .inl rfl, W.boss_color.trans hc, ((center_boss W).spoke e).1.symm⟩
  rcases W.edge_boss.mp e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [W.jump_color] at hne
    obtain ⟨j,hj,rfl⟩ := h.neighbor ha hc hne
    exact ⟨_, arc_mem ha, W.arc_color j, W.wing_special hj⟩
  · rw [W.arc_color] at hne
    obtain ⟨j,hj,rfl⟩ := h.neighbor ha hc hne
    exact ⟨_, jump_mem ha, W.jump_color j, (W.wing_special hj.symm).symm⟩

variable [H.Good] [H.HasParity]

private theorem tester_prot (h : s ∈ W.testers I) : s.Protected := by
  rcases h with (rfl : s = W.boss)|⟨e,_⟩
  · exact W.boss_protected
  · exact (center_boss W).edge_protected e

private theorem Rich.beacon (h : W.Rich I) : Beacon I (W.vert 0).x (W.testers I) where
  color := by
    rintro s ((rfl : s = W.boss)|⟨_,hs⟩)
    · exact W.boss_color ▸ h.center
    · exact hs
  firm := by
    rintro s ((rfl : s = W.boss)|⟨e,_⟩)
    · exact (center_boss W).firm
    · exact ((center_boss W).spoke e).1.symm.firm
  heavy _ hs := (tester_prot hs).heavy
  close _ hs := by
    obtain ⟨i,hp⟩ := tester_pos hs
    exact ⟨_, hp, Shapes.diameter _ (W.sg_vertex (W.vert_mem i)) (W.sg_vertex (W.vert_mem 0))⟩
  adj _ hs _ := tester_adj h hs
  spoke := by
    rintro s t ((rfl : s = W.boss)|⟨e,_⟩) hc f ht
    · exact .inr ⟨f,ht⟩
    · exact (((center_boss W).spoke e).2.2 hc).elim

omit [H.Good] [H.HasParity] in
private theorem Rich.at_vertex (h : W.Rich I) (hi : W.label i ∈ I) (ha : a ∈ I) :
    ∃ s ∈ W.testers I, s.At (W.vert i).x a := by
  by_cases hc : W.center = a
  · exact ⟨_, .inl rfl, hc ▸ W.boss_vertex (W.vert_mem i)⟩
  by_cases he : W.label i = a
  · exact ⟨_, jump_mem hi, he ▸ W.jump_at i⟩
  obtain ⟨_,hj,rfl⟩ := h.neighbor ha hc he
  exact ⟨_, arc_mem ha, W.arc_at hj⟩

theorem Rich.avoid (h : W.Rich I) (hi : W.label i ∈ I)
    (hy : H.post.Dangerous I y) : 0.7 < dist (W.vert i).x y := by
  obtain ⟨_,hp,hpos⟩ := dangerous hy
  obtain ⟨_,hs,ha⟩ := h.at_vertex hi hp.1
  exact rStar_gt.trans_le ((tester_prot hs).long (h.beacon.far hp hs) (W.sg_ground i) ha hpos)

omit [H.Good] [H.HasParity] in
theorem rich_of_edge (h3 : W.period = 3) (hI : I.card = 3)
    (hc : W.boss.color ∈ I) (e : Step W.boss s) (f : Step W.boss t)
    (hs : s.color ∈ I) (ht : t.color ∈ I) (hne : s.color ≠ t.color) : W.Rich I := by
  have hJ := Palette.card_triple ((center_boss W).spoke e).2.1 ((center_boss W).spoke f).2.1 hne
  refine ⟨h3,W.boss_color ▸ hc,?_⟩
  have he := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hc (pair_sub hs ht)) (hI.trans hJ.symm).le
  rw [← he, W.boss_color]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro _ (rfl|rfl|rfl) hn
  · exact (hn rfl).elim
  · exact spoke_label e
  · exact spoke_label f

omit [H.Shapes] [H.Good] [H.HasParity] in
theorem exists_rich (h3 : W.period = 3) : ∃ I : Palette, I.card = 3 ∧ W.Rich I ∧ W.label 0 ∈ I := by
  refine ⟨{W.center,W.label 0,W.label 1}, Palette.card_triple (W.sg_CN 0) (W.sg_CN 1) (W.sg_ne Nbr.next),
    ⟨h3,by simp,?_⟩, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro _ (rfl|rfl|rfl) hn
  · exact (hn rfl).elim
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem pockets (hn : ∀ W : H.Wheel, W.period ≠ 5) : H.post.RichPockets := by
  intro I hI p q r hp hc e f hq hr hne
  obtain ⟨W,h⟩ := hp
  have he : Step W.boss q.val := by rw [h]; exact e
  have hf : Step W.boss r.val := by rw [h]; exact f
  have h' := rich_of_edge (W.period_cases.resolve_right (hn W)) hI (by rw [h]; exact hc)
    he hf hq hr hne
  exact ⟨_, h'.beacon.pocket, mem_cloud (.inl h.symm), fun _ _ hv _ => h'.beacon.stable hv⟩

theorem pocket_case [H.Recurrent] (W : H.Wheel) (hn : ∀ V : H.Wheel, V.period ≠ 5) :
    H.post.WheelCase := by
  refine ⟨pockets hn, select_triple (fun I x => ∀ y, H.post.Dangerous I y → 0.7 < dist x y) ?_⟩
  intro r
  obtain ⟨V,hv⟩ := Recurrent.wheel W hn r
  obtain ⟨I,hI,h,hi⟩ := exists_rich (V.period_cases.resolve_right (hn V))
  exact ⟨I,hI,_,hv _ (V.sg_vertex (V.vert_mem 0)),fun _ => h.avoid hi⟩

end Wheel
end OAI.Geometry.PlaneColoring.Cover
