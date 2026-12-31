module

public import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-! # Inward approximation of boxes -/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

variable {U : Set (BLine K)} {z : K}

private theorem shrink {b : Box K} (hb : pt z ∈ b.set) (hf : frontier b.set ⊆ U)
    (d : Disk K) (h : U ∈ 𝓝 d.g) :
    ∃ c : Box K, pt z ∈ c.set ∧ c.set ⊆ b.set ∧ d.g ∉ c.set ∧ frontier c.set ⊆ U := by
  suffices ∃ W : Set (BLine K), pt z ∈ W ∧ d.g ∉ W ∧ frontier W ⊆ U ∧
      ∃ c : Box K, c.set = b.set ∩ W by
    obtain ⟨W, hz, hd, hW, c, r⟩ := this
    refine ⟨c, ?_⟩; rw [r]
    exact ⟨⟨hb, hz⟩, inter_subset_left, fun he ↦ hd he.2,
      (frontier_inter_subset ..).trans (union_subset (fun _ e ↦ hf e.1) (fun _ e ↦ hW e.2))⟩
  rcases le_or_gt (dist z d.c) d.r with hl|hr
  · have he : gauss z d.r = d.g := gauss_congr hl
    have hn := (continuous_gauss z).continuousAt (he.symm ▸ h)
    obtain ⟨a, b', hmem, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨e, ec, ea, er⟩ := Disk.exists_between z (le_max_left 0 a) (max_lt d.pos hmem.1)
    have hz : pt z ∈ e.box.set := by simpa [Disk.closed, ec] using e.pos.le
    refine ⟨_, hz, ?_, ?_, b.exists_inter e.box ⟨_, hb, hz⟩⟩
    · simpa [Disk.closed, ec, ← he, max_eq_right d.pos.le] using er
    · rw [Disk.box_set, e.frontier_closed, singleton_subset_iff, Disk.g, ec]
      exact hs ⟨lt_of_le_of_lt (le_max_right ..) ea, er.trans hmem.2⟩
  · have hn := (continuous_gauss d.c).continuousAt h
    obtain ⟨a, b', hmem, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨e, ec, ea, er⟩ := Disk.exists_between d.c d.pos.le (lt_min hr hmem.2)
    have hz : pt z ∈ e.openedᶜ := by
      simpa [Disk.opened, ec] using (le_trans er.le (min_le_left ..))
    refine ⟨_, hz, ?_, ?_, b.exists_inter_opened_compl e ⟨_, hb, hz⟩⟩
    · simpa [Disk.opened, ec, d.g_apply, max_eq_right d.pos.le]
    · rw [frontier_compl, e.frontier_opened, singleton_subset_iff, Disk.g, ec]
      exact hs ⟨hmem.1.trans ea, lt_of_lt_of_le er (min_le_right ..)⟩

theorem Box.inward {b : Box K} (hz : pt z ∈ b.set) (hu : ∀ x ∈ b.bd, U ∈ 𝓝 x) :
    ∃ c : Box K, pt z ∈ c.set ∧ c.set ⊆ interior b.set ∧ (c.bd : Set _) ⊆ U := by
  classical
  suffices ∀ s ⊆ b.bd, ∃ c : Box K, pt z ∈ c.set ∧ c.set ⊆ b.set \ (s : Set _) ∧
      frontier c.set ⊆ U by
    obtain ⟨c, h₁, h₂, h₃⟩ := this b.bd (fun _ ↦ id)
    rw [c.frontier_set] at h₃
    rw [b.interior_set]
    exact ⟨c, h₁, h₂, h₃⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact fun _ ↦ ⟨b, hz, by simp, by rw [b.frontier_set]; exact fun _ hx ↦ mem_of_mem_nhds (hu _ hx)⟩
  | @insert x s _ ih =>
    intro h
    obtain ⟨hx, hs⟩ := Finset.insert_subset_iff.mp h
    obtain ⟨d, rfl⟩ : ∃ d : Disk K, x = d.g :=
      (b.mem_bd.mp hx).elim (fun e ↦ ⟨_, e⟩) (by rintro ⟨d, _, rfl⟩; exact ⟨d, rfl⟩)
    obtain ⟨c, hz, hc, hf⟩ := ih hs
    obtain ⟨b', hz, hb, hd, hf⟩ := shrink hz hf d (hu _ hx)
    refine ⟨b', hz, fun _ hy ↦ ⟨(hc (hb hy)).1, ?_⟩, hf⟩
    rw [Finset.coe_insert, mem_insert_iff, not_or]
    exact ⟨fun e ↦ hd (e ▸ hy), (hc (hb hy)).2⟩

end OAI.NumberTheory.Langlands.BLine
