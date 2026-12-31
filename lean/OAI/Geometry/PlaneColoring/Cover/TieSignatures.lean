module
public import OAI.Geometry.PlaneColoring.Cover.KnotRules

/-!
# Signature algebra
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover

theorem card_le_four (H : Cover) [H.SignatureRules] (x) : (H.M x).card ≤ 4 :=
  SignatureRules.card_le_four x

variable {H : Cover} {x y : ℂ} {a : Color}

theorem mem_outside : a ∈ H.outside x ↔ a ∉ H.M x :=
  Finset.mem_compl

variable [H.SignatureRules]

namespace Crown
variable (h : H.Crown x)
include h

theorem card_four : (H.M x).card = 4 := by
  rcases h with h|h
  · exact h.1
  · have := H.card_le_four x
    omega

theorem isD : H.D x := h.resolve_right (by rw [h.card_four]; decide)

theorem narrow_subset : H.narrow x ⊆ H.M x := by
  rw [←h.narrow_union]
  exact Finset.subset_union_left

theorem wide_subset : H.wide x ⊆ H.M x := by
  rw [←h.narrow_union]
  exact Finset.subset_union_right

theorem mem_iff_pairs : a ∈ H.M x ↔ a ∈ H.narrow x ∨ a ∈ H.wide x := by
  rw [←h.narrow_union, Finset.mem_union]

theorem narrow_disjoint : Disjoint (H.narrow x) (H.wide x) := by
  apply Finset.card_union_eq_card_add_card.mp
  rw [h.narrow_union, h.narrow_card, h.wide_card, h.card_four]

theorem outside_card : (H.outside x).card = 2 := by
  rw [outside, Finset.card_compl, h.card_four]
  decide

theorem narrow_blocker : H.Blocker x (H.narrow x) :=
  h.blocker_iff_pair.mpr (.inl rfl)
theorem wide_blocker : H.Blocker x (H.wide x) :=
  h.blocker_iff_pair.mpr (.inr rfl)

theorem legal_insert {a} (ha : a ∈ H.wide x) : H.Legal x (insert a (H.narrow x)) := by
  rw [h.legal_iff]
  refine ⟨Finset.insert_subset (h.wide_subset ha) h.narrow_subset, ?_⟩
  intro hw
  have ss : H.wide x ⊆ {a} := fun _ hb =>
    Finset.mem_singleton.mpr ((Finset.mem_insert.mp (hw hb)).resolve_right
      (Finset.disjoint_left.mp h.narrow_disjoint.symm hb))
  simpa [h.wide_card] using Finset.card_le_card ss

theorem card_split (p : Palette) :
    (p ∩ H.narrow x).card + (p ∩ H.wide x).card = (p ∩ H.M x).card := by
  rw [← h.narrow_union, Finset.inter_union_distrib_left]
  symm
  apply Finset.card_union_of_disjoint
  exact h.narrow_disjoint.mono Finset.inter_subset_right Finset.inter_subset_right

end Crown

omit [H.SignatureRules] in
theorem Legal.subset {p} (h : H.Legal x p) : p ⊆ H.M x :=
  h.elim (fun h => h.1) (fun h => h.2.1)

theorem Crown.narrow_subset_legal {p} (h : H.Crown x)
    (hp : H.Legal x p) (hc : p.card = 3) : H.narrow x ⊆ p := by
  have lt : (p ∩ H.wide x).card < (H.wide x).card :=
    Finset.card_lt_card ⟨Finset.inter_subset_right, fun ss =>
      (h.legal_iff.mp hp).2 (ss.trans Finset.inter_subset_left)⟩
  have s := h.card_split p
  rw [Finset.inter_eq_left.mpr hp.subset, hc] at s
  rw [h.wide_card] at lt
  have eq : p ∩ H.narrow x = H.narrow x := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    rw [h.narrow_card]
    omega
  exact Finset.inter_eq_right.mp eq

theorem WTie.not_narrow (h : H.WTie x y) : ¬H.narrow x ⊆ H.M y := by
  intro hn
  have ss : H.M x ⊆ H.M y := by
    rw [← h.leftC.narrow_union]
    exact Finset.union_subset hn h.left_sub
  have hc := h.card
  rw [Finset.inter_eq_left.mpr ss, h.leftC.card_four] at hc
  contradiction

theorem QTie.card (h : H.QTie x y) : (H.M x ∩ H.M y).card = 2 := by
  have hlo := (Finset.card_le_univ (H.M x ∪ H.M y))
  change _ ≤ 6 at hlo
  have e := Finset.card_union_add_card_inter (H.M x) (H.M y)
  rw [h.leftC.card_four, h.rightC.card_four] at e
  have lt (p : Palette) (hp : p.card = 2) (ss : ¬p ⊆ H.M x) : (H.M x ∩ p).card < 2 := by
    rw [← hp]
    exact Finset.card_lt_card ⟨Finset.inter_subset_right, fun hs =>
      ss (hs.trans Finset.inter_subset_left)⟩
  have := lt _ h.rightC.narrow_card h.right_n
  have := lt _ h.rightC.wide_card h.right_w
  have := h.rightC.card_split (H.M x)
  omega

variable [H.TieRules]

namespace Shaft
variable (h : H.Shaft x y)
include h

theorem inter_eq : H.M x ∩ H.M y = H.narrow x := by
  rw [← h.rightC.narrow_union, ← h.crystal.1, ← h.match_eq,
    Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr h.leftC.narrow_subset]
  simp [outside]

theorem card : (H.M x ∩ H.M y).card = 2 := by
  rw [h.inter_eq, h.leftC.narrow_card]

omit [H.TieRules] in
theorem left_sub : H.narrow x ⊆ H.M y := by
  rw [h.match_eq]
  exact h.rightC.wide_subset

theorem right_not : ¬H.narrow y ⊆ H.M x := by
  rw [← h.crystal.1]
  have := h.leftC.outside_card
  obtain ⟨a, ha⟩ : (H.outside x).Nonempty := Finset.card_pos.mp (by omega)
  exact fun ss => mem_outside.mp ha (ss ha)

end Shaft

theorem NTie.corner (h : H.NTie x y) :
    (H.narrow x ∩ H.wide y).card = 1 := by
  have s := h.rightC.card_split (H.narrow x)
  rw [h.n_meet, Finset.inter_eq_left.mpr h.left_sub, h.leftC.narrow_card] at s
  omega

theorem NTie.three_le (h : H.NTie x y) :
    3 ≤ (H.M x ∩ H.M y).card := by
  have s := h.rightC.card_split (H.M x)
  rw [Finset.inter_eq_right.mpr h.right_sub, h.rightC.narrow_card] at s
  have le : (H.narrow x ∩ H.wide y).card ≤ (H.M x ∩ H.wide y).card :=
    Finset.card_le_card (Finset.inter_subset_inter h.leftC.narrow_subset (by rfl))
  rw [h.corner] at le
  omega

theorem WTie.corner (h : H.WTie x y) :
    (H.wide x ∩ H.narrow y).card = 1 := by
  have s := h.rightC.card_split (H.wide x)
  rw [h.w_meet, Finset.inter_eq_left.mpr h.left_sub, h.leftC.wide_card] at s
  omega

theorem CTie.narrow_cases (h : H.CTie x y) (hn : H.narrow x ⊆ H.M y) :
    H.NTie x y ∨ H.Shaft x y := by
  rcases h.cases_table with q|n|w|s|s
  · exact (q.left_n hn).elim
  · exact .inl n
  · exact (w.not_narrow hn).elim
  · exact .inr s
  · exact (s.right_not hn).elim

omit [H.SignatureRules]

theorem NTie.pos_iff (h : H.NTie x y) (ha : a ∈ H.narrow x ∩ H.narrow y) :
    H.NPos x y ↔ H.Near x y a := by
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h.n_meet
  simp [hb] at ha
  subst b
  simp [NPos,hb]

theorem WTie.pos_iff (h : H.WTie x y) (ha : a ∈ H.wide x ∩ H.wide y) :
    H.WPos x y ↔ H.Near x y a := by
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h.w_meet
  simp [hb] at ha
  subst b
  simp [WPos,hb]

theorem CTie.npos_symm (h : H.CTie x y) : H.NPos x y ↔ H.NPos y x := by
  simp only [NPos,h.near_symm]
  rw [Finset.inter_comm]

theorem CTie.wpos_symm (h : H.CTie x y) : H.WPos x y ↔ H.WPos y x := by
  simp only [WPos,h.near_symm]
  rw [Finset.inter_comm]

end OAI.Geometry.PlaneColoring.Cover
