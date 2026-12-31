module

public import OAI.Geometry.PlaneColoring.Cover.CrossingVisibility
public import OAI.Geometry.PlaneColoring.TwoCircles.KnotsCircles

/-!
# The Crossed Lemma

The pinwheel at a crossing gives an N-tie. Visibility and signature counting give a
second N-tie, fixing the narrow diagonal of the crossing. Its forced repetition
yields a contradiction.
-/

public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

structure CrossedPair (H : Cover) (x y : ℂ) : Prop where
  left : H.Crown x
  right : H.Crown y
  nw : (H.narrow x ∩ H.wide y).Nonempty
  nj : (H.narrow x ∩ H.outside y).Nonempty
  wn : (H.wide x ∩ H.narrow y).Nonempty
  wj : (H.wide x ∩ H.outside y).Nonempty
  jn : (H.outside x ∩ H.narrow y).Nonempty
  jw : (H.outside x ∩ H.wide y).Nonempty

variable {H : Cover} {x y z : ℂ} {p : Palette}

namespace CrossedPair

variable (h : H.CrossedPair x y)
include h

theorem symm : H.CrossedPair y x := by
  refine ⟨h.right,h.left,?_,?_,?_,?_,?_,?_⟩ <;> rw [Finset.inter_comm]
  exact h.wn
  exact h.jn
  exact h.nw
  exact h.jw
  exact h.nj
  exact h.wj

variable [H.SignatureRules]

theorem ne : x ≠ y := by
  rintro rfl
  obtain ⟨_,ha⟩ := h.nw
  rw [Finset.mem_inter] at ha
  exact Finset.disjoint_left.mp h.left.narrow_disjoint ha.1 ha.2

theorem outside : H.outside x ⊆ H.M y := by
  obtain ⟨_,ha⟩ := h.jn
  obtain ⟨_,hb⟩ := h.jw
  rw [Finset.mem_inter] at ha hb
  have e := h.right.edge_iff_mixed.mpr (.inl ⟨ha.2,hb.2⟩)
  rw [Palette.eq_pair h.left.outside_card ha.1 hb.1 e.ne]
  exact pal_pair_sub e.left e.right

theorem two : (H.M x ∩ H.M y).card = 2 := by
  have eq : H.M x ∩ H.M y = H.M y \ H.outside x := by
    ext a; simp [mem_outside,and_comm]
  rw [eq, Finset.card_sdiff, Finset.inter_eq_left.mpr h.outside,
    h.right.card_four, h.left.outside_card]

-- Even simpler disjoint pairs via two and NW, WN witnesses
theorem swap {a : Color} (hx : a ∈ H.M x) (hy : a ∈ H.M y) :
    a ∈ H.narrow x ∧ a ∈ H.wide y ∨ a ∈ H.wide x ∧ a ∈ H.narrow y := by
  obtain ⟨b,hb⟩ := h.nw
  obtain ⟨c,hc⟩ := h.wn
  rw [Finset.mem_inter] at hb hc
  have e := h.left.edge_iff_mixed.mpr (.inl ⟨hb.1,hc.1⟩)
  have e' := h.right.edge_iff_mixed.mpr (.inr ⟨hc.2,hb.2⟩)
  have ha := Finset.mem_inter.mpr ⟨hx,hy⟩
  rw [Palette.eq_pair h.two (Finset.mem_inter.mpr ⟨e.left,e'.left⟩)
    (Finset.mem_inter.mpr ⟨e.right,e'.right⟩) e.ne,
    Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact .inl hb
  · exact .inr hc

theorem triples : ∃ p, H.Legal x p ∧ H.Legal y pᶜ ∧ p.card = 3 := by
  obtain ⟨a,ha⟩ := h.wj
  obtain ⟨b,hb⟩ := h.symm.wj
  rw [Finset.mem_inter, mem_outside] at ha hb
  have l := h.left.legal_insert ha.1
  have r := h.right.legal_insert hb.1
  have d : Disjoint (insert a (H.narrow x)) (insert b (H.narrow y)) := by
    apply Finset.disjoint_left.mpr
    intro c hx hy
    have mx := l.subset hx
    have my := r.subset hy
    rcases Finset.mem_insert.mp hx with rfl|nx
    · exact ha.2 my
    rcases Finset.mem_insert.mp hy with rfl|ny
    · exact hb.2 mx
    rcases h.swap mx my with ⟨-,w⟩|⟨w,-⟩
    · exact Finset.disjoint_left.mp h.right.narrow_disjoint ny w
    · exact Finset.disjoint_left.mp h.left.narrow_disjoint nx w
  have hc : (insert a (H.narrow x)).card = 3 := by
    rw [Finset.card_insert_of_notMem
      (Finset.disjoint_right.mp h.left.narrow_disjoint ha.1), h.left.narrow_card]
  have eq : insert b (H.narrow y) = (insert a (H.narrow x))ᶜ := by
    apply Finset.eq_of_subset_of_card_le (fun _ m =>
      Finset.mem_compl.mpr (Finset.disjoint_right.mp d m))
    rw [Finset.card_compl, hc, Finset.card_insert_of_notMem
      (Finset.disjoint_right.mp h.right.narrow_disjoint hb.1), h.right.narrow_card]
    decide
  exact ⟨_,l,eq ▸ r,hc⟩

theorem letter (l : H.Letter x p) : (p ∩ H.M y).Nonempty := by
  rcases l.singleton_or_blocker with ⟨a,ha,rfl⟩|b
  · exact ⟨a, Finset.mem_inter.mpr ⟨by simp,h.outside (mem_outside.mpr ha)⟩⟩
  rcases h.left.blocker_iff_pair.mp b with rfl|rfl
  · exact h.nw.mono (Finset.inter_subset_inter (by rfl) h.right.wide_subset)
  · exact h.wn.mono (Finset.inter_subset_inter (by rfl) h.right.narrow_subset)

theorem first_tie [H.ArcRules] (lt : dist x y < 2) (dy : dist y z = 1)
    (k : H.OnKnot x z) : H.NTie x z := by
  obtain ⟨k,rfl,hz⟩ := k
  rcases k.arc.body_or_tip hz with ⟨t,ht,rfl⟩|⟨b,rfl⟩
  · obtain ⟨_,ha⟩ := h.nw
    rw [Finset.mem_inter] at ha
    exfalso
    apply arc_uncross h.ne lt ((dist_comm ..).trans dy) (h.right.wide_subset ha.2)
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact k.covers ⟨s,hs,rfl⟩ ha.1
  · exact k.ntie_tip b

variable [H.TieRules]

theorem not_wide (n : H.NTie x z) (w : H.WTie y z) : False := by
  -- A y-wide color a and y-outside color b both narrow at x and z
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (w.corner.ge.trans' (by decide))
  obtain ⟨b,hb⟩ := h.nj
  rw [Finset.mem_inter] at ha hb
  rw [mem_outside] at hb
  have ay := h.right.wide_subset ha.1
  have an := ((h.swap (n.right_sub ha.2) ay).resolve_right
    (fun q => Finset.disjoint_left.mp h.right.narrow_disjoint q.2 ha.1)).1
  have bn := (n.rightC.mem_iff_pairs.mp (n.left_sub hb.1)).resolve_right
    (fun m => hb.2 (w.right_sub m))
  have bad : 1 < (H.narrow x ∩ H.narrow z).card :=
    Finset.one_lt_card.mpr ⟨a,Finset.mem_inter.mpr ⟨an,ha.2⟩,b,
      Finset.mem_inter.mpr ⟨hb.1,bn⟩,fun e => hb.2 (e ▸ ay)⟩
  exact bad.ne' n.n_meet

variable [H.Good] [H.HasParity]

theorem second_tie (lt : dist x y < 2) (dy : dist y z = 1)
    (n : H.NTie x z) : H.NTie y z := by
  have t : H.CTie y z := ⟨h.right,n.rightC,dy⟩
  rcases t.cases_table with q|m|w|c|c
  · exact (visible h.ne lt n.dist_eq (fun _ l _ => h.letter l) q).elim
  · exact m
  · exact (h.not_wide n w).elim
  · obtain ⟨_,ha⟩ := h.nw
    rw [Finset.mem_inter, c.crystal.2, mem_outside] at ha
    exact (ha.2 (n.left_sub ha.1)).elim
  · obtain ⟨_,ha⟩ := h.jw
    rw [Finset.mem_inter, ← c.match_eq, mem_outside] at ha
    exact (ha.1 (n.right_sub ha.2)).elim

variable [H.ArcRules] [H.ResidualPaletteSeparation] {s : Pipes.Score H} (v : Tag.Valid s H.wide)
include v

theorem facing (lt : dist x y < 2) (dx : dist x z = 1) (dy : dist y z = 1) :
    H.NTie x z ∧ H.narrow z = H.M x ∩ H.M y := by
  have n : H.NTie x z := by
    obtain ⟨_,l,r,hc⟩ := h.triples
    rcases v.pinwheel l r hc h.ne lt dx dy with k|k|⟨k,-,hb|hb⟩
    · exact h.first_tie lt dy k
    · rw [dist_comm] at lt
      exact h.symm.second_tie lt dx (h.symm.first_tie lt dx k)
    · exact (k.body_not_crown hb.1 h.left).elim
    · exact (k.body_not_crown hb.1 h.right).elim
  exact ⟨n,Finset.eq_of_subset_of_card_le
    (Finset.subset_inter n.right_sub (h.second_tie lt dy n).right_sub)
    (by rw [h.two,n.rightC.narrow_card])⟩

theorem crossed : 2 ≤ dist x y := by
  by_contra! lt
  obtain ⟨z,w,ne,dx,dy,ex,ey⟩ := TwoCircles.exists_two h.ne lt
  obtain ⟨n,en⟩ := h.facing v lt dx dy
  obtain ⟨m,em⟩ := h.facing v lt ex ey
  exact ne (n.ledge.unique n.rightC.split
    ((em.trans en.symm) ▸ m.rightC.split) n.symm.dist_eq m.symm.dist_eq)

end CrossedPair

theorem Tag.Valid.crossing [H.Good] [H.HasParity] [H.ResidualPaletteSeparation]
    [H.SignatureRules] [H.TieRules] [H.ArcRules]
    {s : Pipes.Score H} (v : Tag.Valid s H.wide) : H.CrossingRules where
  arc_rule := v.arc_rule
  pinwheel := v.pinwheel
  free_hit := v.free_hit
  crossed a b c d e f g h := CrossedPair.crossed ⟨a,b,c,d,e,f,g,h⟩ v

end OAI.Geometry.PlaneColoring.Cover
