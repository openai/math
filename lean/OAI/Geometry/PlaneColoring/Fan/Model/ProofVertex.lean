module

public import OAI.Geometry.PlaneColoring.Fan.ColorSetSemantics
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-! # Realizing the vertex rules -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan.Model

open FiniteModel Schema

variable {H : Cover} {s : Stage} (m : Model H s)

def vertex : Vertex s where
  toView := m.view
  big i v a := ∃ b c, b ≠ c ∧ H.Edge (m.point i v) (color a) b ∧ H.Edge (m.point i v) (color a) c
  zigzag i v a b := Relation.TransGen
    (fun x z => ∃ y, H.O (m.point i v) x y ∧ H.R (m.point i v) y z)
    (color a) (color b)

private lemma extra {p q w : Palette} {e} (hc : PaletteConnected w e)
    (hp : p.Nonempty) (hq : q.Nonempty) (hd : Disjoint p q)
    (hs : p ∪ q ⊆ w) (no : ∀ a ∈ p, ∀ b ∈ q, ¬ e a b) :
    ∃ c ∈ w, c ∉ p ∪ q := by
  obtain ⟨b,hb⟩ := hq
  have hb' : b ∈ w \ p := Finset.mem_sdiff.mpr
    ⟨hs (Finset.mem_union_right _ hb), Finset.disjoint_right.mp hd hb⟩
  obtain ⟨a,ha,c,hc',he⟩ := hc p (Finset.subset_union_left.trans hs) hp ⟨_,hb'⟩
  obtain ⟨hw,hp'⟩ := Finset.mem_sdiff.mp hc'
  exact ⟨_,hw,fun hm => no a ha c ((Finset.mem_union.mp hm).resolve_left hp') he⟩

private lemma two_extra {p q w : Palette} {e} (hc : ∀ c, PaletteConnected (w.erase c) e)
    (hp : p.Nonempty) (hq : q.Nonempty) (hd : Disjoint p q)
    (hs : p ∪ q ⊆ w) (no : ∀ a ∈ p, ∀ b ∈ q, ¬ e a b)

    (ho : ∃ c ∈ w, c ∉ p ∪ q) :
    (p ∪ q).card + 2 ≤ w.card := by
  obtain ⟨c, hw, hn⟩ := ho
  have he : p ∪ q ⊆ w.erase c :=
    fun a ha => Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hs ha⟩
  obtain ⟨b,hb,hb'⟩ := extra (hc c) hp hq hd he no
  have := Finset.card_lt_card (s := p ∪ q) (t := w.erase c) ⟨he,fun h => hb' (h hb)⟩
  have := Finset.card_erase_add_one hw
  omega

lemma width_le (l : Lot) : width l ≤ 3 := by unfold width; split <;> decide

lemma blocker {p : Mask} {x} (hc : 2 ≤ p.card) (h : H.Letter x (palette p)) :
    H.Blocker x (palette p) := ⟨h,by rw [palette_card]; exact hc⟩

lemma letter_one {p} {x} (h : H.Letter x p) (hc : ¬ 2 ≤ p.card) {a} (ha : a ∈ p) :
    a ∉ H.M x := by
  obtain ⟨b,hb,rfl⟩|hb := h.singleton_or_blocker
  · rwa [Finset.mem_singleton.mp ha]
  · exact (hc hb.card_ge).elim

variable [H.Good]

include m in
lemma letter_width {p} {x} (h : H.Letter x p) :
    p.card ≤ (width s.lot).toNat := by
  rcases h.singleton_or_blocker with ⟨_,_,rfl⟩|hb
  · rw [Finset.card_singleton,width]; split <;> decide
  rw [width]
  split
  next hor =>
    change p.card ≤ 2
    rcases hor with small|n
    · have : (cap s.lot).toNat < 5 := small
      have := hb.two_more.trans (m.bound x)
      omega
    · exact (m.small n _ _ hb).le
  exact hb.card_le

include m in
lemma letter_pal {p : Mask} {x} (h : H.Letter x (palette p)) : pal s.lot p := by
  rw [pal, BitVec.le_def, BitVec.le_def, ← palette_card]
  exact ⟨h.nonempty.card_pos,m.letter_width h⟩

private lemma forbid_G {p q : Mask} {x} (hp : p ≠ 0) (hq : q ≠ 0) (hd : p.disj q)
    (h : Bipartite p q fun r => H.Letter x (palette r)) :
    ((p ||| q).card + 2).toNat ≤ (H.M x).card := by
  rw [Mask.disj_iff] at hd
  have hp' := palette_nonempty hp
  have hq' := palette_nonempty hq
  have bl (a) (ha : a ∈ palette p) (b) (hb : b ∈ palette q) : H.Blocker x {a,b} := by
    have ne : a ≠ b := by rintro rfl; exact Finset.disjoint_left.mp hd ha hb
    have := h.use ha hb ne
    rw [palette_mask] at this
    exact ⟨this, by simp [ne]⟩
  have hs : palette p ∪ palette q ⊆ H.M x := by
    intro a ha
    rcases Finset.mem_union.mp ha with hap|haq
    · obtain ⟨b,hb⟩ := hq'
      exact (bl a hap b hb).subset (by simp)
    · obtain ⟨b,hb⟩ := hp'
      exact (bl b hb a haq).subset (by simp)
  have no := fun a ha b hb => (bl a ha b hb).not_live
  refine (card_add _ _).trans ?_
  rw [palette_or]
  exact two_extra (H.live_erase_connected x) hp' hq' hd hs no
    (extra (H.live_connected x) hp' hq' hd hs no)

private lemma forbid_R {p q : Mask} {x} (hp : p ≠ 0) (hq : q ≠ 0) (hd : p.disj q)
    (hc : (p ||| q).card = 5) (hm : 6 ≤ (H.M x).card) :
    ¬ Bipartite p q (fun r => PairHas (palette r) (H.R x)) := by
  intro h
  rw [Mask.disj_iff] at hd
  have he : H.M x = Finset.univ :=
    Finset.eq_univ_of_card _ ((Finset.card_le_univ _).antisymm hm)
  have hk : (palette p ∪ palette q).card = 5 := by rw [← palette_or,palette_card,hc]; rfl
  have hu : (Finset.univ : Palette).card = 6 := by decide
  have no (a) (ha : a ∈ palette p) (b) (hb : b ∈ palette q) : ¬¬ H.R x a b := by
    have ne : a ≠ b := by rintro rfl; exact Finset.disjoint_left.mp hd ha hb
    exact not_not_intro ((h.use ha hb ne).getR (palette_mask _))
  have := two_extra (Cover.annulus he) (palette_nonempty hp) (palette_nonempty hq)
    hd (Finset.subset_univ _) no (Finset.exists_mem_notMem_of_card_lt_card (by omega))
  omega

theorem vertex_rules : VertexRules m.vertex := by
  constructor
  case prev => exact m.view_rules
  all_goals dsimp only [vertex, view, Stage.All, Stage.Rigid]
  case rigid_big => intro v a hv i j; rw [m.point_fixed i j hv]
  case rigid_zigzag => intro v a b hv i j; rw [m.point_fixed i j hv]

  case m_one => exact fun v i => (H.M_nonempty _).card_pos
  case m_cap =>
    intro v i
    rw [cast_add_one m.valid.2.2.2]
    exact not_lt_of_ge (m.bound _)
  case m_mono =>
    intro v c hc i
    rw [cast_add_one (Nat.le_of_lt_succ hc)]
    exact Nat.le_of_succ_le
  case m_lower =>
    intro v p i h
    rw [← palette_card]
    exact Finset.card_le_card h.sub
  case m_upper =>
    intro v p i h
    have g : p.card ≤ 6 := by
      rw [BitVec.le_def, ← palette_card]; exact Finset.card_le_univ _
    rw [cast_add_one g, ← palette_card]
    exact not_lt_of_ge (Finset.card_le_card h.sub)

  case thru_mem => rintro v a i ⟨_,h⟩; exact h.tangent.mem
  case solid_thru => exact fun _ _ _ h => h.through
  case tame_mem => exact fun _ _ _ h => h.1
  case contact_mem => rintro v a i ⟨_,h⟩; exact h.2.1
  case big_mem => rintro v a i ⟨_,_,_,h,_⟩; exact h.left

  case hard_contact =>
    intro v a i hh hm
    obtain ⟨y,d,hy⟩ := hh _ hm
    exact ⟨y,d,hm,hy⟩
  case nonhard =>
    intro v i
    refine or_iff_not_imp_left.mpr fun hn => ?_
    unfold Cover.Hard at hn
    push Not at hn
    obtain ⟨a,ha,bad⟩ := hn
    refine .intro a ?_
    rw [color_codeC]
    exact ⟨ha, fun ⟨y,h⟩ => bad y h.1 h.2.2⟩
  case five_hard =>
    intro v i h
    obtain ⟨_,hb⟩ := H.exists_blocker h
    exact hb.hard
  case five_blocker =>
    intro v i h
    obtain ⟨p,hp⟩ := H.exists_blocker h
    refine ⟨mask p, ?_, by rw [palette_mask]; exact hp.letter⟩
    rw [multi, BitVec.le_def, BitVec.le_def, card_mask]
    exact ⟨hp.card_ge,m.letter_width hp.letter⟩

  case E_mem => exact fun _ _ _ g _ h => (h.getEdge g.pair_eq).left
  case O_mem => exact fun _ _ _ g _ h => (h.getO g.pair_eq).1
  case R_mem => exact fun _ _ _ g _ h => (h.getR g.pair_eq).left_mem

  case G_single =>
    intro v a ha i h
    rw [palette_single ha] at h
    exact letter_one h (by simp) (by simp)
  case G_big =>
    rintro v p a ⟨hc,ha⟩ i h
    exact (blocker hc h).degree ((p.has_iff a).mp ha).2
  case G_mem =>
    rintro v p a ⟨hc,ha⟩ i h
    exact (blocker hc h).subset ((p.has_iff a).mp ha).2
  case G_hard => exact fun _ _ hc _ h => (blocker hc h).hard
  case G_extra =>
    intro v p g i h
    exact (card_add _ _).trans (blocker g.1 h).two_more
  case G_pal => exact fun _ _ g _ h => g (m.letter_pal h)
  case G_complement =>
    intro v p i h h'
    exact h.not_union h' (by rw [palette_not]; simp)
  case G_nonedge =>
    rintro v p _ i h ⟨a,b,_,e,he⟩
    rw [e] at h
    exact h.not_live he.live
  case G_other =>
    intro v p hc i h
    obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp (palette_two.mpr hc)
    exact ⟨_,_,ne,e,(e ▸ blocker (by rw [hc]; decide) h :
      H.Blocker _ {a,b}).other⟩
  case G_opposite =>
    rintro v p q ⟨hp,hq⟩ i h hw
    obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp (palette_two.mpr hq)
    refine ⟨_,_,ne,e,(blocker hp h).opposite ?_⟩
    have hs := hw.sub
    rw [palette_or,e] at hs
    exact fun c hc => (Finset.mem_union.mp (hs (Finset.mem_sdiff.mp hc).1)).resolve_left
      (Finset.mem_sdiff.mp hc).2

  case E_partner =>
    intro v a ha i hm h
    obtain ⟨b,he⟩ := H.exists_edge hm h
    exact .intro b he.ne.symm ⟨_,_,he.ne, by rw [palette_pair ha (codeC_lt b), color_codeC], he⟩
  case E_second =>
    rintro v a b g i ⟨x,y,ne,hx,hy⟩
    obtain ⟨c,hc,he⟩ : ∃ c, c ≠ color b ∧ H.Edge (m.point i v) (color a) c := by
      by_cases h : x = color b
      · exact ⟨y,h ▸ ne.symm,hy⟩
      · exact ⟨x,h,hx⟩
    exact ⟨_, ⟨codeC_lt c, codeC_ne he.ne.symm, codeC_ne hc⟩, _, _, he.ne,
      by rw [palette_pair g.1 (codeC_lt c), color_codeC], he⟩

  case forbid_G => exact fun _ _ _ g _ => forbid_G g.1 g.2.1 g.2.2.1
  case forbid_R => exact fun _ _ _ g _ => forbid_R g.1 g.2.1 g.2.2.1 g.2.2.2

  case G_tame =>
    intro v a b g i h ht
    rw [g.pair_eq] at h
    have hb : H.Blocker _ _ := ⟨h, by simp [g.ne]⟩
    exact (hb.pointed ht).tame
  case O_tame => exact fun _ _ _ g _ h => (h.getO g.pair_eq).tame
  case R_solid => exact fun _ _ _ g _ h => (h.getR g.pair_eq).solid
  case R_nonedge =>
    intro v a b g i h hn
    exact (h.getR g.pair_eq).symm.solid_of_nonedge fun he => hn ⟨_,_,g.ne,g.pair_eq,he.symm⟩
  case zigzag_of =>
    rintro v a b c ⟨g,g'⟩ i ho hr
    exact .single ⟨_,ho.getO g.pair_eq,hr.getR g'.pair_eq⟩
  case zigzag_more => exact fun _ _ _ _ _ _ h h' => h.trans h'
  case zigzag_solid => exact fun _ _ _ h => (Cover.alternating h).1
  case zigzag_tame => exact fun _ _ _ h => (Cover.alternating h).2

end OAI.Geometry.PlaneColoring.Fan.Model
