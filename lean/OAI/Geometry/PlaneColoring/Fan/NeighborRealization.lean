module

public import OAI.Geometry.PlaneColoring.Fan.RailClusters
public import OAI.Geometry.PlaneColoring.Fan.Schema.Neighbor

/-! # Realizing the neighbor rules -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan

open FiniteModel Schema Filter

variable {H : Cover}

def Transverse (x : ℂ) (θ : ℝ) (p : ℂ → Prop) :=
  ∃ φ, ray θ ≠ ray φ ∧ ray θ ≠ -ray φ ∧ p (x + ray φ)

lemma Frame.ray_angle_inj {l} (f : Frame H l) {d e : D} (hd : d.ok l) (he : e.ok l)
    (h : ray (f.angle d) = ray (f.angle e)) : d = e := by
  have eq := ray_injOn_Ico _ (f.angle_mem hd) (f.angle_mem he) h
  rcases lt_trichotomy d.toNat e.toNat with lt|eq'|lt
  · exact (ne_of_lt (f.angle_lt hd he lt) eq).elim
  · exact BitVec.toNat_inj.mp eq'
  · exact (ne_of_lt (f.angle_lt he hd lt) eq.symm).elim

namespace Model

variable {s : Stage} (m : Model H s) {v : V} {d : D}

def neighbor : Neighbor s where
  toVertex := m.vertex
  many i v d t := 2 ≤ ((m.frame i).sample (m.point i v) d t).card
  miss i v d t p := ∃ q, m.rail i v d t q ∧ Disjoint (palette p) q
  omits i v p := ∃ q, H.Letter (m.point i v) q ∧ Disjoint (palette p) q
  transM i v d a := Transverse (m.point i v) ((m.frame i).angle d) fun y => color a ∈ H.M y
  transE i v d p := Transverse (m.point i v) ((m.frame i).angle d) fun y =>
    PairHas (palette p) (H.Edge y)
  eitherB i v d p := m.rail i v d false (palette p) ∨ m.rail i v d true (palette p)

lemma step (i) (hs : Step s.lot v d) :
    m.point i (v.step d) = m.point i v + ray ((m.frame i).angle d) :=
  m.point_step i hs.1 hs.2

lemma step_dist (i) (hs : Step s.lot v d) :
    dist (m.point i v) (m.point i (v.step d)) = 1 := by rw [m.step i hs]; simp

private lemma trans_step (i) {e : D}
    (g : Step s.lot v d ∧ e.ok s.lot ∧ e ≠ d ∧ e ≠ d.opp)
    {p : ℂ → Prop} (h : p (m.point i (v.step e))) :
    Transverse (m.point i v) ((m.frame i).angle d) p := by
  obtain ⟨hs,he,ne,ne'⟩ := g
  rw [m.point_step i hs.1 he] at h
  refine ⟨_,fun eq => ne ((m.frame i).ray_angle_inj he hs.2 eq.symm),fun eq => ne' ?_,h⟩
  apply (m.frame i).ray_angle_inj he hs.2.opp
  rw [(m.frame i).ray_angle_opp hs.2,eq,neg_neg]

variable [H.Good]

theorem neighbor_rules : NeighborRules m.neighbor := by
  constructor
  case prev => exact m.vertex_rules
  all_goals dsimp only [neighbor,vertex,view,rail,Stage.Rigid,Stage.All]
  case rigid_many =>
    rintro v d t ⟨hv,hd⟩ i j
    rw [m.sample_fixed i j hv hd]
  case rigid_omits =>
    intro v p hv i j
    rw [m.point_fixed i j hv]
  case rigid_miss =>
    rintro v d t p ⟨hv,hd⟩ i j
    rw [m.point_fixed i j hv, m.angle_fixed i j hd]
  case rigid_transM | rigid_transE | rigid_eitherB =>
    rintro v d a ⟨hv,hd⟩ i j
    rw [m.point_fixed i j hv, m.angle_fixed i j hd]

  case cluster_letter => exact fun _ _ _ _ _ h => h.letter
  case railY_def =>
    intro v d t a ha i
    rw [palette_single ha]
    constructor
    · rintro ⟨p,hp,hap⟩
      by_cases ho : ∃ b ∈ p, b ≠ color a
      · obtain ⟨b,hb,ne⟩ := ho
        right; refine .intro b ne ?_
        rw [palette_pair ha (codeC_lt b),color_codeC]
        exact ⟨by simp [ne.symm],p,hp, Finset.insert_subset hap (Finset.singleton_subset_iff.mpr hb)⟩
      · left
        push Not at ho
        rwa [← Finset.eq_singleton_iff_unique_mem.mpr ⟨hap,ho⟩]
    · rintro (h|⟨b,⟨hb,_⟩,_,p,hp,hs⟩)
      · exact ⟨_,h,by simp⟩
      · rw [palette_pair ha hb] at hs
        exact ⟨p,hp,hs (by simp)⟩
  case railE_def =>
    intro v d t p hp i
    have hc := palette_two.mpr hp
    rw [and_iff_right hc]
    constructor
    · rintro ⟨q,hq,hs⟩
      rcases hs.eq_or_ssubset with e|lt
      · left; rwa [e]
      obtain ⟨a,ha,na⟩ := Finset.exists_of_ssubset lt
      have hw := (Finset.card_lt_card lt).trans_le (m.letter_width hq.letter)
      rw [hc] at hw
      right
      refine ⟨codeC a,⟨hw,codeC_lt _,by rwa [has_codeC]⟩,?_⟩
      rw [palette_or,palette_single (codeC_lt a),color_codeC,Finset.union_singleton,
        Finset.eq_of_subset_of_card_le (Finset.insert_subset ha hs) (by
          rw [Finset.card_insert_of_notMem na,hc]
          exact (m.letter_width hq.letter).trans (width_le _))]
      exact hq
    · rintro (h|⟨a,_,h⟩)
      · exact ⟨_,h,Finset.Subset.refl _⟩
      · rw [palette_or] at h
        exact ⟨_,h,Finset.subset_union_left⟩
  case miss_def =>
    intro v d t p i
    constructor
    · rintro ⟨q,hq,hd⟩
      have hs : q ⊆ palette (~~~p) := by
        rw [palette_not]; exact fun a ha => Finset.mem_compl.mpr (Finset.disjoint_right.mp hd ha)
      rcases hs.eq_or_ssubset with rfl|lt
      · exact .inl ⟨m.letter_pal hq.letter,hq⟩
      rw [palette_not] at lt
      obtain ⟨a,ha,na⟩ := Finset.exists_of_ssubset lt
      have hc := Finset.card_lt_card lt
      rw [Finset.card_compl,palette_card,show Fintype.card Color = 6 from rfl] at hc
      have := hq.letter.nonempty.card_pos
      right; refine ⟨codeC a,⟨?_,codeC_lt _,by rw [has_codeC]; exact Finset.mem_compl.mp ha⟩,
        q,hq,?_⟩
      · change p.card.toNat < 5; omega
      rw [palette_or,Finset.disjoint_union_left,palette_single (codeC_lt a),color_codeC]
      exact ⟨hd,by simpa⟩
    · rintro (⟨_,h⟩|⟨a,_,q,hq,hd⟩)
      · exact ⟨_,h,by rw [palette_not]; exact disjoint_compl_right⟩
      · rw [palette_or,Finset.disjoint_union_left] at hd
        exact ⟨q,hq,hd.1⟩
  case railH_def =>
    intro v d t a ha i
    rw [palette_single ha]
    simp
  case miss_hits =>
    rintro v d t p i ⟨q,hq,hd⟩
    obtain ⟨a,ha⟩ := hq.letter.nonempty
    exact .intro a (by rw [palette_not, Finset.mem_compl]; exact Finset.disjoint_right.mp hd ha)
      ⟨q,hq,by rwa [color_codeC]⟩
  case miss_step =>
    rintro v d t p a ha i ⟨q,hq,hd⟩ hn
    refine ⟨q,hq,?_⟩
    rw [palette_or, Finset.disjoint_union_left,palette_single ha,Finset.disjoint_singleton_left]
    exact ⟨hd,fun h => hn ⟨q,hq,h⟩⟩
  case eitherB_def => exact fun _ _ _ _ => Iff.rfl
  case eitherB_letter =>
    rintro v d p i (h|h) <;> exact h.letter

  case sample_some =>
    intro v d t i
    obtain ⟨a,ha⟩ := ((m.frame i).cluster (m.point i v) d t).letter.nonempty
    exact .intro a (by simpa)
  case sample_width =>
    intro v d t p hp i h
    have hw := (Finset.card_le_card h.sub).trans (m.letter_width ((m.frame i).cluster _ _ _).letter)
    rw [palette_card,hp,cast_add_one] at hw
    · omega
    · rw [BitVec.le_def]
      exact (BitVec.le_def.mp (width_le _)).trans (by decide)
  case sample_exact =>
    intro v d t p i h
    rw [h.eq]
    exact (m.frame i).cluster _ _ _
  case sample_railY => exact fun _ _ _ _ i h => ⟨_,(m.frame i).cluster _ _ _,h⟩
  case sample_railH => exact fun _ _ _ _ i h => h _ ((m.frame i).cluster _ _ _)

  case many_of_pair => exact fun _ _ _ _ _ g _ ha hb => Finset.one_lt_card.mpr ⟨_,ha,_,hb,g.ne⟩
  case many_further =>
    intro v d t a _ i h
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
    by_cases e : x = color a
    · exact .intro y (e ▸ ne.symm) (by simpa)
    · exact .intro x e (by simpa)
  case many_present =>
    intro v d t a i hc ha
    exact Cover.Blocker.subset ⟨((m.frame i).cluster _ _ _).letter,hc⟩ ha
  case single_absent => exact fun _ _ _ _ i hn => letter_one ((m.frame i).cluster _ _ _).letter hn
  case many_four =>
    intro v d t i hc
    exact (Nat.add_le_add_right hc 2).trans
      (Cover.Blocker.two_more ⟨((m.frame i).cluster _ _ _).letter,hc⟩)

  case sample_rot =>
    intro v d t a hd i h
    exact Finset.disjoint_left.mp ((m.frame i).sample_rot_disjoint hd _ _) h
  case sample_step =>
    intro v d e t a hs i h
    exact Finset.disjoint_left.mp ((m.frame i).sample_translated (m.step_dist i hs) d t) h

  case omits_choice =>
    rintro v p i ⟨q,hq,hd⟩
    have h' : H.Letter _ (palette (mask q)) := (palette_mask q).symm ▸ hq
    exact ⟨_,⟨m.letter_pal h',by rwa [Mask.disj_iff,palette_mask]⟩,h'⟩
  case omits_blocker => exact fun _ _ hc _ h => (blocker hc h).exists_disjoint (.inl rfl)
  case omits_edge =>
    rintro v p i ⟨_,_,_,e,h⟩
    rw [e]; exact h.exists_disjoint (.inl rfl)
  case omits_blocker_at =>
    exact fun _ _ _ g i h => (blocker g.2 h).exists_disjoint (.inr (m.step_dist i g.1))
  case omits_edge_at =>
    rintro v d p hs i ⟨_,_,_,e,h⟩
    rw [e]; exact h.exists_disjoint (.inr (m.step_dist i hs))

  case shared_contact => exact fun _ _ _ hs i h h' => ⟨_,m.step_dist i hs,h,h'⟩

  case R_unique =>
    rintro v d e p ⟨hs,he,ne⟩ i ⟨a,b,_,eq,h⟩ hr hr'
    rw [m.step i hs] at hr
    rw [m.point_step i hs.1 he] at hr'
    have := (hr'.getR eq).unique (dist_add_ray' ..) h (hr.getR eq) (dist_add_ray' ..)
    exact ne ((m.frame i).ray_angle_inj he hs.2 (add_left_cancel this))
  case R_other =>
    rintro v d p hs i ⟨a,b,ne,e,h⟩ hm
    have sub := hm.sub
    rw [e] at sub
    exact ⟨_,_,ne,e,sub (by simp),sub (by simp),_,(dist_comm ..).trans (m.step_dist i hs),h⟩
  case R_rail =>
    rintro v d p hs i ⟨a,b,ne,e,h⟩ he
    rw [m.step i hs] at he
    obtain ⟨q,hq⟩ := frequently_exists.mp (h.arcs (he.getEdge e))
    obtain ⟨_,_,ha,hb⟩ := hq.exists
    rw [e]
    have hc : ({a,b} : Palette).card = 2 := by simp [ne]
    have sub : ({a,b} : Palette) ⊆ q := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    rcases cluster_or (hq.mono fun _ j => j.1) with h|h
    · exact .inl ⟨hc,_,h,sub⟩
    · exact .inr ⟨hc,_,h,sub⟩

  case R_of_rail =>
    rintro v d t p hs i ⟨_,q,hq,sub⟩ ⟨a,b,ne,e,h⟩
    rw [e] at sub
    rw [m.step i hs] at h
    refine ⟨_,_,ne,e,h.on_circle ?_⟩
    exact hq.freq.mono fun _ hr => ⟨q,hr, sub (by simp), sub (by simp)⟩
  case triple_dust =>
    rintro v d t p ⟨hs,_⟩ i hc hl
    rw [m.step i hs] at hl
    exact hl.not_live hc.live

  case transM_step | transE_step =>
    intro v d e a g i h
    exact m.trans_step i g h
  case trans_degree =>
    rintro v d a hs i hk h h' ⟨φ,ne,ne',hφ⟩
    rw [m.step i hs] at h'
    refine H.degree_of_contacts hk h (dist_add_ray ..) (dist_add_ray ..) h' hφ
      (fun eq => ne (add_left_cancel eq)) (fun eq => ne' ?_)
    linear_combination (norm := abel) eq
  case cross_single =>
    rintro v d p c ⟨hs,hc⟩ i ⟨a,b,_,e,h⟩ ⟨φ,ne,ne',hφ⟩ hw
    rw [m.step i hs] at h
    have sub := hw.sub
    rw [palette_or,palette_single hc,e, Finset.insert_union, Finset.singleton_union] at sub
    exact h.crossing_single hφ ne ne' sub

  case cross_pair =>
    rintro v d p q hs i ⟨a,b,_,e,h⟩ ⟨φ,ne,ne',c,r,_,eq,hφ⟩ hw
    rw [m.step i hs] at h
    have sub := hw.sub
    rw [palette_or,e,eq, Finset.insert_union, Finset.singleton_union] at sub
    rw [e]
    exact cluster_or (h.crossing hφ ne ne' sub).2.2.2

end Model
end OAI.Geometry.PlaneColoring.Fan
