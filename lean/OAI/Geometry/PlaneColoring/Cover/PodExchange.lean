module

public import OAI.Geometry.PlaneColoring.Cover.Pod.Tokens

/-!
# Witnesses for pod exchanges

A token detects a pod exchange if its comparisons distinguish the two fill options.
Locating such a token also gives protection. At a narrow occurrence, the gates lead
to three colors, including a companion.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}

def Pod.Detect (P : H.Pod) (s : H.Token) : Prop := P.R.nu s ≠ P.E.nu s

def Token.Protected (s : H.Token) : Prop := ∀ P : H.Pod, ¬P.Detect s

namespace Pod

theorem Detect.split (h : P.Detect s) (c : Bool) : P.R.nu s ≠ c ∨ P.E.nu s ≠ c :=
  or_iff_not_imp_left.mpr fun hn e => h ((not_ne_iff.mp hn).trans e.symm)

variable [H.Knots] [H.Shapes]

theorem Detect.color (h : P.Detect s) : s.color = P.fill := by
  rcases h.split false with h | h
  · exact (nu_color (Bool.eq_true_of_not_eq_false h)).symm.trans P.R_color
  · exact (nu_color (Bool.eq_true_of_not_eq_false h)).symm.trans P.E_color

variable (P)

theorem base_not_root (Q : H.Pod) : P.root.x ∉ Q.base.trace := by
  intro h
  obtain ⟨T,e,hr⟩ := P.sg_root_front (.pod Q) (Q.side_front Q.base_mem h)
  obtain rfl := Shape.pod_inj.mp e
  rw [hr] at h
  exact Q.R_jump.not_live (Q.E_arc.live h)

theorem detect_partner : P.Detect P.partner.boss := by
  have j := P.partner.R_jump.symm
  rw [P.partner_root, P.partner_center, P.partner_fill] at j
  have hc := P.E_arc.clash j.left j.right
  unfold Detect
  rw [P.R_jump.compare j]
  exact (clash_symm hc).symm

theorem R_ne_E : P.R ≠ P.E :=
  fun e => P.detect_partner (by rw [e])

/-- A side through the root not carrying the center color must be a leg of
the twin. Its arc center is on the base of the twin's partner. -/
theorem sb_twin (hk : P.root.x ∈ k.trace) (hn : P.center ∉ H.narrow k.x) :
    ∃ Q, P.Twin Q ∧ k.x ∈ Q.partner.base.trace := by
  obtain ⟨S,hs,-⟩ := Shapes.side k
  obtain ⟨Q,rfl,hr⟩ := P.sg_root_front S (S.side_front hs hk)
  have hc : Q.center ∈ H.narrow k.x := Q.center_side hs
  refine ⟨Q, ⟨hr, fun e => hn (e.symm ▸ hc)⟩, ?_⟩
  change k ∈ Q.sides at hs
  rw [Q.sides_eq] at hs
  rcases hs with (rfl : k = Q.base) | ⟨i,rfl⟩
  · exact (P.base_not_root Q hk).elim
  rw [← Q.partner_ear]
  exact (Q.partner.base_adj i).mem

variable {P}

/-- Exchange location lemma. -/
theorem Detect.exchange_loc [H.Good] [H.HasParity] (h : P.Detect s) (hb : b ∈ P.mates)
    (g : Gate y P.fill b s t) :
    y ∈ frontier P.partner.K ∨ ∃ Q, P.Twin Q ∧ y ∈ Q.partner.base.trace := by
  rcases P.mates_cases hb with rfl|⟨i,rfl⟩
  · -- Center companion
    rcases h.split (P.boss.nu t) with d|d
    · obtain ⟨k,e,hk,-⟩ := P.R_jump.clash g d
      obtain ⟨Q,rfl,hr⟩ := P.sg_knot_root k e
      rw [← Q.partner_base] at hk
      by_cases he : P = Q
      · subst Q
        exact .inl (P.partner.side_front P.partner.base_mem hk)
      · exact .inr ⟨Q, ⟨hr,he⟩, hk⟩
    · left
      rw [← P.E_arc.center_of_clash g.left g.right d, ← P.partner_root]
      exact Shapes.vertex_front _ P.partner.root_mem
  · -- Wide companion
    rcases h.split ((P.bar i).nu t) with d|d
    · have f := P.R_bar i
      have j := f.jump_of_clash g P.root.crown (P.R_bar_live i) d
      obtain ⟨k,rfl,hk,hk'⟩ := j.clash f (clash_symm d)
      exact .inr (P.sb_twin hk fun hn =>
        ((pair_mem hk'.pair).mp hn).elim P.sg_CF (P.sg_CW i))
    · obtain ⟨k,e,hk,-⟩ := (P.E_jump i).clash g d
      have : k = P.ear i :=
        of_not_not fun hn => P.ear_single i ⟨k,P.ear i,e,rfl,hn⟩
      rw [this, ← P.partner_leg] at hk
      exact .inl (P.partner.side_front (P.partner.leg_mem i) hk)

theorem Detect.exchange [H.Good] [H.HasParity] (h : P.Detect s) (hb : b ∈ P.mates)
    (g : Gate y a b s t) :
    s = P.partner.boss ∨ ∃ Q, P.Twin Q ∧ y ∈ Q.partner.base.trace ∧ s = Q.partner.E := by
  obtain rfl := g.left.col.symm.trans h.color
  rcases h.exchange_loc hb g with hy|⟨Q,hq,hy⟩
  · left
    exact g.left.unique (P.partner_center ▸ P.partner.boss_front hy)
  · right
    refine ⟨Q,hq,hy,g.left.unique ?_⟩
    rw [hq.fill, ← Q.partner_fill]
    exact Q.partner.E_arc.left hy

theorem Detect.post_gate [H.Good] [H.HasParity] (h : P.Detect s) (hs : s.Posted)
    (hb : b ∈ P.mates) (g : Gate y a b s t) :
    ∃ Q, P.Twin Q ∧ y ∈ Q.partner.base.trace ∧ s = Q.partner.E :=
  (h.exchange hb g).resolve_left (fun e => erased _ (e ▸ hs))

/-! ## Protection -/

omit [H.Shapes] in
/-- Pigeonhole: a palette of at least three other colors contains a companion. -/
theorem hits_mates (P : H.Pod) {p : Palette} (hc : 3 ≤ p.card) (hn : P.fill ∉ p) :
    ∃ a ∈ p, a ∈ P.mates := by
  by_contra! h
  have hss : P.mates ⊆ (insert P.fill p)ᶜ := by
    intro a ha
    rw [Finset.mem_compl, Finset.mem_insert]
    rintro (rfl|hap)
    · exact P.fill_not_mates ha
    · exact h a hap ha
  have hl := Finset.card_le_card hss
  rw [P.mates_card, Finset.card_compl, Finset.card_insert_of_notMem hn] at hl
  change 3 ≤ 6 - _ at hl
  omega

theorem Detect.has_gate (h : P.Detect s) (ha : s.At x a) (hc : H.Crown x)
    (hn : a ∈ H.narrow x) : ∃ b ∈ P.mates, ∃ t, Gate x a b s t := by
  have hl : 3 ≤ ((H.M x).erase a).card := by
    rw [Finset.card_erase_of_mem ha.mem, hc.card_four]
  obtain ⟨b,hb,hm⟩ := P.hits_mates hl (by rw [← h.color, ha.col]; exact Finset.notMem_erase _ _)
  obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
  exact ⟨b,hm,_,ha.gate (H.at_tok hb) hc hn hne.symm⟩

variable [H.Good] [H.HasParity]

namespace Detect

theorem narrow (h : P.Detect s) (hs : s.Posted) (ha : s.At x a) (hc : H.Crown x)
    (hn : a ∈ H.narrow x) :
    ∃ Q, P.Twin Q ∧ x ∈ Q.partner.base.trace ∧ s = Q.partner.E := by
  obtain ⟨_,hm,_,g⟩ := h.has_gate ha hc hn
  exact h.post_gate hs hm g

theorem boss (h : P.Detect Q.boss) : Q = P.partner := by
  obtain ⟨_,hm,_,g⟩ := h.has_gate (Q.boss_vertex Q.root_mem) Q.root.crown Q.sg_C
  rcases h.exchange hm g with e|⟨T,_,ht,_⟩
  · exact Shape.pod_inj.mp (boss_inj _ _ e)
  · exact (Q.base_not_root T.partner ht).elim

theorem ear (h : P.Detect s) (hs : s.Posted) (Q : H.Pod) (i)
    (ha : s.At (Q.ear i).x a) (hn : a ∈ H.narrow (Q.ear i).x) :
    P.Twin Q.partner ∧ s = Q.E := by
  obtain ⟨T,ht,hb,rfl⟩ := h.narrow hs ha (Q.ear i).crown hn
  obtain rfl := Shape.pod_inj.mp (unique_single (.pod Q) (Q.ear_mem i) (Q.ear_single i)
    (.pod T.partner) (T.partner.side_front T.partner.base_mem hb))
  exact ⟨ht, rfl⟩

theorem detects_E (h : P.Detect Q.E) (hs : Q.E.Posted) : P.Twin Q.partner :=
  (h.ear hs Q false (Q.E_at false) (pair_left (Q.ear_narrow _))).1

end Detect

theorem R_protected (P : H.Pod) (hs : P.R.Posted) : P.R.Protected := by
  intro _ h
  obtain ⟨Q,_,hq,_⟩ := h.narrow hs P.R_at P.root.crown P.sg_F
  exact P.base_not_root Q.partner hq

theorem bar_protected (P : H.Pod) (hp : P.Kept) (i) : (P.bar i).Protected := by
  intro _ h
  obtain ⟨_,he⟩ := h.ear (P.bar_root_occ hp i).posted P i (P.bar_ear i)
    (pair_right (P.ear_narrow i))
  exact P.sg_FW i (by rw [← P.bar_color, he, P.E_color])

end Pod
end OAI.Geometry.PlaneColoring.Cover
