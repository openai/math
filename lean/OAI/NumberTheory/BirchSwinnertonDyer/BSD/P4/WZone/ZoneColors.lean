module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ZoneSlice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass

/-!
# Splitting cuts with more than one color
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
open P2 SharedCat
open scoped Classical Cut

variable {I : Type}
variable {F : Level}
variable {i j : I} {v : Place ℚ} {q q' : Cut Pole} {p : Nat.Primes}

section

/-- Supported at one place. -/
def Over (v : Place ℚ) (q : Cut Pole) : Prop := ∃ s, q ≤ WKey.duration v s

lemma WFAt.over (h : (pin i v q).WFAt p) : Over v q := h.2

lemma Over.of_le (hq : Over v q) (h : q' ≤ q) : Over v q' :=
  hq.imp fun _ hs => h.trans hs

lemma Over.add (hq : Over v q) (hq' : Over v q') : Over v (q+q') :=
  let ⟨s,hs⟩ := hq
  let ⟨t,ht⟩ := hq'
  ⟨s+t, by rw [WKey.duration_add]; exact add_le_add hs ht⟩

lemma Over.off (hq : Over v q) {x} (hx : x ∉ Label.baseSet v) : q.val x = 0 := by
  obtain ⟨s,hs⟩ := hq
  refine le_antisymm ((hs x).trans ?_) (q.2 _)
  change s.val * (Label.baseSet v).indicator 1 x ≤ _
  simp [hx]

lemma Over.le (hq : Over v q) (h : ∀ w : PlaceOver v, q.val w.lab ≤ q'.val w.lab) :
    q ≤ q' := by
  intro x
  induction x using PlaceOver.lab_cases v with
  | onLab => exact h _
  | off x hx => rw [hq.off hx]; exact q'.2 _

lemma over_of_off (h : ∀ x ∉ Label.baseSet v, q.val x = 0) : Over v q := by
  obtain ⟨b,hb,hq⟩ := q.val.exists_bound
  refine ⟨⟨b,hb⟩,fun x => ?_⟩
  change q.val x ≤ b * (Label.baseSet v).indicator 1 x
  by_cases hx : x ∈ Label.baseSet v
  · simpa [hx] using (le_abs_self _).trans (hq x)
  · simp [hx, h x hx]

end

section Pin

variable (F v q)

def pinColors : Set (Place F) :=
  {c | ∃ w : PlaceOver v, 0 < q.val w.lab ∧ w.val.res F = c}

lemma finite_pinColors : (pinColors F v q).Finite :=
  (F.finite_base v).subset fun _ ⟨w,_,he⟩ => he ▸ (w.val.below F).trans w.property

lemma pinColors_mono : Monotone (pinColors F v) :=
  fun _ _ h _ ⟨w,hw,he⟩ => ⟨w,hw.trans_le (h _),he⟩

variable {v q}

lemma Labels.pinColor_mem {g} (h : (pin i v q).Labels g) :
    pinColor F v (g i) ∈ pinColors F v q :=
  ⟨_,h,rfl⟩

lemma Over.pin_pos (hq : Over v q) (hne : q ≠ 0) :
    ∃ g : GQ, 0 < q.val (g • PlaceOver.origin v).lab := by
  by_contra! hu
  refine hne (le_antisymm (hq.le fun w => ?_) (by exact q.2))
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq GQ (PlaceOver.origin v) w
  exact hu g

lemma piecePin_mono {c} (h : q ≤ q') :
    piecePin F v q c ≤ piecePin F v q' c := by
  intro x
  induction x using PlaceOver.lab_cases v with
  | onLab =>
    rw [piecePin_lab,piecePin_lab]
    split
    · exact h _
    · exact le_rfl
  | off x hx => rw [piecePin_off _ _ _ _ hx,piecePin_off _ _ _ _ hx]

variable {F}

lemma Over.le_piecePin (hq : Over v q)
    {c : Place F} (h : ∀ d ∈ pinColors F v q, d = c) :
    q ≤ piecePin F v q c := by
  refine hq.le fun w => ?_
  rw [piecePin_lab]
  split
  · exact le_rfl
  · rename_i hn; exact le_of_not_gt fun hw => hn (h _ ⟨w,hw,rfl⟩)

lemma splitPin (hq : ¬ (pinColors F v q).Subsingleton) :
    ∃ r s : Cut Pole, r+s=q ∧ apart r.val s.val ∧
      (pinColors F v r).ncard < (pinColors F v q).ncard ∧
      (pinColors F v s).ncard < (pinColors F v q).ncard := by
  unfold Set.Subsingleton at hq
  push Not at hq
  obtain ⟨c,hc,d,hd,ne⟩ := hq
  have hr := piecePin_le F v q c
  refine ⟨_,_,Cut.add_diff hr,?_,?_,?_⟩
  · intro x
    rw [Cut.coe_diff, Pole.sub_apply]
    induction x using PlaceOver.lab_cases v with
    | onLab =>
      rw [piecePin_lab]
      split
      · right; rw [sub_self]
      · left; rfl
    | off x hx => left; exact piecePin_off _ _ _ _ hx
  · refine Set.ncard_lt_ncard ⟨pinColors_mono _ _ hr,fun h => ?_⟩ (finite_pinColors ..)
    obtain ⟨w,hw,he⟩ := h hd
    rw [piecePin_lab,he,_root_.ite_eq_right ne.symm] at hw
    exact lt_irrefl _ hw
  · have hs : Cut.diff hr ≤ q := le_trans le_add_self (Cut.add_diff hr).le
    refine Set.ncard_lt_ncard ⟨pinColors_mono _ _ hs,fun h => ?_⟩ (finite_pinColors ..)
    obtain ⟨w,hw,he⟩ := h hc
    rw [Cut.coe_diff, Pole.sub_apply, piecePin_lab,he,_root_.ite_eq_left rfl,sub_self] at hw
    exact lt_irrefl _ hw

end Pin

section Edge

variable {e e' : Cut Seam}

def edgeColors (F : Level) (e : Cut Seam) : Set F.G :=
  {c | ∃ x : TimeAxis, 0 < e.val x ∧ F.res x.g = c}

lemma edgeColors_mono (F) : Monotone (edgeColors F) :=
  fun _ _ h _ ⟨x,hx,he⟩ => ⟨x,hx.trans_le (h _),he⟩

lemma Labels.edgeColor_mem (F : Level) {g} (h : (edge i j e).Labels g) :
    F.res (g i / g j) ∈ edgeColors F e :=
  let ⟨_,ht⟩ := h
  ⟨_,ht,rfl⟩

lemma edge_pos (hne : e ≠ 0) : ∃ t g, 0 < e.val ⟨t,g⟩ := by
  by_contra! hu
  refine hne (le_antisymm ?_ e.2)
  intro x; exact hu x.t x.g

lemma exists_labels_edge (hij : i ≠ j) (hne : e ≠ 0) :
    ∃ g, (edge i j e).Labels g := by
  obtain ⟨t,g,hg⟩ := edge_pos hne
  refine ⟨fun k => if i=k then g else 1,t,?_⟩
  simpa [hij]

lemma pieceEdge_mono {c} (h : e ≤ e') :
    pieceEdge F e c ≤ pieceEdge F e' c := by
  intro x
  rw [pieceEdge_apply,pieceEdge_apply]
  split
  · exact h _
  · exact le_rfl

lemma le_pieceEdge {c} (h : ∀ d ∈ edgeColors F e, d = c) :
    e ≤ pieceEdge F e c := by
  intro x
  rw [pieceEdge_apply]
  split
  · exact le_rfl
  · rename_i hn; exact le_of_not_gt fun hx => hn (h _ ⟨x,hx,rfl⟩)

lemma splitEdge (he : ¬ (edgeColors F e).Subsingleton) :
    ∃ r s : Cut Seam, r+s=e ∧ apart r.val s.val ∧
      (edgeColors F r).ncard < (edgeColors F e).ncard ∧
      (edgeColors F s).ncard < (edgeColors F e).ncard := by
  unfold Set.Subsingleton at he
  push Not at he
  obtain ⟨c,hc,d,hd,ne⟩ := he
  have hr := pieceEdge_le F e c
  refine ⟨_,_,Cut.add_diff hr,?_,?_,?_⟩
  · intro x
    rw [Cut.coe_diff,Seam.toProfile_sub, Profile.sub_apply,pieceEdge_apply]
    split
    · right; rw [sub_self]
    · left; rfl
  · refine Set.ncard_lt_ncard ⟨edgeColors_mono _ hr,fun h => ?_⟩
    obtain ⟨x,hx,he⟩ := h hd
    rw [pieceEdge_apply,he,_root_.ite_eq_right ne.symm] at hx
    exact lt_irrefl _ hx
  · have hs : Cut.diff hr ≤ e := le_trans le_add_self (Cut.add_diff hr).le
    refine Set.ncard_lt_ncard ⟨edgeColors_mono _ hs,fun h => ?_⟩
    obtain ⟨x,hx,he⟩ := h hc
    rw [Cut.coe_diff,Seam.toProfile_sub, Profile.sub_apply, pieceEdge_apply, he, _root_.ite_eq_left rfl,
      sub_self] at hx
    exact lt_irrefl _ hx

end Edge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
