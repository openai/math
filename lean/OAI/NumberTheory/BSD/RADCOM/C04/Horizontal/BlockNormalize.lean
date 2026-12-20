module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Block
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.BlockLA
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

/-!
# Normalization for disjoint block widths

A width-graded object with coherent unit and joins admits a canonical
normalizing family of arrows, to targets that multiply strictly across
disjoint blocks and have colors in the width axes. See `Laws.normal` and
`Normal.unique`. In particular this is natural for strict tensor maps
preserving tags.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.WidthBlocks
open Sheet Arr Ob

variable {C : Sheet} [C.Tensor] [C.Tag]
variable {P : WidthBlocks C} (l : P.Laws)
variable {s t u v : Finset ℕ} {A B D E : HMat ℕ}

/-! ## Picking by induction -/

private def base (A : HMat ℕ) := Classical.epsilon A.PD
private def rank (A : HMat ℕ) := (base A).card

private lemma base_eq (ha : A.PD s) : base A = s := ha.epsilon

private lemma rank_lt (ha : A.PD s) (hb : B.PD t) (ht : t.Nonempty) (h : Disjoint s t) :
    rank A < rank (A+B) := by
  rw [rank, rank, base_eq ha, base_eq (ha.add_union hb), Finset.card_union_of_disjoint h]
  exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr ht)

private structure Peel (E : HMat ℕ) where
  s : Finset ℕ
  t : Finset ℕ
  A : HMat ℕ
  B : HMat ℕ
  ha : A.PD s
  hb : B.PD t
  hs : s.Nonempty
  ht : t.Nonempty
  h : Disjoint s t
  hw : Whole A
  he : A + B = E

private lemma Peel.left (p : Peel E) : rank p.A < rank E :=
  (congrArg rank p.he) ▸ rank_lt p.ha p.hb p.ht p.h

private lemma Peel.right (p : Peel E) : rank p.B < rank E :=
  (congrArg rank ((add_comm ..).trans p.he)) ▸ rank_lt p.hb p.ha p.hs p.h.symm

variable (P) in
open Classical in
private def pick (E : HMat ℕ) : C.Arr :=
  if he : (base E).Nonempty then
    if hp : Nonempty (Peel E) then
      let p := Classical.choice hp
      pick p.A * pick p.B ⊚ (P.join p.A p.B).inv
    else
      (P.obj E).enter ↑((base E).min' he)
  else
    P.unit.inv
termination_by rank E
decreasing_by
  · exact p.left
  · exact p.right

private lemma emp : HMat.PD 0 (∅ : Finset ℕ) := HMat.pd_empty.mpr rfl

private lemma pick_zero : pick P 0 = P.unit.inv := by
  rw [pick, dite_eq_right (by rw [base_eq emp]; simp)]

private lemma pick_whole (ha : A.PD s) (hs : s.Nonempty) (hw : Whole A) :
    pick P A = (P.obj A).enter ↑(s.min' hs) := by
  have h : ¬Nonempty (Peel A) := by
    rintro ⟨p⟩
    exact p.ht.ne_empty ((hw p.ha p.hb p.h p.he).resolve_left p.hs.ne_empty)
  obtain rfl := base_eq ha
  rw [pick, dite_eq_left hs, dite_eq_right h]

private lemma pick_peel (ha : A.PD s) (hs : s.Nonempty) (hw : ¬Whole A) :
    ∃ p : Peel A, pick P A = pick P p.A * pick P p.B ⊚ (P.join p.A p.B).inv := by
  have hp : Nonempty (Peel A) := by
    obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_split ha hw
    exact ⟨⟨_, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩
  obtain rfl := base_eq ha
  exact ⟨Classical.choice hp, by rw [pick, dite_eq_left hs, dite_eq_left hp]⟩

/-! ## Basic properties -/

namespace Laws
include l

private lemma props (ha : A.PD s) :
    (pick P A).src = P.obj A ∧
    (pick P A).Iso ∧
    (pick P A).tgt.Colors ((↑) '' (s : Set ℕ)) := by
  induction A using (measure rank).wf.induction generalizing s with
  | h A ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl|hs
    · obtain rfl := HMat.pd_empty.mp ha
      rw [pick_zero, src_inv, tgt_inv, l.unit_on.src]
      exact ⟨l.unit_on.tgt, l.unit_iso.inv, .one _⟩
    by_cases hw : Whole A
    · rw [pick_whole ha hs hw, tgt_enter]
      exact ⟨src_enter .., iso_enter .., .tag _ ⟨_, s.min'_mem hs, rfl⟩⟩
    obtain ⟨p, e⟩ := pick_peel (P := P) ha hs hw
    obtain rfl := (p.ha.add_union p.hb).axes_eq_of_eq ha p.he
    obtain ⟨sa, ia, ca⟩ := ih _ p.left p.ha
    obtain ⟨sb, ib, cb⟩ := ih _ p.right p.hb
    have h := l.join_on p.ha p.hb p.h
    rw [e]
    refine ⟨?_, (ia.mul ib).comp (l.join_iso p.ha p.hb p.h).inv ?_, ?_⟩
    · rw [src_comp, src_inv, h.tgt, p.he]
    · rw [tgt_inv, h.src, src_mul, sa, sb]
    · rw [tgt_comp, tgt_mul, Finset.coe_union, Set.image_union]
      exact ca.mul_union cb

private lemma src (ha : A.PD s) : (pick P A).src = P.obj A := (l.props ha).1

private lemma pick_unit : pick P 0 ⊚ P.unit = 1 := by
  rw [pick_zero, l.unit_iso.inv_comp, l.unit_on.src, id_one]

/-! ## Arbitrary splits -/

omit l in
private def Spl (P : WidthBlocks C) (A B : HMat ℕ) : Prop :=
  pick P (A+B) ⊚ P.join A B = pick P A * pick P B

private lemma swap_spl (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t)
    (e : Spl P B A) : Spl P A B := by
  have hap : (pick P A).tgt.Apart (pick P B).tgt := by
    apply (l.props ha).2.2.apart (l.props hb).2.2
    rw [Set.disjoint_left]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
    obtain rfl : j = i := Nat.cast_injective hji
    exact Finset.disjoint_left.mp h hi hj
  unfold Spl at *
  rw [add_comm, ← l.swap ha hb h, ← comp_assoc, e,
    ← swap_nat_of_src (l.src ha) (l.src hb), hap.swap, id_comp (tgt_mul ..)]

private lemma zero_spl (ha : A.PD s) : Spl P 0 A := by
  unfold Spl
  have h := l.join_on emp ha (by simp)
  apply (l.unit_iso.mul (iso_id (P.obj A))).epi.cancel
  · rw [tgt_mul, l.unit_on.tgt, tgt_id, src_comp, h.src]
  · rw [tgt_mul, l.unit_on.tgt, tgt_id, src_mul, l.src emp, l.src ha]
  rw [comp_assoc, l.left_unit ha, zero_add, ← comp_mul_comp
    (l.unit_on.tgt.trans (l.src emp).symm) ((tgt_id _).trans (l.src ha).symm),
    l.pick_unit, one_mul]

private lemma assoc_spl (ha : A.PD s) (hb : B.PD t) (hd : D.PD u)
    (hst : Disjoint s t) (hsu : Disjoint s u) (htu : Disjoint t u)
    (e : Spl P A (B+D)) (e₁ : Spl P A B) (e₂ : Spl P B D) : Spl P (A+B) D := by
  have hab := l.join_on ha hb hst
  have hbd := l.join_on hb hd htu
  have h := l.join_on (ha.add_union hb) hd (Finset.disjoint_union_left.mpr ⟨hsu, htu⟩)
  unfold Spl at *
  apply ((l.join_iso ha hb hst).mul (iso_id (P.obj D))).epi.cancel
  · rw [tgt_mul, hab.tgt, tgt_id, src_comp, h.src]
  · rw [tgt_mul, hab.tgt, tgt_id, src_mul, l.src (ha.add_union hb), l.src hd]
  rw [comp_assoc, l.assoc ha hb hd hst hsu htu, add_assoc, ← comp_assoc, e,
    ← comp_mul_comp ((tgt_id _).trans (l.src ha).symm)
      (hbd.tgt.trans (l.src (hb.add_union hd)).symm),
    ← comp_mul_comp (hab.tgt.trans (l.src (ha.add_union hb)).symm)
      ((tgt_id _).trans (l.src hd).symm),
    e₂, e₁, comp_id (l.src ha), comp_id (l.src hd), mul_assoc]

omit l in
private def AllSpl (P : WidthBlocks C) (E : HMat ℕ) : Prop :=
  ∀ ⦃s t A B⦄, HMat.PD A s → HMat.PD B t → Disjoint s t → A + B = E → Spl P A B

private lemma refine_spl (ih : ∀ X, rank X < rank E → AllSpl P X)
    (p : Peel E) (e : Spl P p.A p.B)
    (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) (he : A + B = E)
    (ht : t.Nonempty) (hs : p.s ⊆ s) :
    Spl P A B := by
  obtain ⟨D, hd, rfl, he'⟩ := refinement p.ha p.hb ha hb h (p.he.trans he.symm) hs
  rw [he'] at e
  have h₁ : Disjoint p.s (p.t ∩ s) := p.h.mono_right Finset.inter_subset_left
  have h₂ : Disjoint (p.t ∩ s) t := h.mono_left Finset.inter_subset_right
  exact l.assoc_spl p.ha hd hb h₁ (h.mono_left hs) h₂ e
    (ih _ ((rank_lt ha hb ht h).trans_eq (congrArg rank he)) p.ha hd h₁ rfl)
    (ih _ p.right hd hb h₂ he'.symm)

private lemma all_spl : AllSpl P E := by
  induction E using (measure rank).wf.induction with
  | h E ih =>
    intro s t A B ha hb h he
    subst E
    rcases Finset.eq_empty_or_nonempty s with rfl|hs
    · obtain rfl := HMat.pd_empty.mp ha
      exact l.zero_spl hb
    rcases Finset.eq_empty_or_nonempty t with rfl|ht
    · obtain rfl := HMat.pd_empty.mp hb
      exact l.swap_spl ha hb h (l.zero_spl ha)
    have hw : ¬Whole (A+B) := fun hw =>
      ht.ne_empty ((hw ha hb h rfl).resolve_left hs.ne_empty)
    obtain ⟨p, e⟩ := pick_peel (P := P) (ha.add_union hb)
      (hs.mono Finset.subset_union_left) hw
    have ep : Spl P p.A p.B := by
      unfold Spl
      rw [p.he, e, comp_assoc, (l.join_iso p.ha p.hb p.h).inv_comp, comp_id]
      rw [src_mul, l.src p.ha, l.src p.hb, (l.join_on p.ha p.hb p.h).src]
    rcases p.hw.split p.ha p.hb ha hb p.h h p.he with hin|hin
    · exact l.refine_spl ih p ep ha hb h rfl ht hin
    · exact l.swap_spl ha hb h (l.refine_spl ih p ep hb ha h.symm (add_comm ..) hs hin)

private lemma pick_normal : P.Normal (pick P) where
  unit := l.pick_unit
  join ha hb h := l.all_spl ha hb h rfl
  whole ha := pick_whole ha
  src ha := l.src ha

lemma normal : P.Normal P.normalizer :=
  Classical.epsilon_spec (show ∃ _, _ from ⟨_, l.pick_normal⟩)

end Laws

/-! ## Uniqueness on PD widths -/

namespace Normal
variable {e f : HMat ℕ → C.Arr}

include l in
lemma unique (he : P.Normal e) (hf : P.Normal f) (ha : A.PD s) : e A = f A := by
  induction A using (measure rank).wf.induction generalizing s with
  | h A ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl|hs
    · obtain rfl := HMat.pd_empty.mp ha
      exact l.unit_iso.epi.cancel (l.unit_on.tgt.trans (he.src ha).symm)
        (l.unit_on.tgt.trans (hf.src ha).symm) (he.unit.trans hf.unit.symm)
    by_cases hw : Whole A
    · rw [he.whole ha hs hw, hf.whole ha hs hw]
    obtain ⟨_, _, _, _, hb, hd, ht, hu, h, _, rfl⟩ := exists_split ha hw
    have htgt := (l.join_on hb hd h).tgt
    apply (l.join_iso hb hd h).epi.cancel (htgt.trans (he.src ha).symm) (htgt.trans (hf.src ha).symm)
    rw [he.join hb hd h, hf.join hb hd h, ih _ (rank_lt hb hd hu h) hb,
      ih _ ((rank_lt hd hb ht h.symm).trans_eq (congrArg rank (add_comm ..))) hd]

lemma tgt_zero (he : P.Normal e) : (e 0).tgt = 1 := by
  simpa [tgt_one] using congrArg Arr.tgt he.unit

lemma tgt_add (he : P.Normal e) (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    (e (A+B)).tgt = (e A).tgt * (e B).tgt := by
  simpa [tgt_mul] using congrArg Arr.tgt (he.join ha hb h)

lemma singleton (he : P.Normal e) {i : ℕ} (ha : A.PD {i}) :
    e A = (P.obj A).enter i := by
  rw [he.whole ha (Finset.singleton_nonempty _) (whole_singleton ha), Finset.min'_singleton]

end Normal

include l

lemma Laws.normalizer_iso (ha : A.PD s) : (P.normalizer A).Iso := by
  rw [l.normal.unique l l.pick_normal ha]
  exact (l.props ha).2.1

lemma Laws.normalizer_colors (ha : A.PD s) :
    (P.normalizer A).tgt.Colors ((↑) '' (s : Set ℕ)) := by
  rw [l.normal.unique l l.pick_normal ha]
  exact (l.props ha).2.2

end OAI.NumberTheory.BSD.RADCOM.WidthBlocks
