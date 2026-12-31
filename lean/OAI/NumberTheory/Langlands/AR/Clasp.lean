module

public import OAI.NumberTheory.Langlands.AR.Belt

/-! # Cokernel completion criterion -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.AR
open scoped Ac

variable {I : Type} {n : I → ℝ} (R : AR n)
variable {A B X : R.C}

/-- Pushout candidate, via a saturated cokernel. -/
structure Clasp (l r : Mor A B) where
  obj : R.C
  q : Mor (bip B B) obj
  strict : R.Strict q
  epic : (R.gen.map q).Epic
  exact : (R.gen.map q).ker = (R.gen.map (bip.lift r (-l))).range
  descend {X : R.C} (f : Mor (bip B B) X) :
    (R.gen.map q).ker ≤ (R.gen.map f).ker → ∃ g, q ≫ₐ g = f

namespace Clasp

variable {R} {l r : Mor A B} (P : R.Clasp l r)

def left : Mor B P.obj := bip.inl ≫ₐ P.q
def right : Mor B P.obj := bip.inr ≫ₐ P.q

lemma comm :
    R.gen.map (r ≫ₐ P.left) = R.gen.map (l ≫ₐ P.right) := by
  have h := Mor.range_le_ker_iff.mp P.exact.ge
  rw [← AF.map_seq, bip.lift, Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc,
    Mor.neg_seq, AF.map_add, AF.map_neg] at h
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)

/-- Pushout up to generic equality, with strict representative composites. -/
lemma lifts (u v : Mor B X) (h : R.gen.map (r ≫ₐ u) = R.gen.map (l ≫ₐ v)) :
    ∃ w, P.left ≫ₐ w = u ∧ P.right ≫ₐ w = v := by
  have e : (R.gen.map P.q).ker ≤ (R.gen.map (bip.desc u v)).ker := by
    rw [P.exact, Mor.range_le_ker_iff, ← AF.map_seq, bip.lift, Mor.add_seq,
      Mor.seq_assoc, Mor.seq_assoc, bip.inl_desc,bip.inr_desc,Mor.neg_seq, AF.map_add,
      AF.map_neg,h, add_neg_cancel]
  obtain ⟨w,t⟩ := P.descend _ e
  exact ⟨w, by rw [left,Mor.seq_assoc,t,bip.inl_desc], by rw [right,Mor.seq_assoc,t,bip.inr_desc]⟩

lemma cover_aux {D : Ac} [Abel D] (F : AF R.C D)
    (hq : (F.map P.q).Epic)
    (e : F.map (r ≫ₐ P.left) = F.map (l ≫ₐ P.right)) :
    ((F.map l).Epic → (F.map P.left).Epic) ∧
    ((F.map r).Epic → (F.map P.right).Epic) := by
  have t : (F.map P.left).range ⊔ (F.map P.right).range = ⊤ := by
    rw [left,right,AF.map_seq,AF.map_seq,Mor.range_seq,Mor.range_seq,← Mor.push_sup,
      ← Mor.push_top, ← Mor.push_top,← AF.prodSb_eq_sup,AF.prodSb_top,Mor.push_top,hq.range]
  rw [AF.map_seq,AF.map_seq] at e
  constructor
  · intro h
    have i : (F.map P.right).range ≤ (F.map P.left).range := by
      rw [← h.range_seq, ← e]
      exact Mor.range_seq_le ..
    rwa [Mor.epic_iff_range,← sup_eq_left.mpr i]
  · intro h
    have i : (F.map P.left).range ≤ (F.map P.right).range := by
      rw [← h.range_seq,e]
      exact Mor.range_seq_le ..
    rwa [Mor.epic_iff_range,← sup_eq_right.mpr i]

variable (hl : (R.gen.map l).IsIso) (hr : (R.gen.map r).IsIso)

private lemma relation_mono (hr : (R.gen.map r).IsIso) :
    (R.gen.map (bip.lift r (-l))).Monic := by
  apply Mor.Monic.of_seq (g := R.gen.map bip.fst)
  rw [← AF.map_seq,bip.lift_fst]
  exact hr.monic

include hr

lemma size : R.spanLen P.obj = R.spanLen B := by
  have k := (len _).ker_add_rk (R.gen.map P.q)
  rw [P.exact,(len _).rk_epic P.epic] at k
  change (len _).rk _ + R.spanLen P.obj = R.spanLen (bip B B) at k
  rw [(len _).rk_monic (relation_mono hr),(len _).isIso hr,R.span_bip] at k
  exact add_left_cancel k

include hl in
lemma iso_left : (R.gen.map P.left).IsIso :=
  iso_span_epic (P.size hr).symm ((P.cover_aux _ P.epic P.comm).1 hl.epic)

lemma iso_right : (R.gen.map P.right).IsIso :=
  iso_span_epic (P.size hr).symm ((P.cover_aux _ P.epic P.comm).2 hr.epic)

lemma win (i : I) (a b : ℝ) :
    let F := R.winAt i a b
    ((F.map l).IsIso → (F.map P.left).IsIso) ∧
    ((F.map r).IsIso → (F.map P.right).IsIso) := by
  have sz := R.span_eq_win (P.size hr).symm i a b
  obtain ⟨u,v⟩ := P.cover_aux _ (P.strict.epic P.epic i a b) (R.winAt_map_congr i P.comm a b)
  exact ⟨fun h => iso_span_epic sz (u h.epic), fun h => iso_span_epic sz (v h.epic)⟩

/-- At a window where r is invertible, kernel lengths match. -/
lemma left_kernel (i : I) (a b : ℝ) (h : ((R.winAt i a b).map r).IsIso) :
    rk (((R.winAt i a b).map P.left).ker) = rk (((R.winAt i a b).map l).ker) := by
  have h' := (P.win hr i a b).2 h
  have e := R.winAt_map_congr i P.comm a b
  rw [AF.map_seq,AF.map_seq] at e
  rw [← h'.monic.ker_seq ((R.winAt i a b).map l), ← e,Mor.ker_seq,Sb.rk_eq,Sb.rk_eq,
    Length.sb_pull,h.epic.range,inf_top_eq,h.monic.ker, Length.sb_bot,add_zero]

/-- Sharpness of the left leg propagates to the completion. -/
lemma balances {s : Finset I} {b : ℝ}
    (h : R.Belted s b l)
    (free : ∀ i ∈ s, ((R.winAt i 0 b).map r).IsIso) :
    R.deg P.obj + R.deg A = R.deg B + R.deg B ∧
    R.Belted s b P.left ∧
    R.Snug (bip.lift r (-l)) := by
  have iso := P.iso_left h.iso hr
  have t := R.tally_le s b iso
  have t₀ : R.tally s b P.left = R.tally s b l := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [R.loss_iso _ iso, R.loss_iso _ h.iso, P.left_kernel hr i 0 b (free i hi)]
  let f := bip.lift r (-l)
  have m : (R.gen.map f).Monic := relation_mono hr
  let d := (R.d _ (R.gen.map f).range).toReal
  have d' : (d : EReal) = R.d _ (R.gen.map f).range :=
    EReal.coe_toReal (R.d_ne_top _ _) (R.d_range_ne_bot _)
  have u := R.d_range f
  rw [m.ker,d_bot,add_zero,← R.coe_deg,← d',EReal.coe_le_coe_iff] at u
  have e := P.strict
  rw [Strict,P.exact,P.epic.range,← d',← R.coe_deg,← R.coe_deg,← EReal.coe_add,
    EReal.coe_eq_coe_iff,R.docket_bip] at e
  have g := h.eq
  have d₀ : d = R.deg A := by linarith
  refine ⟨d₀ ▸ e,⟨iso,by linarith⟩,⟨(R.strict_iff_of_monic m).mpr ?_,m⟩⟩
  rw [← d',d₀]

end Clasp
end OAI.NumberTheory.Langlands.AR
