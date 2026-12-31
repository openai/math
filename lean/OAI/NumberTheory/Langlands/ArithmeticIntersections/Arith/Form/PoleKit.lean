module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormRestrictLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Pole estimates through monics, epics and filtrations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
open Mor
open scoped Ac

variable {R : Arith} {X Y Z : R.G}
  {A A' : Form X} {B B' : Form Y} {C : Form Z}
  {f : Mor X Y} {g : Mor Y Z}

abbrev PaidArrow (A : Form X) (B : Form Y) (f : Mor X Y) := A.pole B f < ⊤
def bill (A : Form X) (B : Form Y) (f : Mor X Y) := (A.pole B f).toReal

lemma Integral.paid (hf : A.Integral B f) : A.PaidArrow B f := by
  unfold PaidArrow; rw [pole_eq_zero.mpr hf]; simp

lemma Integral.bill (hf : A.Integral B f) : A.bill B f = 0 := by
  rw [Form.bill, pole_eq_zero.mpr hf]; simp

lemma PaidArrow.seq (hf : A.PaidArrow B f) (hg : B.PaidArrow C g) :
    A.PaidArrow C (f ≫ₐ g) :=
  (pole_seq ..).trans_lt (ENNReal.add_lt_top.mpr ⟨hf,hg⟩)

lemma PaidArrow.bill_seq (hf : A.PaidArrow B f) (hg : B.PaidArrow C g) :
    A.bill C (f ≫ₐ g) ≤ A.bill B f + B.bill C g := by
  unfold bill; rw [← ENNReal.toReal_add hf.ne hg.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf,hg⟩).ne (pole_seq ..)

lemma IsDomain.bill (h : A.IsDomain B f A') :
    A.bill B f = A.deg - A'.deg := h.pole_toReal

lemma Integral.bill_le (hf : A'.Integral B f) (h : A' ≤ A) :
    A.bill B f ≤ A.deg - A'.deg := by
  simpa [Form.bill, ENNReal.toReal_ofReal (sub_nonneg.mpr (deg_mono h))]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top (Form.pole_le h hf)

lemma PaidArrow.symm (h : A.PaidArrow A' (aid X)) :
    A'.PaidArrow A (aid X) :=
  edist_lt_top.mp (by rw [edist_comm]; exact edist_lt_top.mpr h)

lemma Component.paid (M : A.Component) : M.val.PaidArrow A (aid _) :=
  edist_lt_top.mp M.finite

lemma PaidArrow.change (ha : A.PaidArrow A' (aid _)) (hb : B.PaidArrow B' (aid _))
    (hf : A.PaidArrow B f) : A'.PaidArrow B' f := by
  simpa using ha.symm.seq (hf.seq hb)

lemma PaidArrow.bill_change (ha : A.PaidArrow A' (aid _)) (hb : B.PaidArrow B' (aid _))
    (hf : A.PaidArrow B f) :
    A'.bill B' f ≤ A.bill B f + (A'.bill A (aid _) + B.bill B' (aid _)) := by
  have h := (ha.symm.bill_seq (hf.seq hb)).trans (add_le_add le_rfl (hf.bill_seq hb))
  rw [add_left_comm] at h
  simpa using h

lemma PaidArrow.ker (hf : A.PaidArrow B f) : A.Rational f.ker := by
  obtain ⟨D,h⟩ := exists_domain hf
  apply (rational_iff_of_le h.le _).mp
  obtain ⟨p,rfl⟩ := h.integral
  exact Bundle.rational_ker _ _ p

lemma PaidArrow.range (hf : A.PaidArrow B f) : B.Rational f.range := by
  obtain ⟨D,h⟩ := exists_domain hf
  obtain ⟨p,rfl⟩ := h.integral
  exact Bundle.rational_range _ _ p

lemma IsSub.pole (h : C.IsSub g B) (A : Form X) (f : Mor X Y) :
    A.pole C (f ≫ₐ g) = A.pole B f := by
  apply le_antisymm
  · simpa only [pole_eq_zero.mpr h.integral, add_zero] using pole_seq A B C f g
  by_cases hf : A.PaidArrow C (f ≫ₐ g)
  · obtain ⟨D,d⟩ := exists_domain hf
    rw [d.pole_eq]
    exact Form.pole_le d.le ((h.test ..).mpr d.integral)
  rw [not_lt_top_iff.mp hf]; exact le_top

lemma IsQuot.pole (h : A.IsQuot f B) (C : Form Z) (g : Mor Y Z) :
    A.pole C (f ≫ₐ g) = B.pole C g := by
  apply le_antisymm
  · simpa only [pole_eq_zero.mpr h.integral, zero_add] using pole_seq A B C f g
  by_cases hf : A.PaidArrow C (f ≫ₐ g)
  · obtain ⟨D,d⟩ := exists_domain hf
    obtain ⟨D',h'⟩ := exists_isQuot h.epic ((rational_iff_of_le d.le _).mpr h.rational)
    rw [d.pole_eq]
    exact (Form.pole_le (h'.mono h d.le) ((h'.test ..).mpr d.integral)).trans
      (ENNReal.ofReal_le_ofReal (h'.deg_le h d.le))
  rw [not_lt_top_iff.mp hf]; exact le_top

lemma IsSub.paid (h : B.IsSub f A) (hf : A'.PaidArrow B f) :
    A'.PaidArrow A (aid X) := by
  simpa only [PaidArrow, ← h.pole, aid_seq] using hf

lemma IsQuot.paid (h : A.IsQuot f B) (hf : A.PaidArrow B' f) :
    B.PaidArrow B' (aid Y) := by
  simpa only [PaidArrow, ← h.pole, seq_aid] using hf

/-- Lower bound through monic, up to additive constant. -/
lemma PaidArrow.monic (hg : B.PaidArrow C g) (hm : g.Monic) :
    ∃ d : ℝ, ∀ (f : Mor X Y), A.PaidArrow C (f ≫ₐ g) →
      A.bill B f ≤ A.bill C (f ≫ₐ g) + d := by
  obtain ⟨D,h⟩ := exists_isSub hm hg.range
  refine ⟨D.bill B (aid _), fun f hf => ?_⟩
  unfold PaidArrow at hf
  rw [h.pole] at hf
  unfold bill; rw [h.pole]
  simpa only [seq_aid,bill] using PaidArrow.bill_seq hf (h.paid hg).symm

variable {i : Mor X Y} {p : Mor Y Z} {a : Mor X X} {b : Mor Y Y} {c : Mor Z Z}

/-- Triangular pole bound at induced lattices. -/
lemma triangular_bill (hi : B.IsSub i A) (hp : B.IsQuot p C)
    (he : i.range = p.ker)
    (ha : a ≫ₐ i = i ≫ₐ b) (hc : p ≫ₐ c = b ≫ₐ p) (hb : B.PaidArrow B b) :
    A.PaidArrow A a ∧ C.PaidArrow C c ∧ A.bill A a + C.bill C c ≤ B.bill B b := by
  obtain ⟨D,d⟩ := exists_domain hb
  obtain ⟨E,h⟩ := exists_isSub hi.monic ((rational_iff_of_le d.le _).mpr hi.rational)
  obtain ⟨F,k⟩ := exists_isQuot hp.epic ((rational_iff_of_le d.le _).mpr hp.rational)
  have h' : E.Integral A a := by
    rw [hi.test,ha]; exact h.integral.seq d.integral
  have k' : F.Integral C c := by
    rw [k.test,hc]; exact d.integral.seq hp.integral
  have hl := h.mono hi d.le
  have kl := k.mono hp d.le
  refine ⟨pole_lt_of_integral hl h', pole_lt_of_integral kl k',
    (add_le_add (h'.bill_le hl) (k'.bill_le kl)).trans ?_⟩
  have t := hi.d_range
  have u := h.d_range
  rw [he,hp.d_ker,EReal.coe_eq_coe_iff] at t
  rw [he,k.d_ker,EReal.coe_eq_coe_iff] at u
  rw [d.bill]
  linarith

lemma PaidArrow.triangle (hi : A.PaidArrow B i) (hp : B.PaidArrow C p)
    (him : i.Monic) (hpe : p.Epic) (he : i.range = p.ker) :
    ∃ d : ℝ, ∀ (b : Mor Y Y) (a : Mor X X) (c : Mor Z Z),
      a ≫ₐ i = i ≫ₐ b → p ≫ₐ c = b ≫ₐ p → B.PaidArrow B b →
      A.bill A a + C.bill C c ≤ B.bill B b + d := by
  obtain ⟨E,h⟩ := exists_isSub him hi.range
  obtain ⟨F,k⟩ := exists_isQuot hpe hp.ker
  refine ⟨(A.bill E (aid _) + E.bill A (aid _)) +
    (C.bill F (aid _) + F.bill C (aid _)), fun b a c ha hc hb => ?_⟩
  obtain ⟨h',k',t⟩ := triangular_bill h k he ha hc hb
  calc
    _ ≤ _ := add_le_add (bill_change (h.paid hi).symm (h.paid hi).symm h')
      (bill_change (k.paid hp) (k.paid hp) k')
    _ ≤ _ := by rw [add_add_add_comm]; exact add_le_add t le_rfl
