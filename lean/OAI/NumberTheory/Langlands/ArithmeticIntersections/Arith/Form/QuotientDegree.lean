module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.PoleKit
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Quotient degree variations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open Mor
open scoped Ac

variable {R : Arith} {X Y Z : R.G}
  {A A' : Form X} {B : Form Y} {C : Form Z}
  {f : Mor X Y}
  {U V : Sb X}

/-- Degree on quotient by U, for rational U. -/
def outDeg (A : Form X) (U : Sb X) := A.deg - (A.d U).toReal

lemma IsQuot.outDeg (h : A.IsQuot f B) : A.outDeg f.ker = B.deg := by
  rw [Form.outDeg,h.d_ker,EReal.toReal_coe]; ring

lemma proj_out (h : A.Rational U) :
    ∃ B, A.IsQuot U.proj B ∧ A.outDeg U = B.deg := by
  obtain ⟨B,h⟩ := exists_isQuot U.proj_epic (by simpa using h)
  exact ⟨B,h, by simpa using h.outDeg⟩

lemma outDeg_diff_le (h : A ≤ A') (hr : A.Rational U) :
    A'.outDeg U - A.outDeg U ≤ A'.deg - A.deg := by
  obtain ⟨B,h₁,e₁⟩ := proj_out hr
  obtain ⟨B',h₂,e₂⟩ := proj_out ((rational_iff_of_le h _).mp hr)
  rw [e₁,e₂]; exact h₁.deg_le h₂ h

lemma IsQuot.outDeg_pull (h : A.IsQuot f B) (V : Sb Y) :
    A.Rational (f.pull V) ↔ B.Rational V := by
  rw [← d_ne_bot, h.d_pull, h.d_ker, ← d_ne_bot]
  generalize A.deg - B.deg = t
  simp

lemma IsQuot.outDeg_eq (h : A.IsQuot f B) {V : Sb Y} (hv : B.Rational V) :
    A.outDeg (f.pull V) = B.outDeg V := by
  rw [Form.outDeg,h.d_pull,h.d_ker,Form.outDeg]
  rw [← EReal.coe_toReal (B.d_ne_top V) (d_ne_bot.mpr hv), ← EReal.coe_add]
  rw [EReal.toReal_coe,EReal.toReal_coe]; ring

lemma outDeg_diff_anti (h : A ≤ A') (hu : A.Rational U) (hv : A.Rational V) (hl : U ≤ V) :
    A'.outDeg V - A.outDeg V ≤ A'.outDeg U - A.outDeg U := by
  obtain ⟨B,h₁,e₁⟩ := proj_out hu
  obtain ⟨B',h₂,e₂⟩ := proj_out ((rational_iff_of_le h _).mp hu)
  have l := h₁.mono h₂ h
  let Z := U.proj.push V
  have hp : U.proj.pull Z = V := by rw [pull_push,Sb.ker_proj,sup_eq_left.mpr hl]
  have hz : B.Rational Z := (h₁.outDeg_pull _).mp (hp.symm ▸ hv)
  rw [e₁,e₂,← hp,h₁.outDeg_eq hz,h₂.outDeg_eq ((rational_iff_of_le l _).mp hz)]
  exact outDeg_diff_le l hz

lemma Integral.out_ker (hf : A.Integral B f) :
    A.outDeg f.ker ≤ (B.d f.range).toReal := by
  obtain ⟨C,k⟩ := exists_isQuot f.factor_epic (by simpa using hf.paid.ker)
  rw [← ker_factor, k.outDeg]
  have hi : C.Integral B f.range.incl := (k.test ..).mpr (by simpa using hf)
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal (B.d_ne_top _) (d_ne_bot.mpr hf.paid.range)]
  simpa using hi.d_le_d_push (Sb.incl_monic _) ⊤

lemma Integral.outDeg_pull (hf : A.Integral B f) {V : Sb Y} (hv : B.Rational V) :
    B.Rational (f.range ⊔ V) ∧
    A.outDeg (f.pull V) ≤ B.outDeg V - B.outDeg (f.range ⊔ V) := by
  obtain ⟨C,k,e⟩ := proj_out hv
  have hp := hf.seq k.integral
  have hr := hp.paid.range
  rw [show f.range ⊔ V = V.proj.pull (f ≫ₐ V.proj).range by
      rw [range_seq,pull_push,Sb.ker_proj],
    k.outDeg_eq hr,k.outDeg_pull,e]
  refine ⟨hr,?_⟩
  simpa only [Form.outDeg,sub_sub_cancel,ker_seq,Sb.ker_proj] using hp.out_ker

lemma bill_le_out (h : A ≤ A') (hu : A.Rational U)
    (hf : A.PaidArrow B f) (hk : U ≤ f.ker) :
    A'.bill B f ≤ A.bill B f + (A'.outDeg U - A.outDeg U) := by
  obtain ⟨C,l,e⟩ := proj_out hu
  obtain ⟨C',l',e'⟩ := proj_out ((rational_iff_of_le h _).mp hu)
  let g := U.desc f hk
  have t : f = U.proj ≫ₐ g := (U.proj_desc ..).symm
  unfold bill; unfold PaidArrow at hf
  rw [t,l.pole] at hf
  rw [t,l.pole,l'.pole,e,e']
  change C'.bill B g ≤ C.bill B g + _
  obtain ⟨D,d⟩ := exists_domain hf
  rw [d.bill]
  exact (d.integral.bill_le (d.le.trans (l.mono l' h))).trans_eq (by ring)

/-- Charge powers to quotient growth. -/
lemma bill_le_out_iter (h : A ≤ A') (u : Mor X X) (hi : A.Integral A' u)
    (hu : A.Rational U) (f : ℕ → Mor X Y)
    (hf : ∀ n, A.PaidArrow B (f n)) (hf' : ∀ n, A'.PaidArrow B (f n))
    (hk : ∀ n, U ≤ (f n).ker) (hs : ∀ n, f (n+1) = u ≫ₐ f n) (n : ℕ) :
    A.bill B (f n) ≤ n * (A'.outDeg U - A.outDeg U) + A.bill B (f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hs]
    refine (hi.paid.bill_seq (hf' n)).trans ?_
    rw [hi.bill, zero_add]
    exact (bill_le_out h hu (hf n) (hk n)).trans
      ((add_le_add ih le_rfl).trans_eq (by push_cast; ring))
