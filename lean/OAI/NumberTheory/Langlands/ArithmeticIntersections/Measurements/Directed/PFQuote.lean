module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Settle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-! Linearity in the comparison of ticket strikes for the product formula. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

variable {R : Arith} {W : Set R.Place} {ι : Type} [Fintype ι] {t : Tour W ι}

namespace Tour

theorem outside_add (t : Tour W ι) (D E : R.Twist) (b c : ι → ℝ) :
    t.outside (D+E) (b+c) = t.outside D b + t.outside E c := by
  have h : (D+E).deg = D.deg + E.deg := by
    change (D.form +ᵥ E.form).deg = D.form.deg + E.form.deg
    rw [Form.vadd_def, Form.deg_reframe, Form.deg_tensor, R.rank_unit, one_mul, mul_one, add_comm]
  simp only [outside, h, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem outside_zero_zero (t : Tour W ι) : t.outside 0 0 = 0 := by
  simpa using (t.outside_add 0 0 0 0).symm

end Tour

namespace Comp

variable [SlopeTensor R] [∀ v : W, v.val.Central]

variable {I S L : Type} {A B : Ports (R.boundCat W)}
  {F : Format S L} {f : L → Mor A.obj B.obj}
  {z y : Config A.pos B.pos S L} {x : ι → Config A.pos B.pos S L}
  {D : L → R.Twist} {b : L → ι → ℝ} {fee : ℝ}

variable (h : t.Accepts 1 A B F f z y x D b fee)

include h

theorem bounded_packet (a : Packet L) :
    (∃ E, 0 ≤ E ∧ a.sum D ≤ E) ∧
      ∀ i, (a.sum D).Split (t.spot i).val (a.sum b i) := by
  choose E hE hDE using fun l => (h.budget l).bounded
  refine ⟨⟨a.sum E, Finset.sum_nonneg (fun _ _ => hE _),
    Finset.sum_le_sum (fun _ _ => hDE _)⟩, ?_⟩
  intro i
  unfold Packet.sum
  generalize (Finset.univ : Finset a.shape.pos) = s
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Twist.split_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ((h.budget (a.j j)).split i).add ih

theorem pays_packet (a : Packet L) :
    t.total * a.total z.score + t.outside (a.sum D) (a.sum b) ≤
      t.bonus * a.total y.score + (∑ i, t.wt i * a.total (x i).score) + a.mult * fee := by
  have e : t.outside (a.sum D) (a.sum b) = ∑ i, t.outside (D (a.j i)) (b (a.j i)) := by
    unfold Packet.sum
    generalize (Finset.univ : Finset a.shape.pos) = s
    classical
    induction s using Finset.induction with
    | empty => simp [t.outside_zero_zero]
    | insert j s hj ih => simp only [Finset.sum_insert hj, t.outside_add, ih]
  have v := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.pays (a.j i))
  simp only [Finset.sum_add_distrib, one_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at v
  rw [Finset.sum_comm] at v
  simp_rw [← Finset.mul_sum] at v
  rw [Packet.mult, Nat.card_eq_fintype_card, e]
  exact v

theorem horiz_pf : t.total • horiz z.layout = t.bonus • horiz y.layout +
    ∑ i, t.wt i • horiz (x i).layout := by
  rw [← map_smul, h.layout, map_add, map_smul, map_sum]
  simp_rw [map_smul]

variable (u : Ticket (R.boundCat W) I A.pos B.pos S L)

abbrev Ticket.atConfig (x : Config A.pos B.pos S L) (w : ℝ) :=
  u.quote 1 w x.score (times x.layout)

theorem Ticket.quote_pf (r s : ℝ) (q : ι → ℝ)
    (hr : t.bonus * s + (∑ i, t.wt i * q i) + fee = t.total * r) :
    t.bonus * u.atConfig y s + (∑ i, t.wt i * u.atConfig (x i) (q i)) +
      t.outside (u.a.sum D) (u.a.sum b) ≤ t.total * u.atConfig z r := by
  have e := congrArg (fun x => u.bill (times x)) h.layout
  simp only [map_smul, map_add, map_sum, smul_eq_mul] at e
  have d : ∑ i, t.wt i * (u.a.mult * q i) = u.a.mult * ∑ i, t.wt i * q i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have tot : t.total = t.bonus + ∑ i, t.wt i := rfl
  simp only [atConfig, quote, one_mul, mul_sub, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, d, ← Finset.sum_mul]
  linear_combination pays_packet h u.a + u.a.mult * hr + e - u.err * tot

omit h [∀ v : W, v.val.Central] [SlopeTensor R] in
theorem Ticket.integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (z : Config A.pos B.pos S L) {g : Ω → ℝ} (hg : Integrable g μ) :
    Integrable (fun w => u.atConfig z (g w)) μ ∧
      (∫ w, u.atConfig z (g w) ∂μ) = u.atConfig z (∫ w, g w ∂μ) := by
  unfold atConfig quote
  have h1 := hg.const_mul u.a.mult
  have h2 : Integrable (fun w => u.a.mult * g w - u.a.total z.score) μ :=
    h1.sub (integrable_const (u.a.total z.score))
  have h3 : Integrable (fun w => u.a.mult * g w - u.a.total z.score + 1*u.err) μ :=
    h2.add (integrable_const (1*u.err))
  refine ⟨h3.sub (integrable_const _), ?_⟩
  rw [integral_sub h3 (integrable_const _), integral_add h2 (integrable_const _),
    integral_sub h1 (integrable_const _), integral_const_mul]
  simp

end Comp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
