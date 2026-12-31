module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.PinFare

/-! # Scalar valuations earn tariffs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk}

theorem Ok.inf {a : D.R} {c d : D.U} (h : D.Ok a c) (k : D.Ok a d) :
    D.Ok a (c ⊓ d) :=
  ⟨h.1,h.2.1, by rw [D.B.box_inf]; exact ⟨h.mem,k.mem⟩⟩

theorem Ok.scale_inf {a : D.R} {c d : D.U} {r : ℝ} (hr : 0 ≤ r)
    (h : D.Ok a (r • c)) (k : D.Ok a (r • d)) : D.Ok a (r • (c ⊓ d)) := by
  rw [Budget.smul_inf hr c d]
  exact h.inf k

variable (D)

/-- Effective scalar charge. -/
theorem debt_ok (i : ℕ) {a : K} (ha : IsIntegral ℤ a) {r : ℝ} (hr : 0 ≤ r) :
    D.Ok (D.T i (C a) r)
      (r • (-D.fare i (debt a) + rate (C a : Film) • D.H i)) := by
  have h := D.T_ok i (integral_C ha) hr
  rw [D.bill_eq,D.dress_C,zero_add] at h
  by_cases he : a = 0
  · subst a; simpa [debt] using h
  have h0 := (D.T_constant i ha he hr).ok
  have h' := h0.mono (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right
    (smul_nonneg (rate_nonneg (C a : Film)) (D.H_nonneg i))) hr)
  rw [← map_neg,debt,posPart_def,neg_sup,neg_neg,neg_zero,D.fare_inf,map_zero,
    inf_add,zero_add]
  exact Ok.scale_inf hr h' h

variable {D}

theorem Can.debit {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
    [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
    {F : Shape D.B S} (hf : F.Regular) (i : ℕ)
    {a : K} (ha : IsIntegral ℤ a) {P : Pin} (h : a ≠ 0 → P ≤ debt a) :
    Can F i (C a) (-D.fare i P) 0 := by
  by_cases he : a = 0
  · rw [he,map_zero]; exact zero hf ..
  refine Can.mono hf ?_ (neg_le_neg (D.fare_mono i (h he)))
  exact Tariff.can_of hf (Tariff.of_ok hf (integral_C ha) (fun _ => D.debt_ok i ha))

theorem Can.unary_debit (i : ℕ) {a : K} (ha : IsIntegral ℤ a)
    {P : Pin} (hp : 0 ≤ P) (h : a ≠ 0 → P ≤ debt a) :
    Can (.unary D.B (D.fare i P)) i (C a) 0 1 := by
  by_cases he : a = 0
  · rw [he,map_zero]
    exact zero (Shape.unary_regular D.closed (D.fare_nonneg i hp)) ..
  have hf := Shape.unary_regular D.closed (D.fare_nonneg i hp)
  refine Tariff.can_of hf (k := rate (C a : Film))
    (Tariff.unary (D.fare_nonneg i hp) zero_le_one (integral_C ha) (fun _ hr => ?_))
  rw [one_smul,zero_add,sub_eq_neg_add]
  exact (D.debt_ok i ha hr).mono (smul_le_smul_of_nonneg_left
    (add_le_add (neg_le_neg (D.fare_mono i (h he))) le_rfl) hr)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
