module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree

/-! More billing tools. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
variable {R : Arith} {A C : R.Bundle} {t : ℝ}

lemma bill_top : Bill A ⊤ t ↔ -A.deg ≤ t := by
  rw [Bill,Bundle.d_top,EReal.coe_le_coe_iff,neg_le]

lemma bill_swell {X : A.Cut} {s} (p : 0 ≤ t) (b : Bill A X (s + t * rk X)) :
    Bill A X (s + t * A.rank) :=
  b.weaken (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((rk_mono (le_top (a := X))).trans (Sb.rk_top _).le) p))

namespace Bill
variable {X : A.Cut} {f : Mor A.gen C.gen} {D : R.Twist}

lemma via (b : Bill A X t) (h : A.Budget C f D) (m : f.Monic) :
    Bill C (f.push X) (t + D.deg * rk X) := by
  have r := h.rational_push b.rat
  have l : R.rank (f.push X).obj = rk X := (len _).sb_push_monic m _
  have a := le_trans b (h.d_push X)
  rw [m.ker,inf_bot_eq,Bundle.d_bot,add_zero,r.d_eq,←EReal.coe_add,
    EReal.coe_le_coe_iff,l] at a
  rw [Bill,r.d_eq,EReal.coe_le_coe_iff]
  linarith

lemma move (b : Bill A X t) (h : A.Integral C f) (m : f.Monic) :
    Bill C (f.push X) t := by simpa using b.via h.budget m

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bill
