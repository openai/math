module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Paid cuts
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac Topology

variable {R : Arith} {V T : R.Bundle}

/-- A cut is paid when rational. -/
def Paid (x : V.Cut) : Prop := V.Rational x

def fee (x : V.Cut) : ℝ := -(V.d x).toReal

variable {x y : V.Cut}

lemma Paid.bot (V : R.Bundle) : Paid (⊥ : V.Cut) := V.rational_bot
lemma Paid.top (V : R.Bundle) : Paid (⊤ : V.Cut) := V.rational_top

lemma Paid.d (hx : Paid x) : V.d x ≠ ⊥ := Bundle.d_ne_bot.mpr hx

lemma Paid.eq (hx : Paid x) : V.d x = ↑(-fee x) := by
  rw [fee, neg_neg, EReal.coe_toReal (V.d_ne_top _) hx.d]

lemma Paid.clear (hx : V.Clear x) : Paid x := Bundle.d_ne_bot.mp (hx.trans_ne (by simp))

lemma clear_top (hv : V.Neutral) : V.Clear ⊤ := by rw [Bundle.Clear, V.d_top, hv.deg]; rfl

lemma fee_clear (hx : V.Clear x) : fee x = 0 := by simp [fee, show V.d x = 0 from hx]

@[simp] lemma fee_bot (V : R.Bundle) : fee (⊥ : V.Cut) = 0 := fee_clear V.d_bot

lemma fee_nn (hv : V.Neutral) (x : V.Cut) : 0 ≤ fee x :=
  neg_nonneg.mpr (EReal.toReal_nonpos (hv.nonpos x))

lemma Paid.sup (hx : Paid x) (hy : Paid y) : Paid (x ⊔ y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨_, V.fiber_sup u v⟩

lemma Paid.inf (hx : Paid x) (hy : Paid y) : Paid (x ⊓ y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨_, V.fiber_inf u v⟩

lemma Paid.submod (hx : Paid x) (hy : Paid y) :
    fee (x ⊔ y) + fee (x ⊓ y) ≤ fee x + fee y := by
  have h := V.d_add_d_le x y
  rw [hx.eq, hy.eq, (hx.sup hy).eq, (hx.inf hy).eq,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith

lemma Paid.fee_sup (hx : Paid x) (hy : Paid y) (hv : V.Neutral) :
    fee (x ⊔ y) ≤ fee x + fee y :=
  le_trans (le_add_of_nonneg_right (fee_nn hv _)) (hx.submod hy)

lemma Paid.fee_inf (hx : Paid x) (hy : Paid y) (hv : V.Neutral) :
    fee (x ⊓ y) ≤ fee x + fee y :=
  le_trans (le_add_of_nonneg_left (fee_nn hv _)) (hx.submod hy)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
