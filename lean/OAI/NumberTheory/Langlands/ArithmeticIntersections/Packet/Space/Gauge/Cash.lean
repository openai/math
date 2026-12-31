module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Budget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bid
import OAI.NumberTheory.Langlands.CutGauge

/-!
# Finite costs and real budget inequalities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Space.Gauge

open _root_.Filter
open scoped ENNReal Topology

variable {S : Space} (h : S.Gauge)
variable {a b d : ℝ} {X Y W B : Cut S}

/-- Finite cost. -/
def Paid (X : Cut S) : Prop := h.cut X ≠ ∞

/-- Cost (used when paid). -/
def cash (X : Cut S) : ℝ := (h.cut X).toReal

theorem cash_nonneg (X : Cut S) : 0 ≤ h.cash X := ENNReal.toReal_nonneg

theorem cash_flat (x : h.Flat X) : h.cash X = 0 := by simp [cash, x.eq]

theorem paid_flat (x : h.Flat X) : h.Paid X := by simp [Paid, x.eq]

theorem ofReal_cash_le (X : Cut S) : ENNReal.ofReal (h.cash X) ≤ h.cut X := ENNReal.ofReal_toReal_le

variable {h}
namespace Paid

theorem ne (x : h.Paid X) : h.cut X ≠ ∞ := x

theorem ofReal (x : h.Paid X) : ENNReal.ofReal (h.cash X) = h.cut X := ENNReal.ofReal_toReal x

theorem le_iff (x : h.Paid X) : a ≤ h.cash X ↔ ENNReal.ofReal a ≤ h.cut X := by
  rw [← x.ofReal, ENNReal.ofReal_le_ofReal_iff (h.cash_nonneg X)]

theorem sup (x : h.Paid X) (y : h.Paid Y) : h.Paid (X ⊔ Y) :=
  ((h.cut_sup_le ..).trans_lt (ENNReal.add_lt_top.mpr ⟨x.ne.lt_top, y.ne.lt_top⟩)).ne

theorem inf (x : h.Paid X) (y : h.Paid Y) : h.Paid (X ⊓ Y) :=
  ((h.cut_inf_le ..).trans_lt (ENNReal.add_lt_top.mpr ⟨x.ne.lt_top, y.ne.lt_top⟩)).ne

theorem submod (x : h.Paid X) (y : h.Paid Y) :
    h.cash (X ⊔ Y) + h.cash (X ⊓ Y) ≤ h.cash X + h.cash Y := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (h.cash_nonneg _) (h.cash_nonneg _)),
    ENNReal.ofReal_add (h.cash_nonneg _) (h.cash_nonneg _),
    ENNReal.ofReal_add (h.cash_nonneg _) (h.cash_nonneg _), (x.sup y).ofReal, (x.inf y).ofReal,
    x.ofReal, y.ofReal]
  exact h.cut_submod ..

theorem tensor (x : h.Paid X) (y : h.Paid Y) (a : Apart X Y) : h.Paid (X ⊗ᵤ Y) :=
  ((h.tensor_le a).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top y.ne.lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top x.ne.lt_top⟩)).ne

theorem tensor_le (x : h.Paid X) (y : h.Paid Y) (a : Apart X Y) :
    h.cash (X ⊗ᵤ Y) ≤ X.rk * h.cash Y + Y.rk * h.cash X := by
  have u := mul_nonneg X.rk_nonneg (h.cash_nonneg Y)
  have v := mul_nonneg Y.rk_nonneg (h.cash_nonneg X)
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg u v), ENNReal.ofReal_add u v,
    ENNReal.ofReal_mul X.rk_nonneg, ENNReal.ofReal_mul Y.rk_nonneg, x.ofReal, y.ofReal]
  exact (h.ofReal_cash_le _).trans (h.tensor_le a)

theorem bid_le (x : h.Paid X) (hd : 0 ≤ d) (e : Y ≤ X) :
    h.bid d Y ≤ h.cash X + d * X.rk := h.bid_le hd e x

theorem soft_le (x : h.Paid X) (a b) : h.soft a b X ≤ h.cash X := x.le_iff.mpr (h.soft_le ..)

theorem soft_le_add (x : h.Paid X) (ha : 0 ≤ a) (hb : 0 ≤ b) (Y : Cut S) :
    h.soft a b Y ≤ h.cash X + drift a b Y X :=
  (h.soft_drift ha hb Y X).trans (add_le_add (x.soft_le ..) le_rfl)

end Paid

theorem paid_of_le (e : h.cut X ≤ ENNReal.ofReal a) : h.Paid X :=
  (e.trans_lt ENNReal.ofReal_lt_top).ne

theorem cash_le (ha : 0 ≤ a) (e : h.cut X ≤ ENNReal.ofReal a) : h.cash X ≤ a :=
  (ENNReal.ofReal_le_ofReal_iff ha).mp ((h.ofReal_cash_le X).trans e)

theorem Best.paid (k : h.Best d X W) : h.Paid W := k.finite

theorem Best.cash_eq (k : h.Best d X W) (hd : 0 ≤ d) :
    h.cash W + d * W.rk = h.bid d X := (k.bid hd).symm

namespace Budget

variable {r : ℝ} {P : S.Window → Prop} {V M Z : Cut S}

theorem save_loss (b : h.Budget r P) (hr : 0 ≤ r) (x : h.Paid X) (y : h.Flat Y)
    (k : ∀ W, P W → W.cut V ≤ W.cut M ∧ W.cut V ≤ W.cut Y) :
    h.cash (X ⊔ Y) + h.cash (X ⊓ Y) + r * (V.rk - M.gap X - (X ⊓ Y).rk) ≤ h.cash X := by
  rw [x.le_iff]
  have e := b.pair_loss hr k X
  rw [y.eq, add_zero] at e
  exact ENNReal.ofReal_add_le.trans ((add_le_add
    (ENNReal.ofReal_add_le.trans (add_le_add (h.ofReal_cash_le _) (h.ofReal_cash_le _)))
    le_rfl).trans e)

theorem save (b : h.Budget r P) (hr : 0 ≤ r) (x : h.Paid X) (y : h.Flat Y)
    (k : ∀ W, P W → W.cut V ≤ W.cut X ∧ W.cut V ≤ W.cut Y) :
    h.cash (X ⊔ Y) + r * (V.rk - (X ⊓ Y).rk) ≤ h.cash X := by
  rw [x.le_iff]
  have e := b.pair hr k
  rw [y.eq, add_zero] at e
  exact ENNReal.ofReal_add_le.trans
    ((add_le_add ((h.ofReal_cash_le _).trans le_self_add) le_rfl).trans e)

theorem save_triple_loss (b : h.Budget r P) (hr : 0 ≤ r) (x : h.Paid X) (y : h.Flat Y)
    (z : h.Paid Z)
    (k : ∀ W, P W → W.cut V ≤ W.cut M ∧ W.cut V ≤ W.cut Y ∧ W.cut V ≤ W.cut Z) :
    h.cash (X ⊔ Y) + h.cash ((X ⊓ Y) ⊔ Z) + r * (V.rk - M.gap X - (X ⊓ Y ⊓ Z).rk) ≤
      h.cash X + h.cash Z := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (h.cash_nonneg _) (h.cash_nonneg _)),
    ENNReal.ofReal_add (h.cash_nonneg _) (h.cash_nonneg _), x.ofReal, z.ofReal]
  have e := b.triple_loss (X := X) hr k
  rw [y.eq, add_zero] at e
  exact ENNReal.ofReal_add_le.trans ((add_le_add
    (ENNReal.ofReal_add_le.trans (add_le_add (h.ofReal_cash_le _) (h.ofReal_cash_le _)))
    le_rfl).trans e)

theorem save_triple (b : h.Budget r P) (hr : 0 ≤ r) (x : h.Paid X) (y : h.Flat Y)
    (z : h.Paid Z)
    (k : ∀ W, P W → W.cut V ≤ W.cut X ∧ W.cut V ≤ W.cut Y ∧ W.cut V ≤ W.cut Z) :
    h.cash (X ⊔ Y) + h.cash ((X ⊓ Y) ⊔ Z) + r * (V.rk - (X ⊓ Y ⊓ Z).rk) ≤
      h.cash X + h.cash Z := by
  simpa only [Cut.gap_self, sub_zero] using b.save_triple_loss hr x y z k

end Budget
end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
