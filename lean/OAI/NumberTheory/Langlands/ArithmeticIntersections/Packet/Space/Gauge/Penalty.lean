module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
public import OAI.NumberTheory.Langlands.Regularize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MinObjective
public import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.CutGauge

/-!
# Height penalties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Space.Gauge

open _root_.Filter
open scoped ENNReal Topology

variable {S : Space} (h : S.Gauge)
variable {a b d : ℝ} {X Y W B : Cut S}

/-- Directed gap penalty, against X. -/
def drift (a b : ℝ) (X W : Cut S) : ℝ :=
  a * W.gap X + b * X.gap W

theorem penalty_def :
    h.penalty a b X W = h.cut W + ENNReal.ofReal (drift a b X W) := rfl

theorem bill_def :
    h.bill d W = h.cut W + ENNReal.ofReal (d * W.rk) := rfl

@[simp] theorem penalty_self (a b) (X : Cut S) : h.penalty a b X X = h.cut X := by simp [penalty]

theorem cut_le_penalty : h.cut W ≤ h.penalty a b X W := le_self_add

theorem cut_le_bill : h.cut W ≤ h.bill d W := le_self_add

theorem penalty_bot : h.penalty a b ⊥ = h.bill a := by ext; simp [penalty, bill]

@[simp] theorem penalty_smul (g : Sym) :
    h.penalty a b (g • X) (g • W) = h.penalty a b X W := by simp [penalty]

@[simp] theorem bill_smul (g : Sym) : h.bill d (g • W) = h.bill d W := by simp [bill]

theorem drift_continuous (a b) :
    Continuous (fun p : Cut S × Cut S => drift a b p.1 p.2) :=
  (continuous_const.mul (Cut.continuous_gap.comp continuous_swap)).add
    (continuous_const.mul Cut.continuous_gap)

variable (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

theorem drift_nonneg (X W : Cut S) : 0 ≤ drift a b X W :=
  add_nonneg (mul_nonneg ha (W.gap_nonneg X)) (mul_nonneg hb (X.gap_nonneg W))

theorem drift_triangle (X Y W : Cut S) :
    drift a b X W ≤ drift a b X Y + drift a b Y W := by
  have e := add_le_add (mul_le_mul_of_nonneg_left (W.gap_triangle Y X) ha)
    (mul_le_mul_of_nonneg_left (X.gap_triangle Y W) hb)
  unfold drift
  exact e.trans (by apply le_of_eq; ring)

theorem drift_submod (X Y U V : Cut S) :
    drift a b (X ⊔ Y) (U ⊔ V) + drift a b (X ⊓ Y) (U ⊓ V) ≤
      drift a b X U + drift a b Y V := by
  unfold drift
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (U.gap_sup_add_gap_inf X V Y) ha)
    (mul_le_mul_of_nonneg_left (X.gap_sup_add_gap_inf U Y V) hb)).trans ?_
  rw [mul_add, mul_add, add_add_add_comm]

theorem drift_inf (e : X ≤ B) (W : Cut S) :
    drift a b X (W ⊓ B) ≤ drift a b X W := by
  refine add_le_add
    (mul_le_mul_of_nonneg_left (Cut.gap_mono_left inf_le_left X) ha)
    (mul_le_mul_of_nonneg_left ?_ hb)
  simpa [inf_eq_left.mpr e] using X.gap_inf W B B

theorem penalty_submod (X Y U V : Cut S) :
    h.penalty a b (X ⊔ Y) (U ⊔ V) + h.penalty a b (X ⊓ Y) (U ⊓ V) ≤
      h.penalty a b X U + h.penalty a b Y V := by
  simp only [penalty_def]
  rw [add_add_add_comm, add_add_add_comm (h.cut U)]
  refine add_le_add (h.cut_submod U V) ?_
  rw [← ENNReal.ofReal_add (drift_nonneg ha hb ..) (drift_nonneg ha hb ..)]
  exact (ENNReal.ofReal_le_ofReal (drift_submod ha hb ..)).trans ENNReal.ofReal_add_le

theorem penalty_inf (k : h.Flat B) (e : X ≤ B) (W : Cut S) :
    h.penalty a b X (W ⊓ B) ≤ h.penalty a b X W :=
  add_le_add (by rw [inf_comm]; exact k.inf_le _) (ENNReal.ofReal_le_ofReal (drift_inf ha hb e W))

theorem penalty_image {R : Cut S} (k : h.Flat R) (X W : Cut S) :
    h.penalty a b (R.image X) (R.image W) ≤ h.penalty a b X W :=
  add_le_add (k.image_le W) (ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_left (R.gap_image_right ..) ha)
    (mul_le_mul_of_nonneg_left (R.gap_image_right ..) hb)))

theorem drift_objective (X : Cut S) :
    MinObjective (fun W => ENNReal.ofReal (drift a b X W)) where
  lsc := (ENNReal.continuous_ofReal.comp
    ((drift_continuous a b).comp (continuous_const.prodMk continuous_id))).lowerSemicontinuous
  submod U V := by
    rw [← ENNReal.ofReal_add (drift_nonneg ha hb ..) (drift_nonneg ha hb ..)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    simpa using drift_submod ha hb X X U V

omit ha hb in
theorem cut_objective : MinObjective h.cut := ⟨h.lsc_cut, h.cut_submod⟩

theorem penalty_objective (X : Cut S) : MinObjective (h.penalty a b X) :=
  h.cut_objective.add (drift_objective ha hb X)

omit ha hb

theorem bill_objective (hd : 0 ≤ d) : MinObjective (h.bill d) := by
  rw [← h.penalty_bot (b := d)]
  exact h.penalty_objective hd hd ⊥

theorem bill_inf (hd : 0 ≤ d) (k : h.Flat B) (W : Cut S) :
    h.bill d (W ⊓ B) ≤ h.bill d W := by
  rw [← h.penalty_bot (b := d)]
  exact h.penalty_inf hd hd k bot_le W

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
