module

public import OAI.NumberTheory.Langlands.RankedDegree
public import OAI.NumberTheory.Langlands.RankedInterval
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Degree on an interval
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  (D : Degree L) {a b : L}

theorem coe_of_ne_bot (ha : D a ≠ ⊥) :
    ((D a).toReal : EReal) = D a :=
  EReal.coe_toReal (D.ne_top _) ha

@[simp] theorem bot_ne_bot : D ⊥ ≠ ⊥ := by simp

theorem finite_sup_inf (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) :
    D (a ⊔ b) ≠ ⊥ ∧ D (a ⊓ b) ≠ ⊥ :=
  EReal.add_ne_bot_iff.mp ((bot_lt_iff_ne_bot.mpr
    (EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩)).trans_le (D.supermod a b)).ne'

/-- Degree on an interval with finite-degree endpoints. -/
def slice (h : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) :
    Degree (RankIcc h) where
  toFun x := D x.val - D a
  bot := by
    rw [RankIcc.val_bot, ← D.coe_of_ne_bot ha, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  top_ne_bot := by
    rw [RankIcc.val_top, ← D.coe_of_ne_bot ha, ← D.coe_of_ne_bot hb, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _

  bounded := by
    obtain ⟨C, hC⟩ := D.bounded
    refine ⟨C - (D a).toReal, fun x => ?_⟩
    rw [EReal.coe_sub, D.coe_of_ne_bot ha]
    exact add_le_add (hC x.val) le_rfl
  supermod := by
    intro x y
    simp only [RankIcc.val_sup, RankIcc.val_inf, sub_eq_add_neg]
    rw [add_add_add_comm (D x.val), add_add_add_comm (D (x.val ⊔ y.val))]
    exact add_le_add (D.supermod ..) le_rfl
  usc := by
    let := Ranked.metricSpace L
    exact (D.upperSemicontinuous.comp (RankIcc.isometry_val h).continuous).add'
      upperSemicontinuous_const fun x =>
      EReal.continuousAt_add (.inl (D.ne_top _)) (.inr (by simpa using ha))

variable (h : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥)

@[simp]
theorem slice_apply (x : RankIcc h) :
    D.slice h ha hb x = D x.val - D a := rfl

theorem total_slice : (D.slice h ha hb).total = (D b).toReal - (D a).toReal := by
  apply EReal.coe_eq_coe_iff.mp
  rw [coe_total, slice_apply, RankIcc.val_top, EReal.coe_sub,
    D.coe_of_ne_bot ha, D.coe_of_ne_bot hb]

theorem slice_ne_bot_iff (x : RankIcc h) :
    D.slice h ha hb x ≠ ⊥ ↔ D x.val ≠ ⊥ := by
  rw [slice_apply, sub_eq_add_neg, EReal.add_ne_bot_iff]
  simp

theorem net_slice (t : ℝ) (x : RankIcc h) :
    (D.slice h ha hb).net t x = D.net t x.val - D.net t a := by
  rw [net, net, net, slice_apply, RankIcc.rk_eq, mul_sub]
  -- Reduce finite parts to reals.
  rw [← D.coe_of_ne_bot ha, ← EReal.coe_sub]
  simp only [sub_eq_add_neg, add_assoc]
  congr 1
  simp only [← EReal.coe_neg, ← EReal.coe_add]
  congr 1
  abel

/-- Low (initial) slice. -/
abbrev low (ha : D a ≠ ⊥) : Degree (RankIcc (bot_le : ⊥ ≤ a)) :=
  D.slice bot_le D.bot_ne_bot ha

/-- High (terminal) slice. -/
abbrev high (ha : D a ≠ ⊥) : Degree (RankIcc (le_top : a ≤ ⊤)) :=
  D.slice le_top ha D.top_ne_bot

attribute [simp] low high

end OAI.NumberTheory.Langlands.Degree
