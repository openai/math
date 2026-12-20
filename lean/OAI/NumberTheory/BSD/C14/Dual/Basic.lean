module

public import OAI.NumberTheory.BSD.C03.Maps
public import OAI.NumberTheory.BSD.C14.DCut

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {C D : Stage}

/-- Send dual cuts forward via an additive functor. -/
def dcut (F : AddFun C D) {X : C.Obj} (U : X.DCut) : (F.obj X).DCut :=
  toDual (F.cut (ofDual U))

@[simp] theorem ofDual_dcut (F : AddFun C D) {X : C.Obj} (U : X.DCut) :
    ofDual (F.dcut U) = F.cut (ofDual U) := rfl

namespace Link

variable {F : AddFun C D} {X x} (l : F.Link X x)

def dcut (U : X.DCut) : x.DCut := toDual (l.cut (ofDual U))

@[simp] theorem ofDual_dcut (U : X.DCut) :
    ofDual (l.dcut U) = l.cut (ofDual U) := rfl

theorem dcut_eq (U : X.DCut) :
    l.dcut U = l.iso.hom.dcomap (F.dcut U) := rfl

end Link
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} (B : A.Bundle)

abbrev DCut := B.fiber.DCut

/-- Rational cut (dual convention). -/
def DGood (U : B.DCut) : Prop := B.Good (ofDual U)

/-- Cost, for rational cuts (dual convention). -/
def fee (U : B.DCut) : ℝ := B.mass - B.price (ofDual U)

open Classical in
/-- Cost, taking value ∞ on irrational cuts (dual convention). -/
def cost (U : B.DCut) : WithTop ℝ :=
  if B.DGood U then (B.fee U : WithTop ℝ) else ⊤

/-- Cost-zero cut in a neutral bundle (dual convention). -/
def DClear (U : B.DCut) : Prop := B.Clear (ofDual U)

theorem good_ofDual (U : B.DCut) : B.Good (ofDual U) ↔ B.DGood U := Iff.rfl

theorem dgood_toDual (X : B.Cut) : B.DGood (toDual X) ↔ B.Good X := Iff.rfl

theorem clear_ofDual (U : B.DCut) : B.Clear (ofDual U) ↔ B.DClear U := Iff.rfl

theorem dclear_toDual (X : B.Cut) : B.DClear (toDual X) ↔ B.Clear X := Iff.rfl

@[simp] theorem cost_eq_top (U : B.DCut) : B.cost U = ⊤ ↔ ¬B.DGood U := by
  by_cases h : B.DGood U <;> simp [cost, h]

@[simp] theorem cost_ne_top (U : B.DCut) : B.cost U ≠ ⊤ ↔ B.DGood U := by simp

theorem fee_add_price (U : B.DCut) : B.fee U + B.price (ofDual U) = B.mass :=
  sub_add_cancel ..

theorem price_ofDual (U : B.DCut) : B.price (ofDual U) = B.mass - B.fee U := by
  rw [fee]; abel

theorem fee_toDual (X : B.Cut) : B.fee (toDual X) = B.mass - B.price X := rfl

variable {B} {U : B.DCut}

theorem DGood.good (h : B.DGood U) : B.Good (ofDual U) := h

theorem DGood.cost_eq (h : B.DGood U) : B.cost U = (B.fee U : ℝ) := ite_eq_left h

theorem cost_le_coe {z : ℝ} :
    B.cost U ≤ z ↔ B.DGood U ∧ B.fee U ≤ z := by
  by_cases h : B.DGood U <;> simp [cost, h]

theorem cost_le_iff {z : ℝ} :
    B.cost U ≤ z ↔ ↑(B.mass - z) ≤ B.deg (ofDual U) := by
  by_cases h : B.DGood U
  · rw [h.cost_eq, B.deg_eq h.good, WithTop.coe_le_coe,
      WithBot.coe_le_coe, fee]
    exact sub_le_comm
  · have : ¬B.Good (ofDual U) := h
    rw [(B.deg_eq_bot _).mpr this, (B.cost_eq_top _).mpr h]
    simp

theorem le_cost_iff {z : ℝ} :
    ↑z ≤ B.cost U ↔ B.deg (ofDual U) ≤ ↑(B.mass - z) := by
  by_cases h : B.DGood U
  · rw [h.cost_eq, B.deg_eq h.good, WithTop.coe_le_coe,
      WithBot.coe_le_coe, fee]
    exact le_sub_comm
  · have : ¬B.Good (ofDual U) := h
    rw [(B.deg_eq_bot _).mpr this, (B.cost_eq_top _).mpr h]
    simp

/-- Semistability of slope s implies cost density ≥ s in dual orientation. -/
theorem Semistable.le_cost {s : ℝ} (h : B.Semistable s) (U : B.DCut) :
    ↑(s * len U) ≤ B.cost U := by
  apply le_cost_iff.mpr
  have : B.mass - s * len U = s * len (ofDual U) := by
    rw [h.1, rank, ShaFiniteness.Stage.Obj.DCut.len_def]; ring
  rw [this]; exact h.2 _

theorem Neutral.cost_nonneg (h : B.Neutral) (U : B.DCut) : 0 ≤ B.cost U := by
  simpa using h.le_cost U

theorem Semistable.le_fee {s : ℝ} (h : B.Semistable s) (hU : B.DGood U) :
    s * len U ≤ B.fee U := by
  rw [← WithTop.coe_le_coe, ← hU.cost_eq]
  exact h.le_cost U

theorem Neutral.fee_nonneg (h : B.Neutral) (hU : B.DGood U) : 0 ≤ B.fee U := by
  simpa using h.le_fee hU

namespace DClear

theorem neutral (h : B.DClear U) : B.Neutral := h.1

theorem clear (h : B.DClear U) : B.Clear (ofDual U) := h

theorem dgood (h : B.DClear U) : B.DGood U :=
  (B.deg_ne_bot _).mp (by rw [h.2]; simp)

theorem fee_eq_zero (h : B.DClear U) : B.fee U = 0 := by
  have he := h.2
  rw [B.deg_eq h.dgood.good, ← WithBot.coe_zero, WithBot.coe_eq_coe] at he
  rw [fee, he, h.neutral.1]
  simp

theorem cost_eq_zero (h : B.DClear U) : B.cost U = 0 := by
  rw [h.dgood.cost_eq, h.fee_eq_zero, WithTop.coe_zero]

end DClear

theorem Neutral.dclear (h : B.Neutral) (hU : B.DGood U) (h0 : B.fee U = 0) :
    B.DClear U := by
  refine ⟨h, ?_⟩
  rw [B.deg_eq hU.good, price_ofDual, h0, h.1]
  simp

theorem Neutral.dclear_iff (h : B.Neutral) (U : B.DCut) :
    B.DClear U ↔ B.cost U = 0 := by
  refine ⟨DClear.cost_eq_zero, fun h0 => ?_⟩
  have hu : B.DGood U := by rw [← B.cost_ne_top, h0]; simp
  rw [hu.cost_eq, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h0
  exact h.dclear hu h0

end OAI.NumberTheory.BSD.AC.Bundle
