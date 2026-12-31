module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Chart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Calibrated
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.Invoice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Primed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Debit

/-! # Input after pricing -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed
open scoped Ac

open Filter

/-- Priced calibrated first machine, working at one tower level. -/
structure Yoke (o : OrdFrame) (T : PlaceTower) (n : ℕ) where
  M : Machine o T
  R : Roller M.toEngine
  cal : M.Calibrated R
  full : M.Full
  bill : M.Invoiced
  m : o.Axes

namespace Yoke

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
local notation "K" => T.K n

abbrev cut (f : Piece K) (W : o.Width) :=
  y.M.slot K y.m W f.f

/-- Literal slot image locally (entry on a plate). -/
abbrev image (f : Piece K) (W : o.Width) (v : FinPlace K) :=
  y.R.image le_rfl (⟨v,rfl⟩ : AbovePrime (T.K n) v.p) y.m W f.f

variable {W U : o.Width} {f g : Piece (T.K n)} {i : Ix}

lemma rise (h : Rise U.w W.w i) (f : Piece K) :
    (y.M.gen.map (rad K y.m U W i)).push (y.cut f U) = y.cut f W :=
  (y.cal.route f.step).radial y.cal.works f.step h.nn h.le

lemma sub (h : f.f ≤ g.f) : y.cut f W ≤ y.cut g W :=
  y.cal.mono f.step g.step h

lemma rank (h : f.f.mass ≤ W.w) : rk (y.cut f W) = y.m.r K * f.f.mass :=
  (y.full.slot_rank f.step).trans (by rw [min_eq_right h])

variable (v : FinPlace (T.K n)) {a b : ℝ}

lemma strip (hf : f.f.mass ≤ W.w) (hab : a ≤ b) :
    y.M.sp n v (y.cut f W) a b = y.image f W v a b :=
  y.cal.sp_eq le_rfl (⟨v,rfl⟩ : AbovePrime K v.p) f.step
    (y.cal.fits y.full.toMedium y.full.affine _ _ f.step hf) hab

lemma reach (h : Rise U.w W.w i) (hf : f.f.mass ≤ U.w)
    (hz : i v.p = 0) (hab : a ≤ b) :
    (((y.M.win n v).map (rad K y.m U W i)).seg a b).push
      (y.M.sp n v (y.cut f U) a b) = y.image f W v a b := by
  rw [y.strip v hf hab]
  exact (y.cal.law le_rfl (⟨v,rfl⟩ : AbovePrime K v.p)).away f.step hab h.nn hz h.le

lemma damage (h : Hop U.w W.w i) (hw : f.f.mass ≤ W.w) :
    ∀ᶠ b in atTop,
      rk (y.M.sp n v (y.cut f U) 0 b ⊓ (((y.M.win n v).map (rad K y.m U W i)).seg 0 b).ker)
        = y.m.r K * f.f.moment * i v.p := by
  simp only [y.M.win_kernel h]
  exact y.full.loss_eq le_rfl (⟨v,rfl⟩ : AbovePrime K v.p) f.step h.nn
    (by linarith [h.sub_degree])

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
