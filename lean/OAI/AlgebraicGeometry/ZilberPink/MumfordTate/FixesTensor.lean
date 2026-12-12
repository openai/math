module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detector
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorPanels
import OAI.NumberTheory.Transcendence.Groups.Hodge.System

/-! # Reading fixed vectors -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open FlagInterpolation

lemma int_column {I : Type} (v : I → ℤ) :
    IsRationalPoint ℚ (Int.cast ∘ v : I → ℂ) :=
  fun σ _ => funext fun _ => map_intCast σ _

lemma keeps_iff {n : Type} [DecidableEq n] [Fintype n]
    {M : MHS n} {e : TensorExpr} {v} :
    FixesTensor M.mt e v ↔ Int.cast ∘ v ∈ (M.eval e).W 0 ∧ Int.cast ∘ v ∈ (M.eval e).F 0 := by
  have h : (M.eval e).IsHodge (Int.cast ∘ v) ↔ FixesTensor M.mt e v := by
    rw [M.isHodge_eval_iff, and_iff_right (int_column _)]
    rfl
  rw [← h]
  exact ⟨fun h => ⟨h.2.1,h.2.2⟩, fun h => ⟨int_column _, h.1, h.2⟩⟩

variable {i : FI} {X : AffineSystem i} {s : X.H.Mark} {e : TensorExpr} {v : e.idx X.n → ℤ}

lemma keeps_iff_pan :
    FixesTensor (X.V.fiber s).mt e v ↔
      Int.cast ∘ v ∈ ((pan X.V e).fiber s).W 0 ∧
      Int.cast ∘ v ∈ ((pan X.V e).fiber s).F 0 := by
  rw [keeps_iff, pan_fiber]

lemma keeps_iff_std (h : X.Good) :
    FixesTensor (X.V.fiber s).mt e v ↔
      (Int.cast ∘ v : _ → ℂ) ∈ std (-wt e X.weight) 0 ∧
      (e.eval (X.V.P s))⁻¹.val *ᵥ (Int.cast ∘ v) ∈ std (wt e X.grade) 0 := by
  rw [keeps_iff, eval_W_std (h.W s), neg_zero, eval_F_push (h.F s),
      ← mem_glSub, glSub_eq_map]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
