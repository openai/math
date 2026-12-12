module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ArithmeticExtension

/-!
# Block forms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {T : Hall} {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]
  {V : ArithmeticSystem 2 T n} {W : ArithmeticSystem 2 T k} {L : ArithmeticSystem 2 T (n ⊕ k)}

lemma BlockExtension.shift (h : BlockExtension V W L) (s t e) :
    ∃ b, (L.shift s t e).val =
      fromBlocks (V.shift s t e).val b 0 (W.shift s t e).val := by
  obtain ⟨b,hb⟩ := h s t (T.dock e)
  rw [L.tr_dock,V.tr_dock,W.tr_dock] at hb
  refine ⟨(L.shift s t e).val.toBlocks₁₂, ?_⟩
  ext (i|i) (j|j)
  · exact (algebraMap ℚ ℚ_[2]).injective
      (congrArg (fun M : Matrix (n ⊕ k) (n ⊕ k) ℚ_[2] => M (.inl i) (.inl j)) hb)
  · rfl
  · change _ = 0
    apply (algebraMap ℚ ℚ_[2]).injective
    rw [map_zero]
    exact congrArg (fun M : Matrix (n ⊕ k) (n ⊕ k) ℚ_[2] => M (.inr i) (.inl j)) hb
  · exact (algebraMap ℚ ℚ_[2]).injective
      (congrArg (fun M : Matrix (n ⊕ k) (n ⊕ k) ℚ_[2] => M (.inr i) (.inr j)) hb)
