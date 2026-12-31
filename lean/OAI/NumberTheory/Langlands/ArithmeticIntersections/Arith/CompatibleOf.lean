module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
public import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Constructors for Compatible and Ambient

Neutrality of unit. Tensor closure follows from convolution.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Probability

open scoped Ac

variable {R : Arith}

open MeasureTheory

theorem bot_or_top_unit (X : R.unit.Cut) : X = ⊥ ∨ X = ⊤ := by
  rw [← X.range_incl]
  by_cases h : X.incl = 0
  · left; rw [h]; simp
  · exact .inr (Mor.epic_to_tUnit h).range

theorem neutral_unit (R : Arith) : R.unit.Neutral := by
  refine ⟨R.deg_unit, fun X => ?_⟩
  rcases bot_or_top_unit X with rfl | rfl
  · rw [Bundle.d_bot]
  · rw [Bundle.d_top, show R.unit.deg = 0 from R.deg_unit, EReal.coe_zero]

variable [Coherent R]

namespace Bundle

variable {A : R.Bundle}

theorem degree_neutral : A.degree.Neutral ↔ A.Neutral := by
  unfold Degree.Neutral
  rw [degree_apply, d_top, EReal.coe_eq_zero]
  exact ⟨fun ⟨ha, hb⟩ => ⟨hb, ha⟩, fun h => ⟨h.nonpos, h.deg⟩⟩

theorem hn_eq_zero : A.hn = 0 ↔ A.Neutral :=
  A.degree.hn_eq_zero_iff.trans degree_neutral

end Bundle

theorem Compatible.of_hn
    (h : ∀ A B : R.Bundle, (A.tensor B).hn = A.hn.tensor B.hn) : Compatible R where
  unit := R.neutral_unit
  tensor := by
    intro A B ha hb
    rw [← Bundle.hn_eq_zero] at ha hb ⊢
    rw [h, ha, hb, Score.tensor, IndepPair.tensor_zero, RankHom.mapScore_zero]
  convolution A B := by
    unfold Bundle.slope
    rw [h, Score.tensor, IndepPair.law_tensor_eq]

theorem Compatible.of_callUpper
    (h : ∀ A B : R.Bundle, A.degree.CallUpper B.degree (A.tensor B).degree) :
    Compatible R :=
  Compatible.of_hn fun A B => (A.rectRule B).hn (h A B)

theorem Compatible.of_convolution
    (h : ∀ A B : R.Bundle, (A.tensor B).slope = A.slope ∗ B.slope) :
    Compatible R := by
  refine Compatible.of_callUpper fun A B t => ?_
  rw [Degree.profit_eq_callPayoff]
  exact le_of_eq (congrArg (Langlands.callPayoff · t) (h A B))

variable [Complete R]

theorem Ambient.of_tiltConvolution (h : TiltConvolution R) : Ambient R where
  toCompatible := Compatible.of_convolution fun A B => by
    have e := h A B .nil (by simp) (by simp)
    rw [A.tilt_nil, B.tilt_nil, (A.tensor B).tilt_nil] at e
    exact e
  tiltConvolution := h

theorem Ambient.of_callUpper
    (h : ∀ (A B : R.Bundle) {fs : List (Score A.Cut)} {gs : List (Score B.Cut)}
      {hs : List (Score (A.tensor B).Cut)},
      TensorList fs gs hs → (∀ F ∈ fs, F.FiniteStep) → (∀ G ∈ gs, G.FiniteStep) →
      (A.tilt fs).CallUpper (B.tilt gs) ((A.tensor B).tilt hs)) :
    Ambient R := by
  refine Ambient.of_tiltConvolution fun A B _ _ _ ht hf hg => ?_
  rw [(A.rectRule_tilt B ht (fun F hF => (hf F hF).bounded.l2.l1)
        (fun G hG => (hg G hG).bounded.l2.l1)).hn (h A B ht hf hg)]
  exact IndepPair.law_tensor_eq ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
