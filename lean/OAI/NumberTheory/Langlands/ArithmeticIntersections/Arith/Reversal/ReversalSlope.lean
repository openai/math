module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.RankFlip
import OAI.NumberTheory.Langlands.ReversalNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTorCut

/-!
# Reversal of slopes and compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

open MeasureTheory

theorem conv_of_neg {μ ν ρ : Measure ℝ} [SFinite μ] [SFinite ν]
    (h : ρ.map Neg.neg = μ.map Neg.neg ∗ ν.map Neg.neg) :
    ρ = μ ∗ ν := by
  have g : (μ ∗ ν).map Neg.neg = μ.map Neg.neg ∗ ν.map Neg.neg :=
    Measure.map_conv_addMonoidHom (μ := μ) (ν := ν)
      ⟨⟨Neg.neg,neg_zero⟩,neg_add⟩ measurable_neg
  have := congrArg (Measure.map Neg.neg) (h.trans g.symm)
  simpa [Measure.map_map measurable_neg measurable_neg] using this

section

variable [Coherent R] [Coherent S]

def flip (P : R.G) : RankFlip (Sb P) (Sb (r.g P)) where
  iso := (r.cutEquiv P).dual
  rank := r.rk_cut

def flipMul (P Q : R.G) : RankFlip (Sb (P ⊗ₒ Q)) (Sb (r.g P ⊗ₒ r.g Q)) where
  iso := (r.flip (P ⊗ₒ Q)).iso.trans (r.mul P Q).symm.sub
  rank X := Eq.trans ((len S.G).sb_push_monic (r.mul P Q).inv_monic (r.cut X)) (r.rk_cut X)

theorem flipMul_left {P Q : R.G} (X : Sb P) :
    r.flipMul P Q ((Sb.pair P Q).left X) =
      (Sb.pair _ _).left (r.flip P X) := by
  change (r.mul P Q).inv.push (r.cut ((Sb.pair P Q).left X)) = _
  rw [cut_left, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]; rfl

theorem flipMul_right {P Q : R.G} (X : Sb Q) :
    r.flipMul P Q ((Sb.pair P Q).right X) =
      (Sb.pair _ _).right (r.flip Q X) := by
  change (r.mul P Q).inv.push (r.cut ((Sb.pair P Q).right X)) = _
  rw [cut_right, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]; rfl

variable (A B : R.Bundle)

theorem reverses : (r.flip A.gen).Reverses A.degree (r.bundle A).degree := by
  intro X
  change (r.bundle A).d (r.cut X) = A.d X - A.d ⊤
  rw [d_cut, Bundle.d_top]

theorem reversesMul : (r.flipMul A.gen B.gen).Reverses (A.tensor B).degree
    ((r.bundle A).tensor (r.bundle B)).degree := by
  intro X
  let C := r.bundle (A.tensor B)
  let D := (r.bundle A).tensor (r.bundle B)
  change D.d ((r.mul A.gen B.gen).inv.push (r.cut X)) = _
  rw [← (r.fits_mul A B).map_lift_inv,
    C.d_push D (C.satMono_of_isIso D (r.fits_mul A B).lift.inv_isIso)]
  exact r.reverses (A.tensor B) X

theorem hn_bundle : (r.bundle A).hn = (r.flip A.gen).score A.hn :=
  (r.reverses A).hn

theorem hn_bundle_ge (t : ℝ) : (r.bundle A).hn.ge t = r.cut (A.hn.gt (-t)) := by
  rw [hn_bundle]; rfl

theorem hn_bundle_gt (t : ℝ) : (r.bundle A).hn.gt t = r.cut (A.hn.ge (-t)) := by
  rw [hn_bundle, RankFlip.gt_score]; rfl

theorem slope_bundle : (r.bundle A).slope = A.slope.map Neg.neg :=
  (r.reverses A).law

theorem slope_tensor_bundle :
    ((r.bundle A).tensor (r.bundle B)).slope = (A.tensor B).slope.map Neg.neg :=
  (r.reversesMul A B).law

end

include r

theorem compatible [Compatible R] : Compatible S := by
  let := r.coherent
  let := r.neutralTensor
  refine { convolution := fun A B => conv_of_neg ?_ }
  rw [← r.symm.slope_tensor_bundle, ← r.symm.slope_bundle, ← r.symm.slope_bundle]
  exact Compatible.convolution ..

theorem full [Full R] : Full S where
  toCompatible := r.compatible
  toComplete := r.complete
  toIsDense := r.isDense

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
