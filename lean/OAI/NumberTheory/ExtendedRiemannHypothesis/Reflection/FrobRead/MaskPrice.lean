module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Propagation

/-!
# Frobenius read extraction for masks
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable [Mask.Law] {q : ℕ} [Fact q.Prime]
    {K L α : Type} [Field K] [Finite L] [Nonempty L] [Finite α]

/-- Frobenius read extraction (`r:frobread`) in mask price form:
an exact copy of a signal with a covering read costs at most
a constant divided by the scale. -/
public theorem Pricing.maskPrice_frob (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t)
    {V : View Plane L} {M : α → Mask} {x : α → L → ZMod q}
    (hM : ∀ i, (M i).profile 0 < 0)
    {z : L → ZMod q} {f : PL} (hz : (V.maskBose M x).Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    P.maskPrice t (V ⊔ View.copy v z) M x ≤ P.maskPrice t V M x + A * q / t := by
  let := Fintype.ofFinite α
  have hf : ((V ⊔ View.copy v z).maskBose M x).press P t ≤
      (V.maskBose M x).press P t + (A * q / t : ℝ) :=
    Bose.press_frob _ P ht 1 hz hA h
  rwa [P.press_maskBose ht _ hM, P.press_maskBose ht _ hM, ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_right_comm _ _ (A * q / t), add_le_add_iff_right] at hf

end OAI.NumberTheory.ExtendedRiemannHypothesis
