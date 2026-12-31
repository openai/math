module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Degree.CapacityTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Charge and capacity tensor laws

Specialize ambient tilt convolution to cut charges, lifting
separately through tensor cylinders. Deduce the convolution
formula for capacity of tensor products.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter MeasureTheory
open scoped Ac

/-- Interface to paired tilt compatibility (here just separate
tilts through cylinders). -/
class ChargeTensorAPI : Prop where
  convolution {R : Arith} [Ambient R] (A B : R.Bundle) (J : CutTilt A.Cut) (K : CutTilt B.Cut) :
    ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).charges +
        (K.refMap (tLeft A.gen).sub).charges).hn.law =
      (A.degree + J.charges).hn.law ∗ (B.degree + K.charges).hn.law

namespace Bundle

variable {R : Arith}

section

variable [Coherent R] {A B C : R.Bundle}

lemma degree_total (A : R.Bundle) : A.degree.total = A.deg := by
  apply EReal.coe_eq_coe_iff.mp
  rw [Degree.coe_total, degree_apply, d_top]

lemma Neutral.total_zero (h : A.Neutral) : A.degree.total = 0 := A.degree_total.trans h.deg

lemma Neutral.profit_zero (h : A.Neutral) : A.degree.profit 0 = 0 := by
  apply le_antisymm (A.degree.profit_le fun X => ?_) (A.degree.profit_nonneg 0)
  rw [Degree.net_zero, degree_apply, EReal.coe_zero]
  exact h.nonpos X

lemma capacity_push {i : Mor A.gen B.gen} (hm : i.Monic)
    (hd : ∀ X, B.d (i.push X) = A.d X)
    (X : A.Cut) (v : ℝ) :
    B.degree.capacity (i.push X) v = A.degree.capacity X v := by
  have hr (Y) : B.degree.reward v (i.push Y) = A.degree.reward v Y := by
    have hr : rk (i.push Y) = rk Y := (len _).sb_push_monic hm Y
    simp only [Degree.reward, degree_apply, hd, hr]
  refine le_antisymm (B.degree.capacity_le fun Y hy => ?_) (A.degree.capacity_le fun Y hy => ?_)
  · have e : i.push (i.pull Y) = Y :=
      i.push_pull Y |>.trans (inf_eq_left.mpr (hy.trans (i.push_le_range X)))

    rw [← e, hr]
    exact A.degree.reward_le_capacity v (hm.push_le_push.mp (e.le.trans hy))
  · rw [← hr]
    exact B.degree.reward_le_capacity v (hm.push_le_push.mpr hy)

lemma SES.capacity_push {i : Mor A.gen B.gen} {p : Mor B.gen C.gen} (h : SES A B C i p)
    (X : A.Cut) (v : ℝ) :
    B.degree.capacity (i.push X) v = A.degree.capacity X v :=
  Bundle.capacity_push h.short.monic h.d_push X v

lemma Rational.capacity_eq {X : A.Cut} (h : A.Rational X) (v : ℝ) :
    A.degree.capacity X v = h.subbundle.degree.capacity ⊤ v := by
  simpa only [Mor.push_top, Sb.range_incl] using h.ses.capacity_push ⊤ v

end

variable [ChargeTensorAPI] [Ambient R] (A B : R.Bundle)

/-- Both-axis version (also use `Degree.TensorLaw.charges`). -/
lemma tensorLaw_left_charges (K : CutTilt B.Cut) :
    Degree.TensorLaw A.degree (B.degree + K.charges)
      ((A.tensor B).degree + (K.refMap (tLeft A.gen).sub).charges)
      (tRight B.gen).sub :=
  ⟨fun J => by rw [add_right_comm, ChargeTensorAPI.convolution]⟩

lemma tensorLaw_right_charges (J : CutTilt A.Cut) :
    Degree.TensorLaw B.degree (A.degree + J.charges)
      ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).charges)
      (tLeft A.gen).sub :=
  ⟨fun K => by rw [ChargeTensorAPI.convolution, Measure.conv_comm]⟩

lemma tensorLaw_left :
    Degree.TensorLaw A.degree B.degree (A.tensor B).degree (tRight B.gen).sub := by
  simpa only [CutTilt.refMap_nil, CutTilt.charges_nil, add_zero] using A.tensorLaw_left_charges B []

lemma tensorLaw_right :
    Degree.TensorLaw B.degree A.degree (A.tensor B).degree (tLeft A.gen).sub := by
  simpa only [CutTilt.refMap_nil, CutTilt.charges_nil, add_zero] using A.tensorLaw_right_charges B []

lemma capacity_tRight (X : A.Cut) (v : ℝ) :
    (A.tensor B).degree.capacity ((tRight B.gen).sub X) v =
      ∫ t, A.degree.capacity X (v+t) ∂B.slope :=
  (A.tensorLaw_left B).capacity X v

lemma capacity_tLeft (Y : B.Cut) (v : ℝ) :
    (A.tensor B).degree.capacity ((tLeft A.gen).sub Y) v =
      ∫ t, B.degree.capacity Y (v+t) ∂A.slope :=
  (A.tensorLaw_right B).capacity Y v

variable {A B}

lemma Neutral.capacity_tRight (h : B.Neutral) (A : R.Bundle) (X : A.Cut) (v : ℝ) :
    (A.tensor B).degree.capacity ((tRight B.gen).sub X) v =
      B.rank * A.degree.capacity X v := by
  rw [(A.tensorLaw_left B).capacity_neutral h.total_zero h.profit_zero, Sb.rk_top]
  rfl

lemma Neutral.capacity_tLeft (h : A.Neutral) (B : R.Bundle) (Y : B.Cut) (v : ℝ) :
    (A.tensor B).degree.capacity ((tLeft A.gen).sub Y) v =
      A.rank * B.degree.capacity Y v := by
  rw [(A.tensorLaw_right B).capacity_neutral h.total_zero h.profit_zero, Sb.rk_top]
  rfl

lemma Rational.capacity_tensor {X : A.Cut} (hx : A.Rational X) (B : R.Bundle) (Y : B.Cut)
    (v : ℝ) :
    (A.tensor B).degree.capacity (X.tensor Y) v =
      ∫ t, B.degree.capacity Y (v+t) ∂hx.subbundle.slope := by
  rw [Sb.tensor_eq_push_left, (hx.ses.right B).capacity_push]
  exact hx.subbundle.capacity_tLeft B Y v

lemma Rational.capacity_tensor' {Y : B.Cut} (hy : B.Rational Y) (A : R.Bundle) (X : A.Cut)
    (v : ℝ) :
    (A.tensor B).degree.capacity (X.tensor Y) v =
      ∫ t, A.degree.capacity X (v+t) ∂hy.subbundle.slope := by
  rw [Sb.tensor_eq_push_right, (hy.ses.left A).capacity_push]
  exact A.capacity_tRight hy.subbundle X v

end Bundle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
