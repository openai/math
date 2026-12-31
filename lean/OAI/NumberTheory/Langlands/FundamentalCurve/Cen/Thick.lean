module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
public import OAI.NumberTheory.Langlands.Degree.OptInterval

/-!
# Profitable prefixes and capacity increments

A cut optimizing against its subcuts (thick at that width) lies in the
leading prefix. Thickness tensors. For a constraint X shrunk to Y, the
capacity loss increases at rate at least gap(V,Y) once V ≤ X is thick.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter _root_.Topology
open scoped Ac


variable {R : Arith} [Ambient R]

section
variable (A : R.Bundle)

def Thick (X : A.Cut) (w : ℝ) : Prop :=
  A.degree.reward w X = A.degree.capacity X w

def crest (X : A.Cut) (w : ℝ) : A.Cut :=
  A.degree.topOpt ⊥ X w

lemma crest_le (X : A.Cut) (w : ℝ) : crest A X w ≤ X :=
  (A.degree.topOpt_mem bot_le w).1.2

lemma reward_crest (X : A.Cut) (w : ℝ) :
    A.degree.reward w (crest A X w) = A.degree.capacity X w :=
  (A.degree.topOpt_mem bot_le w).2.trans (A.degree.optVal_bot ..)

lemma thick_crest (X : A.Cut) (w : ℝ) : Thick A (crest A X w) w :=
  le_antisymm (A.degree.reward_le_capacity w le_rfl)
    ((EReal.coe_le_coe (A.degree.capacity_mono (crest_le A X w) w)).trans_eq (reward_crest ..).symm)

lemma crest_bound (X : A.Cut) (v w : ℝ) :
    A.degree.capacity X w - A.degree.capacity X v ≤ (w-v) * rk (crest A X w) := by
  rw [sub_le_iff_le_add', ← EReal.coe_le_coe_iff, EReal.coe_add, ← reward_crest A X w,
    A.degree.reward_shift w v]
  exact add_le_add (A.degree.reward_le_capacity v (crest_le ..)) le_rfl

variable {A}

lemma Thick.under {X V : A.Cut} {v : ℝ} (h : Thick A V v) (hv : V ≤ X) :
    V ≤ crest A X v := by
  have opt : V ∈ A.degree.opts ⊥ V v :=
    ⟨⟨bot_le,le_rfl⟩, h.trans (A.degree.optVal_bot ..).symm⟩
  exact (A.degree.le_topOpt opt).trans (A.degree.topOpt_mono (by simp) bot_le hv v)

lemma Thick.rate {X V : A.Cut} {v w : ℝ} (h : Thick A V v) (hv : V ≤ X)
    (D : A.Cut) (hw : v ≤ w) :
    (w-v) * gap V D ≤
      (A.degree.capacity X w - A.degree.capacity (X ⊓ D) w) -
      (A.degree.capacity X v - A.degree.capacity (X ⊓ D) v) := by
  let U := crest A X v
  let J := crest A (X ⊓ D) w
  have hu : U ≤ X := crest_le ..
  have hj : J ≤ X ⊓ D := crest_le ..
  have hcost :
      A.degree.capacity X v + A.degree.capacity (X ⊓ D) w + (w-v) * gap U J ≤
        A.degree.capacity X w + A.degree.capacity (X ⊓ D) v := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_add,
      ← reward_crest A X v, ← reward_crest A (X ⊓ D) w]
    change A.degree.reward v U + A.degree.reward w J + _ ≤ _
    refine le_trans ?_ (add_le_add
      (A.degree.reward_le_capacity w (sup_le hu (hj.trans inf_le_left)))
      (A.degree.reward_le_capacity v (inf_le_right (a := U) |>.trans hj)))
    rw [A.degree.reward_shift w v J, A.degree.reward_shift w v (U ⊔ J),
      ← add_assoc (A.degree.reward v U), add_assoc, ← EReal.coe_add, ← mul_add,
      gap_eq, add_sub_cancel, add_right_comm (A.degree.reward v (U ⊔ J))]
    exact add_le_add (A.degree.reward_supermod v U J) le_rfl
  have hg : gap V D ≤ gap U J :=
    (gap_mono_left (h.under hv) D).trans (gap_anti_right (hj.trans inf_le_right) U)
  refine (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hw)).trans ?_
  linarith only [hcost]

lemma Thick.rational {X : A.Cut} {v : ℝ} (h : Thick A X v) : A.Rational X :=
  Bundle.d_ne_bot.mp fun he => EReal.coe_ne_bot _ (h.symm.trans (A.degree.reward_eq_bot.mpr he))

variable [ChargeTensorAPI] {B : R.Bundle} {X : A.Cut} {Y : B.Cut} {u v : ℝ}

lemma rectangle_price (hx : A.Rational X) (Y : B.Cut) (u v : ℝ) :
    (A.tensor B).degree.capacity (X.tensor Y) (u+v) ≤
      A.degree.capacity X u * rk Y + rk X * B.degree.capacity Y v := by
  have top (C : R.Bundle) :
      (C.tensor B).degree.capacity ((⊤ : C.Cut).tensor Y) (u+v) ≤
        C.degree.capacity ⊤ u * rk Y + C.rank * B.degree.capacity Y v := by
    rw [Sb.tensor_eq_inf, show C.rank = rk (⊤ : C.Cut) from (Sb.rk_top C.gen).symm]
    exact (C.pairTensorLaw B).capacity_rect_le ⊤ Y u v
  rw [Sb.tensor_eq_push_left, (hx.ses.right B).capacity_push,
    ← Sb.top_tensor, hx.capacity_eq]
  exact top _

lemma Thick.tensor (h : Thick A X u) (k : Thick B Y v) :
    Thick (A.tensor B) (X.tensor Y) (u+v) := by
  refine le_antisymm ((A.tensor B).degree.reward_le_capacity _ le_rfl)
    ((EReal.coe_le_coe (rectangle_price h.rational Y u v)).trans ?_)
  have hx := h.rational
  have hy := k.rational
  unfold Thick at h k
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, ← h, ← k]
  simp only [Degree.reward, Bundle.degree_apply, Bundle.d_tensor_all,
    hx.d_eq_subbundle, hy.d_eq_subbundle, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [Sb.rk_tensor]
  exact le_of_eq (by ring)

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
