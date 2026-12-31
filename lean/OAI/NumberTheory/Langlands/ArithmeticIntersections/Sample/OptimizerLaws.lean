module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.OptCharges

/-!
# Charged optimizer translation

`transfer:optimization`. Given degree translation and existence of
unconstrained core optimizers with all cut charges, deduce that both
extreme optimizers are core on an interval from a code to a core cut;
also translation.

When translating, all charges are multiplied by `scale z`. Thus the
translated objective divided by `scale z` is ordinary degree divided
by `scale z` plus the new penalties with unchanged coefficients plus
original width times rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample

variable {R : Arith} [Arith.Coherent R] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Charged problem in a neutral bundle, lower endpoint a code. We say
`A.degree lo ≠ ⊥`, equivalent to rationality. -/
structure Problem (s : Sample P G) (A : R.Bundle) (lo hi : A.Cut) (J : CutTilt A.Cut) : Prop where
  lower : s.Core A lo
  upper : s.Core A hi
  le : lo ≤ hi
  finite : A.degree lo ≠ ⊥
  uses : J.Uses (s.Core A)

/-- Translated list of charges, including scaling each coefficient. -/
def actTilt (s : Sample P G) (A : R.Bundle) (z : TimeGroup G) (J : CutTilt A.Cut) :
    CutTilt A.Cut :=
  (J.refMap (s.act A z)).rescale ⟨scale z, (scale_pos z).le⟩

/-- Inputs suffice for optimizer translation. -/
structure OptimizerLaws (s : Sample P G) : Prop extends s.Action where
  d_act {A : R.Bundle} {X : A.Cut} (h : s.Core A X) (z : TimeGroup G) :
    A.d (s.act A z X) = (↑(scale z) : EReal) * A.d X
  optimum {A : R.Bundle} (ha : A.Neutral) (J : CutTilt A.Cut) (h : J.Uses (s.Core A)) (v : ℝ) :
    ∃ X, s.Core A X ∧ X ∈ (A.degree + J.charges).opts ⊥ ⊤ v

namespace OptimizerLaws

variable {s : Sample P G} (hs : s.OptimizerLaws) {A : R.Bundle}
variable {a b x : A.Cut} {J : CutTilt A.Cut} {v : ℝ}

include hs

lemma extreme (h : s.Problem A a b J) (v : ℝ) :
    s.Core A ((A.degree + J.charges).topOpt a b v) ∧
    s.Core A ((A.degree + J.charges).botOpt a b v) :=
  A.degree.charged_mem (hs.closed A) (fun _ hx _ hy => hs.core_inf hx hy)
    (fun _ hx _ hy => hs.core_sup hx hy)
    (hs.optimum h.lower.neutral) h.lower h.upper h.le h.finite J h.uses v

lemma core_topOpt (h : s.Problem A a b J) (v : ℝ) :
    s.Core A ((A.degree + J.charges).topOpt a b v) :=
  (hs.extreme h v).1

lemma core_botOpt (h : s.Problem A a b J) (v : ℝ) :
    s.Core A ((A.degree + J.charges).botOpt a b v) :=
  (hs.extreme h v).2

lemma charge_act (hx : s.Core A x) (hJ : J.Uses (s.Core A)) (z : TimeGroup G) :
    (s.actTilt A z J).charge (s.act A z x) = scale z * J.charge x := by
  erw [actTilt, CutTilt.charge_rescale]
  apply congrArg (scale z * ·)
  induction J with
  | nil => rfl
  | cons p J ih =>
    rw [CutTilt.uses_cons] at hJ
    rw [CutTilt.refMap_cons, CutTilt.charge_cons, CutTilt.charge_cons,
      hs.toAction.gap_act hx hJ.1, ih hJ.2]

lemma reward_act (hx : s.Core A x) (hJ : J.Uses (s.Core A)) (z : TimeGroup G) (v : ℝ) :
    (A.degree + (s.actTilt A z J).charges).reward (scale z * v) (s.act A z x) =
      (↑(scale z) : EReal) * (A.degree + J.charges).reward v x := by
  rw [Degree.add_charges_reward, Degree.add_charges_reward, Degree.reward, Degree.reward,
    hs.rk_act hx, Arith.Bundle.degree_apply, Arith.Bundle.degree_apply,
    hs.d_act hx, hs.charge_act hx hJ]
  have hd := EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr (scale_pos z).le) (EReal.coe_ne_top _)
  rw [hd, hd, ← EReal.coe_mul, ← EReal.coe_mul, mul_neg, mul_assoc (scale z)]

omit hs [Group G] [TopologicalSpace G] in
private lemma scale_mul_le {z : TimeGroup G} {a b : EReal} :
    (↑(scale z) : EReal) * a ≤ (↑(scale z) : EReal) * b ↔ a ≤ b := by
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_left h
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (scale_pos z).le))
    rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (scale_pos z).ne',
      EReal.coe_one, one_mul, one_mul] at h'
  · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (scale_pos z).le)

lemma finite_act (hx : s.Core A x) (z : TimeGroup G) :
    A.degree (s.act A z x) ≠ ⊥ ↔ A.degree x ≠ ⊥ := by
  rw [ne_eq, ne_eq, Arith.Bundle.degree_apply, hs.d_act hx, ← le_bot_iff,
    ← EReal.mul_bot_of_pos (EReal.coe_pos.mpr (scale_pos z)), scale_mul_le,
    le_bot_iff, Arith.Bundle.degree_apply, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (scale_pos z))]

variable [IsTopologicalGroup G]

lemma act_problem (h : s.Problem A a b J) (z : TimeGroup G) :
    s.Problem A (s.act A z a) (s.act A z b) (s.actTilt A z J) where
  lower := h.lower.act_core z
  upper := h.upper.act_core z
  le := (hs.toAction.act_le_act h.lower h.upper z).mpr h.le
  finite := (hs.finite_act h.lower z).mpr h.finite
  uses := by
    erw [actTilt, CutTilt.uses_rescale, CutTilt.uses_refMap]
    exact h.uses.mono fun _ hx => hx.act_core z

omit [IsTopologicalGroup G] in
private lemma feasible (h : s.Problem A a b J) (z : TimeGroup G) (hx : s.Core A x) :
    s.act A z x ∈ Set.Icc (s.act A z a) (s.act A z b) ↔ x ∈ Set.Icc a b :=
  and_congr (hs.toAction.act_le_act h.lower hx z) (hs.toAction.act_le_act hx h.upper z)

private lemma lift (z : TimeGroup G) (hx : s.Core A x) :
    ∃ y, s.Core A y ∧ s.act A z y = x :=
  ⟨_, hx.act_core z⁻¹, by rw [← hs.toAction.act_mul hx, inv_mul_cancel, hx.act_one]⟩

lemma optVal_act (h : s.Problem A a b J) (z : TimeGroup G) (v : ℝ) :
    (A.degree + (s.actTilt A z J).charges).optVal (s.act A z a) (s.act A z b) (scale z * v) =
      (↑(scale z) : EReal) * (A.degree + J.charges).optVal a b v := by
  apply le_antisymm
  · have hz := hs.act_problem h z
    have hmem := (A.degree + (s.actTilt A z J).charges).topOpt_mem hz.le (scale z * v)
    obtain ⟨y,hy,he⟩ := hs.lift z (hs.core_topOpt hz (scale z * v))
    rw [← he] at hmem
    rw [← hmem.2, hs.reward_act hy h.uses, scale_mul_le]
    exact Degree.reward_le_optVal _ ((hs.feasible h z hy).mp hmem.1) v
  · have hx := hs.core_topOpt h v
    have hmem := (A.degree + J.charges).topOpt_mem h.le v
    rw [← hmem.2, ← hs.reward_act hx h.uses]
    exact Degree.reward_le_optVal _ ((hs.feasible h z hx).mpr hmem.1) _

lemma opts_act (h : s.Problem A a b J) (z : TimeGroup G) (hx : s.Core A x) (v : ℝ) :
    s.act A z x ∈ (A.degree + (s.actTilt A z J).charges).opts
      (s.act A z a) (s.act A z b) (scale z * v) ↔
      x ∈ (A.degree + J.charges).opts a b v := by
  simp only [Degree.opts, Set.mem_ofPred_eq, hs.feasible h z hx, hs.reward_act hx h.uses,
    hs.optVal_act h]
  refine and_congr Iff.rfl ?_
  rw [le_antisymm_iff, scale_mul_le, scale_mul_le, ← le_antisymm_iff]

lemma topOpt_act (h : s.Problem A a b J) (z : TimeGroup G) (v : ℝ) :
    (A.degree + (s.actTilt A z J).charges).topOpt (s.act A z a) (s.act A z b) (scale z * v) =
      s.act A z ((A.degree + J.charges).topOpt a b v) := by
  have hx := hs.core_topOpt h v
  have hz := hs.act_problem h z
  apply le_antisymm
  · obtain ⟨y, hy, he⟩ := hs.lift z (hs.core_topOpt hz (scale z * v))
    have hmem := (A.degree + (s.actTilt A z J).charges).topOpt_mem hz.le (scale z * v)
    rw [← he, hs.opts_act h z hy] at hmem
    rw [← he, hs.toAction.act_le_act hy hx]
    exact Degree.le_topOpt _ hmem
  · exact Degree.le_topOpt _ ((hs.opts_act h z hx v).mpr (Degree.topOpt_mem _ h.le v))

lemma botOpt_act (h : s.Problem A a b J) (z : TimeGroup G) (v : ℝ) :
    (A.degree + (s.actTilt A z J).charges).botOpt (s.act A z a) (s.act A z b) (scale z * v) =
      s.act A z ((A.degree + J.charges).botOpt a b v) := by
  have hx := hs.core_botOpt h v
  have hz := hs.act_problem h z
  apply le_antisymm
  · exact Degree.botOpt_le _ ((hs.opts_act h z hx v).mpr (Degree.botOpt_mem _ h.le v))
  · obtain ⟨y, hy, he⟩ := hs.lift z (hs.core_botOpt hz (scale z * v))
    have hmem := (A.degree + (s.actTilt A z J).charges).botOpt_mem hz.le (scale z * v)
    rw [← he, hs.opts_act h z hy] at hmem
    rw [← he, hs.toAction.act_le_act hx hy]
    exact Degree.botOpt_le _ hmem

omit [IsTopologicalGroup G] in
lemma full (ha : A.Neutral) (hJ : J.Uses (s.Core A)) : s.Problem A ⊥ ⊤ J :=
  ⟨hs.core_bot ha, hs.core_top ha, bot_le, by rw [A.degree.bot]; simp, hJ⟩

omit [IsTopologicalGroup G] in
lemma core_hn_ge (ha : A.Neutral) (hJ : J.Uses (s.Core A)) (t : ℝ) :
    s.Core A ((A.degree + J.charges).hn.ge t) := by
  simpa only [Degree.topOpt_univ, neg_neg] using hs.core_topOpt (hs.full ha hJ) (-t)

omit [IsTopologicalGroup G] in
lemma core_hn_gt (ha : A.Neutral) (hJ : J.Uses (s.Core A)) (t : ℝ) :
    s.Core A ((A.degree + J.charges).hn.gt t) := by
  simpa only [Degree.botOpt_univ, neg_neg] using hs.core_botOpt (hs.full ha hJ) (-t)

/- Bonus convention: reduce to charge convention by shifting width. -/
omit hs [IsTopologicalGroup G] [Group G] [TopologicalSpace G] in
lemma opts_tilt (A : R.Bundle) (a b : A.Cut) (J : CutTilt A.Cut) (v : ℝ) :
    (A.degree + J.degree).opts a b v = (A.degree + J.charges).opts a b (v + J.weightSum) := by
  simp only [Degree.opts, Degree.optVal, Degree.add_charges_reward_eq_degree, add_sub_cancel_right]

end OptimizerLaws

end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections
