module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.PassPlaced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Collision

/-!
# Lower half of `transfer:finite` and translated variant

We allow translation of the prediction only (not tests),
needed as input to parabolic invariance.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Arith.Bundle

variable {R : Arith} (A : R.Bundle)

def testBid (J : CutTilt A.Cut) (v : ℝ) (X : A.Cut) : ℝ :=
  A.valD X + v * rk X - J.charge X

variable [Coherent R]

lemma coe_testBid (J : CutTilt A.Cut) (v : ℝ) {X : A.Cut} (hx : A.Rational X) :
    (↑(A.testBid J v X) : EReal) = (A.degree + J.charges).reward v X := by
  rw [testBid, sub_eq_add_neg, add_right_comm, EReal.coe_add, EReal.coe_add,
    hx.valD_eq, Degree.reward, Degree.add_apply, J.charges_apply]
  rfl

lemma rational_iff_reward_ne_bot (J : CutTilt A.Cut) (v : ℝ) (X : A.Cut) :
    A.Rational X ↔ (A.degree + J.charges).reward v X ≠ ⊥ := by
  refine ⟨fun hx => by rw [← A.coe_testBid J v hx]; simp, ?_⟩
  contrapose!
  intro hx
  rw [Degree.reward_eq_bot, Degree.add_apply, J.charges_apply]
  change A.d X + _ = ⊥
  simp [d_eq_bot.mpr hx]

lemma testBid_le (J : CutTilt A.Cut) (v : ℝ) {X M : A.Cut} (hx : A.Rational X) (h : X ≤ M) :
    A.testBid J v X ≤ (A.degree + J.charges).capacity M v :=
  EReal.coe_le_coe_iff.mp ((A.coe_testBid J v hx).trans_le (Degree.reward_le_capacity _ _ h))

lemma exists_testBid (J : CutTilt A.Cut) (M : A.Cut) (v : ℝ) :
    ∃ X ≤ M, A.Rational X ∧ (A.degree + J.charges).capacity M v = A.testBid J v X := by
  obtain ⟨⟨_,hx⟩,he⟩ := (A.degree + J.charges).topOpt_mem (bot_le (a := M)) v
  rw [Degree.optVal_bot] at he
  have hr := (A.rational_iff_reward_ne_bot J v _).mpr (ne_of_eq_of_ne he (by simp))
  exact ⟨_,hx,hr,EReal.coe_eq_coe_iff.mp ((A.coe_testBid J v hr).trans he).symm⟩

variable {A}

lemma Neutral.capacity_zero (h : A.Neutral) (J : CutTilt A.Cut) (M : A.Cut)
    {v : ℝ} (hv : v ≤ 0) :
    (A.degree + J.charges).capacity M v = 0 := by
  obtain ⟨X,_,hx,he⟩ := A.exists_testBid J M v
  refine le_antisymm (he.trans_le (sub_nonpos.mpr ?_)) (Degree.capacity_nonneg ..)
  exact (add_nonpos (EReal.coe_nonpos.mp (hx.valD_eq.trans_le (h.nonpos X)))
    (mul_nonpos_of_nonpos_of_nonneg hv (rk_nonneg _))).trans (J.charge_nonneg _)

end Arith.Bundle

lemma Sample.actTilt_one {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
    {s : Sample P G} {A : R.Bundle} {J : CutTilt A.Cut} (h : J.Uses (s.Core A)) :
    s.actTilt A 1 J = J := by
  unfold Sample.actTilt
  induction J with
  | nil => rfl
  | cons p J ih =>
    rw [CutTilt.uses_cons] at h
    erw [CutTilt.refMap_cons, CutTilt.rescale_cons, ih h.2]
    simp only [h.1.act_one,
      show (⟨scale (1 : TimeGroup G), (scale_pos _).le⟩ : NNReal) = 1 by ext; exact scale_one]
    change (1 * p.1, p.2) :: J = _
    rw [one_mul]

open FiniteTest

namespace KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [CoreAPI] [GermExactAPI] {k : KernelSource R G} (hk : k.Good s m)
  {A : R.Bundle} {X : A.Cut} {w : ℝ}
include hk

lemma act_kernel (hw : 0 ≤ w) (f : Profile G) (z : TimeGroup G) :
    s.act (k.T w) z (k.ker w f) = k.ker w (f.right z) := by
  simpa using (hk.sample.action.eq_act (hk.ker_family hw f) z).symm

lemma core_test (hw : 0 ≤ w) (hx : s.Core A X) (f : Profile G) (y : TimeGroup G) :
    s.Core (A.tensor (k.T w)) (k.test s w A X f y) := by
  have h := hk.sample.action
  exact h.core_sup (h.core_tRight (hx.act_core y) (hk.source.neutral hw))
    (h.core_tLeft (hk.ker_core hw _) hx.neutral)

lemma act_test (hw : 0 ≤ w) (hx : s.Core A X) (f : Profile G) (y z : TimeGroup G) :
    s.act (A.tensor (k.T w)) z (k.test s w A X f y) = k.test s w A X f (y*z) := by
  have h := hk.sample.action
  have hb := hk.source.neutral hw
  have hf := hk.ker_core hw (f.right y)
  unfold test Sb.boxPlus
  rw [h.act_sup (h.core_tRight (hx.act_core y) hb) (h.core_tLeft hf hx.neutral),
    h.act_tRight (hx.act_core y) hb, h.act_tLeft hf hx.neutral, hk.act_kernel hw,
    Profile.right_mul, h.act_mul hx]

lemma core_cut (ha : A.Neutral) (hw : 0 ≤ w) (p : Placement G A) (hp : p.trial.Valid s) :
    s.Core (A.tensor (k.T w)) (p.cut k s w) := by
  induction p with
  | nil => exact hk.sample.action.core_top (ha.tensor (hk.source.neutral hw))
  | cons i p ih =>
    rw [Placement.trial_cons] at hp
    exact hk.sample.action.core_inf (hk.core_test hw (hp _ List.mem_cons_self) _ _)
      (ih (fun _ h => hp _ (List.mem_cons_of_mem _ h)))

variable [SuccessiveAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma pass_cut (ha : A.Neutral) (hw : 0 ≤ w) (p : Placement G A) (hp : p.trial.Valid s)
    (z : TimeGroup G) (X : ℝ → A.Cut) :
    k.Pass w z A X (fun n => s.act (A.tensor (k.T w)) (tauBack n) (p.cut k s w))
      (fun n => (s.actTilt A z p.trial.tilt).charge (X n) + scale z * p.trial.error (s.err m)) := by
  have h := hk.sample.action
  induction p with
  | nil =>
    simpa [h.act_top (ha.tensor (hk.source.neutral hw)), Sample.actTilt]
      using (Pass.top (w := w) (z := z) (X := X) hk.toRankLaws)
  | cons i p ih =>
    rw [Placement.trial_cons] at hp
    have hi := hp _ List.mem_cons_self
    have hp' : (Placement.trial p).Valid s := fun _ h => hp _ (List.mem_cons_of_mem _ h)
    convert (hk.pass_test z i.z X hw (i := i.toRequest) hi).inf (ih hp') using 1
    · funext n
      rw [Placement.cut_cons, Placed.cut,
        h.act_inf (hk.core_test hw hi _ _) (hk.core_cut ha hw p hp'), hk.act_test hw hi]
    · funext n
      simp [Sample.actTilt, Request.coe_mass]
      ring!

lemma lower_translated (ha : A.Neutral) (hw : 0 ≤ w)
    (p : Placement G A) (hp : p.trial.Valid s) (z : TimeGroup G) :
    (A.degree + (s.actTilt A z p.trial.tilt).charges).profit (-(scale z * w)) ≤
      scale z * (rk (p.cut k s w) / k.mult + p.trial.error (s.err m)) := by
  rw [← Degree.capacity_top]
  rcases hw.eq_or_lt with he|hw'
  · rw [ha.capacity_zero _ _ (by rw [← he,mul_zero])]
    refine mul_nonneg (scale_pos _).le (add_nonneg (div_nonneg (rk_nonneg _) hk.mult_pos.le)
      (List.sum_nonneg ?_))
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg i.mass.prop (s.err_nonneg ..)
  obtain ⟨Y,_,hy,he⟩ := A.exists_testBid (s.actTilt A z p.trial.tilt) ⊤ (scale z*w)
  have hl := (hk.pass_cut ha hw p hp z (fun _ => Y)).fixed hk hw' ha hy
    (fun n => hk.sample.action.rk_act (hk.core_cut ha hw p hp) _)
  rw [he, Arith.Bundle.testBid]
  linarith only [hl]

lemma lower (ha : A.Neutral) (hw : 0 ≤ w) (p : Placement G A) (hp : p.trial.Valid s) :
    p.trial.value w - p.trial.error (s.err m) ≤ rk (p.cut k s w) / k.mult := by
  rw [sub_le_iff_le_add]
  simpa only [Trial.value, Sample.actTilt_one (p.trial.valid_iff.mp hp), scale_one, one_mul] using
    hk.lower_translated ha hw p hp 1

end KernelSource.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections
