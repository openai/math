module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.SbFactor
import OAI.MeasureTheory.Langlands.NonnegAdditive

/-!
# Evaluating ideals

`e.loss I.quot` is the depth evaluated at `e`. We prove its continuity
as an extended value, the exact trace truncation, and its basic algebra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal

open scoped Ac

variable {R : Arith}

open _root_.MeasureTheory Set
open scoped ENNReal

variable (I J : R.Ideal)

theorem act_quot : I.act I.quot = ⊥ := by
  have h := I.push_act I.sub.proj
  rw [I.act_unit, I.sub.proj_epic.range, actSub_top] at h
  exact h.symm.trans (bot_unique (Mor.push_le_iff.mpr (by rw [Mor.pull_bot, Sb.ker_proj])))

theorem quot_idem : Nonempty (IsoA I.quot (I.quot ⊗ₒ I.quot)) := by
  obtain ⟨e⟩ := I.quot_act I.quot
  have h : (I.act I.quot).proj.Monic := Mor.monic_iff_ker.mpr (by rw [Sb.ker_proj, act_quot])
  exact ⟨(h.isIso (Sb.proj_epic _)).iso.trans e⟩

variable {v : R.Place} (e : v.Eval)

section

variable [TraceKit R]

theorem loss_mul : e.loss (I * J).quot = e.loss I.quot + e.loss J.quot := by
  obtain ⟨_,_,s⟩ := I.quot_mul J
  rw [e.loss_short s, add_comm]
  congr 1
  obtain ⟨u⟩ := J.quot_act I.bundle.obj
  calc
    _ = e.loss (I.bundle.obj ⊗ₒ J.quot) :=
      iSup_congr fun t => congrArg _ (e.trace_iso u t)
    _ = _ := by
      rw [e.loss_tensor_bundle, show I.bundle.rank = 1 from R.rank_unit,
        ENNReal.ofReal_one, one_mul]

theorem loss_anti : Antitone (fun K : R.Ideal => e.loss K.quot) := by
  intro I J k
  exact iSup_mono fun t => ENNReal.ofReal_le_ofReal (e.trace_le_of_epic
    (Sb.quotOfLE_epic ((I.sub_order J).mpr k)) t)

theorem loss_one : e.loss (1 : R.Ideal).quot = 0 := by
  let X := (1 : R.Ideal).quot
  have z : IsZeroA X := R.deg_eq_zero.mp Ideal.mass_one
  let := IsBundle.of_isZero z
  let A : R.Bundle := ⟨X, _, .refl _, inferInstance⟩
  have r : A.rank = 0 := R.rk_eq_zero_bundle.mpr z
  change e.loss A.obj = 0
  refine bot_unique (iSup_le fun t => ?_)
  rw [e.trace_bundle, r, zero_mul, ENNReal.ofReal_zero]
  exact le_rfl

theorem trace_act (A : R.Bundle) (t) :
    e.trace (I.act A.obj).quot t = A.rank * e.trace I.quot t := by
  obtain ⟨u⟩ := I.quot_act A.obj
  rw [e.trace_iso u, e.trace_tensor_bundle]

end

variable [SlopeTensor R]

private theorem slope_one (t) : e.slope I.quot t = 0 ∨ e.slope I.quot t = 1 := by
  obtain ⟨u⟩ := I.quot_idem
  have p := (e.slope_le_of_epic u.hom_epic t).antisymm (e.slope_le_of_epic u.inv_epic t)
  rw [e.slope_tensor] at p
  exact or_iff_not_imp_left.mpr fun k => mul_left_cancel₀ k (p.trans (mul_one _).symm)

private theorem alternative (t) :
    e.Done I.quot t ∨ e.trace I.quot t = max t 0 := by
  rcases I.slope_one e t with h|h
  · exact .inl ((e.done_iff ..).mpr h)
  right
  rw [← e.integral_slope]
  have eqn : EqOn (e.slope I.quot) (fun _ => 1) (Ioc 0 t) := by
    intro s hs
    refine (I.slope_one e s).resolve_left ?_
    exact (lt_of_lt_of_le (by rw [h]; exact zero_lt_one) (e.slope_anti I.quot hs.2)).ne'
  rw [setIntegral_congr_fun measurableSet_Ioc eqn, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_one]

theorem trace_quot (t) :
    ENNReal.ofReal (e.trace I.quot t) = min (ENNReal.ofReal t) (e.loss I.quot) := by
  have h : e.trace I.quot t ≤ max t 0 :=
    calc
      _ ≤ e.trace R.unit.obj t := e.trace_le_of_epic I.sub.proj_epic t
      _ = _ := by rw [e.trace_bundle, show R.unit.rank = 1 from R.rank_unit, one_mul]
  refine le_antisymm (le_min ?_ (e.trace_le_loss ..)) ?_
  · simpa using ENNReal.ofReal_le_ofReal h
  · rcases I.alternative e t with k|k
    · exact (min_le_right ..).trans k
    · simp [k]

theorem continuous_loss (v : R.Place) :
    Continuous (fun e : v.Eval => e.loss I.quot) := by
  rw [continuous_iff_continuousAt]
  intro e
  have c (t : ℝ) : ContinuousAt (fun y : v.Eval =>
      min (ENNReal.ofReal t) (y.loss I.quot)) e := by
    simp_rw [← I.trace_quot]
    exact (ENNReal.continuous_ofReal.comp (Place.Eval.continuous_trace v I.quot t)).continuousAt
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨t,_,hb,_⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    exact ((tendsto_order.mp (c t)).1 _ (lt_min hb h)).mono fun y hy =>
      (lt_min_iff.mp hy).2
  · intro b h
    obtain ⟨t,_,ht,hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    exact ((tendsto_order.mp (c t)).2 _ ((min_le_right ..).trans_lt ht)).mono fun y hy =>
      ((min_lt_iff.mp hy).resolve_left (lt_irrefl _)).trans hb

theorem lower (A : R.Bundle) {U : Sb A.obj} (h : U ≤ I.act A.obj)
    {t} (k : ENNReal.ofReal t ≤ e.loss I.quot) :
    e.Lower U t := by
  have p : e.trace I.quot t = max t 0 := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (e.trace_nonneg ..) (le_max_right ..),
      trace_quot, min_eq_left k]
    simp
  refine le_antisymm (e.trace_le_of_epic U.proj_epic t) ?_
  have a := e.trace_le_of_epic (Sb.quotOfLE_epic h) t
  rw [trace_act, p] at a
  rwa [e.trace_bundle]

theorem done (A : R.Bundle) {U : Sb A.obj} (h : I.act A.obj ≤ U)
    {t} (k : e.loss I.quot ≤ ENNReal.ofReal t) :
    e.Done U.quot t := by
  have d : e.Done I.quot t := by rw [Place.Eval.Done, trace_quot, min_eq_right k]
  rw [e.done_iff]
  refine le_antisymm ?_ (e.slope_nonneg ..)
  obtain ⟨a⟩ := I.quot_act A.obj
  refine (e.slope_le_of_epic (Sb.quotOfLE_epic h) t).trans ?_
  refine (e.slope_le_of_epic a.inv_epic t).trans ?_
  rw [e.slope_tensor, (e.done_iff ..).mp d, mul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealLaw

open MeasureTheory.Langlands

open _root_.MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {R : Arith} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {I : (X → ℝ) → R.Ideal} (h : IdealLaw μ I) {b : X → ℝ}
include h

private theorem weigh (w : R.Ideal → ℝ≥0∞) (z : w 1 = 0)
    (m : ∀ A B, w (A*B) = w A + w B)
    (hb : InCone μ b) {c : ℝ} (hc : 0 ≤ c) :
    w (I (c • b)) = ENNReal.ofReal c * w (I b) := by
  have add (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      w (I ((c+d) • b)) = w (I (c • b)) + w (I (d • b)) := by
    rw [add_smul, h.add (hb.smul hc) (hb.smul hd), m]
  simpa only [one_smul] using
    scale_nonnegAdditive (fun c => w (I (c • b))) (by rw [zero_smul, h.zero, z]) add hc

theorem loss_smul [TraceKit R] {v : R.Place} (e : v.Eval)
    (hb : InCone μ b) {c : ℝ} (hc : 0 ≤ c) :
    e.loss (I (c • b)).quot = ENNReal.ofReal c * e.loss (I b).quot :=
  h.weigh (fun A => e.loss A.quot) (Ideal.loss_one e)
    (fun A B => A.loss_mul B e) hb hc

theorem size_smul {r : R.C → ℝ} (k : IsTorsionSize r)
    (hb : InCone μ b) {c : ℝ} (hc : 0 ≤ c) :
    r (I (c • b)).quot = c * r (I b).quot := by
  apply (ENNReal.ofReal_eq_ofReal_iff (k.nonneg _) (mul_nonneg hc (k.nonneg _))).mp
  rw [ENNReal.ofReal_mul hc]
  apply h.weigh (fun A => ENNReal.ofReal (r A.quot)) ?_ ?_ hb hc
  · have t := k.ideal_mul 1 1
    rw [mul_one] at t
    rw [add_left_cancel (t.symm.trans (add_zero _).symm), ENNReal.ofReal_zero]
  · intro A B
    rw [k.ideal_mul, ENNReal.ofReal_add (k.nonneg _) (k.nonneg _)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealLaw
