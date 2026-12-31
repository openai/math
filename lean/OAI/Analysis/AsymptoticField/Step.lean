module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Regular
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Definition
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.MVT

/-!
# Smooth step on the asymptotic field

`Real.smoothTransition` descends to the field; monotonicity and
interpolation give jet bounds relative to its own value. Thus its
norm is constant across distances strictly smaller than one
(by the general `Regular.norm_eq_of_cjet`).

Also the speed (`stepDot`), and an affine copy (`cramp`).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField
open Filter Set Metric
open scoped ContDiff Topology

variable [Scale]

/-- Lift of `Real.smoothTransition`. See `sm_cstep`, `Represents.cstep`. This is zero on
`x ≤ 0` and one on `x ≥ 1`. Caution: it is *not* strictly increasing on the full
asymptotic interval `(0, 1)`: at sufficiently small positive points it is still zero. -/
def cstep (x : 𝓡) : 𝓡 :=
  DCol.lift (fun i => Real.smoothTransition (reprSeq x i))

omit [Scale] in
private theorem step_bound (k : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k Real.smoothTransition x‖ ≤ B :=
  ⟨_, fun x => (jetAt_smoothTransition x).iter_le (by positivity) le_rfl⟩

theorem sm_cstep : SMRep (fun _ => Real.smoothTransition) cstep := by
  have h : TameOn (fun _ => Real.smoothTransition) (univ : Set 𝓡) := by
    intro x _ _ _
    refine ⟨fun _ => .of_forall fun _ => (jetAt_smoothTransition _).smooth, fun k => ?_⟩
    obtain ⟨B, hB⟩ := step_bound k
    exact (PolyGrowth.const B).mono (.of_forall fun _ => (hB _).trans (le_abs_self _))
  refine ⟨h, fun x z hz hx => ?_⟩
  have hr := represents_reprSeq z
  exact (DCol.represents_lift (h hz hr).value).congr_rapid (h.rapid hz hx hr)

theorem Represents.cstep {x : RepresentativeSequence ℝ} {a : 𝓡} (hx : Represents x a) :
    Represents (fun i => Real.smoothTransition (x i)) (cstep a) :=
  sm_cstep.repOn trivial hx

theorem regular_cstep : Regular cstep := sm_cstep.regOn

omit [Scale] in
/-- Bounds with a real constant per order, uniform through scales. -/
theorem cstep_fee (n : ℕ) :
    ∃ B : ℝ, ∀ [Scale] (x : 𝓡) (vs : List 𝓡), vs.length = n →
      |cds univ vs cstep x| ≤ fixed B * |vs.prod| := by
  obtain ⟨B, h⟩ := step_bound n
  refine ⟨B, ?_⟩
  rintro _ x vs rfl
  rw [← vs.ofFn_get, List.prod_ofFn]
  have rv j := represents_reprSeq (vs.get j)
  refine ((sm_cstep.cds uniqueDiffOn_univ (u := fun i j => reprSeq (vs.get j) i)
    rv).repOn trivial (represents_reprSeq x)).abs.le
    ((represents_fixed B).mul (Represents.finsetProd rv _).abs) (.of_forall fun _ => ?_)
  rw [Finset.abs_prod]
  exact ContinuousMultilinearMap.le_of_opNorm_le (h _) _

theorem cjet_cstep (x : 𝓡) : JetBound {v | ‖v‖ ≤ 1} cstep x 1 := by
  refine ⟨regular_cstep.regAt univ_mem, fun vs hv => ?_⟩
  obtain ⟨B, h⟩ := cstep_fee vs.length
  rw [← norm_abs_eq_norm]
  refine (norm_mono (abs_nonneg _) (h x vs rfl)).trans ?_
  rw [norm_mul, norm_abs_eq_norm]
  refine ProductBound.le_one (norm_fixed_le _) (norm_nonneg _) ?_
  rw [← vs.ofFn_get, List.prod_ofFn, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hv _ (List.get_mem ..))

/-! ## Shape and operations -/

section

theorem cstep_fixed (x : ℝ) : cstep (fixed x) = fixed (Real.smoothTransition x) :=
  (represents_fixed x).cstep.eq (represents_fixed _)

@[simp] theorem cstep_zero : cstep 0 = 0 := by simpa using cstep_fixed 0
@[simp] theorem cstep_one : cstep 1 = 1 := by simpa using cstep_fixed 1

theorem cstep_nonneg (x : 𝓡) : 0 ≤ cstep x :=
  Represents.zero.le (represents_reprSeq x).cstep
    (Eventually.of_forall fun _ => Real.smoothTransition.nonneg _)

theorem cstep_le_one (x : 𝓡) : cstep x ≤ 1 :=
  (represents_reprSeq x).cstep.le Represents.one
    (Eventually.of_forall fun _ => Real.smoothTransition.le_one _)

theorem monotone_cstep : Monotone cstep := by
  intro x y h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (represents_reprSeq x).cstep.le (represents_reprSeq y).cstep
    (((represents_reprSeq x).lt (represents_reprSeq y) h).mono fun _ h =>
      Real.smoothTransition.monotone h.le)

theorem cstep_zero_of_nonpos {x : 𝓡} (hx : x ≤ 0) : cstep x = 0 :=
  le_antisymm ((monotone_cstep hx).trans_eq cstep_zero) (cstep_nonneg x)

theorem cstep_one_of_one_le {x : 𝓡} (hx : 1 ≤ x) : cstep x = 1 :=
  le_antisymm (cstep_le_one x) (cstep_one.symm.trans_le (monotone_cstep hx))

theorem cstep_one_sub (x : 𝓡) : cstep (1 - x) = 1 - cstep x := by
  have h (y : ℝ) : Real.smoothTransition (1 - y) = 1 - Real.smoothTransition y := by
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, add_comm]
    rw [eq_sub_iff_add_eq, ← add_div, add_comm]
    exact div_self (Real.smoothTransition.pos_denom y).ne'
  exact (Represents.one.sub (represents_reprSeq x)).cstep.eq_of_eq
    (Represents.one.sub (represents_reprSeq x).cstep)
    (.of_forall fun _ => h _)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X} {x : X} {f : X → 𝓡}

@[fun_prop] theorem NearlyInternalOn.cstep (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => cstep (f x)) S := regular_cstep.ni.after hf

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

@[fun_prop] theorem RegularOn.cstep (hf : RegularOn f S) :
    RegularOn (fun x => cstep (f x)) S := regular_cstep.after hf

@[fun_prop] theorem RegularAt.cstep (hf : RegularAt f x) :
    RegularAt (fun x => cstep (f x)) x := (regular_cstep.regAt univ_mem).comp hf

end

/-! ## Relative bounds

A relative first derivative bound on an interval implies the norm is constant over
distances strictly smaller than the symbol scale. In particular this applies at scale
one to the smooth step: to estimate relative to the value at `x`, interpolate over
`Iic x`, where the function itself is suitably bounded by monotonicity.
-/

section
variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  {a b : 𝓡} {f : 𝓡 → Y} {r : ℝ}

theorem NearlyInternalOn.norm_eq_of_deriv_le
    (hf : NearlyInternalOn f (uIcc a b)) {f' : 𝓡 → Y}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ uIcc a b, ‖f' x‖ ≤ ‖f x‖ / r)
    (hr : ‖a - b‖ < r) : ‖f a‖ = ‖f b‖ := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have step {x y} (e : uIcc x y = uIcc a b) (hs : ‖y - x‖ < r) : ‖f y‖ ≤ ‖f x‖ := by
    have hx : NearlyInternalOn f (uIcc x y) := e.symm ▸ hf
    refine (hx.small_gronwall (f' := f') (R := r⁻¹) ?_ ?_ (by positivity)
      (by rwa [inv_mul_lt_iff₀ hr0, mul_one])).1
    · rw [e]; exact fun t ht => (hd t ht).hasDerivWithinAt
    · rw [e]; intro t ht; rw [mul_comm, ← div_eq_mul_inv]; exact h t ht
  exact le_antisymm (step (uIcc_comm ..) hr) (step rfl (by rwa [norm_sub_rev]))

theorem NearlyInternalOn.norm_eq_of_cjet
    (hf : NearlyInternalOn f (uIcc a b))
    (h : ∀ x ∈ uIcc a b, JetBound {v | ‖v‖ ≤ r} f x ‖f x‖)
    (hr : ‖a - b‖ < r) : ‖f a‖ = ‖f b‖ := by
  refine hf.norm_eq_of_deriv_le (f' := dirDerivWithin univ 1 f) ?_ ?_ hr
  · intro x hx
    rw [dirDerivWithin_univ]
    exact (h x hx).reg.diff.hasFDerivAt.hasDerivAt
  · intro x hx
    have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
    simpa using ((h x hx).dirDerivWithin_of_ball_subset hr0
      (fun _ hv => mem_closedBall_zero_iff.mp hv) 1).norm

theorem Regular.norm_eq_of_cjet (hf : Regular f)
    (h : ∀ x, JetBound {v | ‖v‖ ≤ r} f x ‖f x‖)
    (hr : ‖a - b‖ < r) : ‖f a‖ = ‖f b‖ :=
  (hf.ni.mono (subset_univ _)).norm_eq_of_cjet (fun x _ => h x) hr

end

theorem cjet_cstep_rel (x : 𝓡) : JetBound {v | ‖v‖ ≤ 1} cstep x ‖cstep x‖ := by
  exact regular_cstep.interp isOpen_univ (subset_univ _) (.of_isLowerSet (isLowerSet_Iic _))
    (fun y _ => cjet_cstep y)
    (fun y hy => norm_mono (cstep_nonneg y) (monotone_cstep hy)) x self_mem_Iic

theorem norm_cstep_eq {x y : 𝓡} (h : ‖x - y‖ < 1) : ‖cstep x‖ = ‖cstep y‖ :=
  Regular.norm_eq_of_cjet regular_cstep cjet_cstep_rel h

/-! ## Flatness and speed -/

theorem flat_cstep_left {t : 𝓡} (h : t ≤ 0) :
    ∀ᶠ s in 𝓝 t, cstep s = 0 := by
  filter_upwards [ball_mem_nhds t zero_lt_one] with s hs
  rw [← norm_eq_zero, norm_cstep_eq (mem_ball_iff_norm.mp hs), cstep_zero_of_nonpos h, norm_zero]

theorem flat_cstep_right {t : 𝓡} (h : 1 ≤ t) :
    ∀ᶠ s in 𝓝 t, cstep s = 1 := by
  have h' : 1 - t ≤ 0 := sub_nonpos.mpr h
  filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually
    (flat_cstep_left h')] with s hs
  exact (sub_eq_zero.mp ((cstep_one_sub s).symm.trans hs)).symm

/-- Step speed. -/
def stepDot := dirDerivWithin univ (1 : 𝓡) cstep

theorem regular_stepDot : Regular stepDot := regular_cstep.cd uniqueDiffOn_univ 1

theorem jetNorm_stepDot (t) : JetBound (closedBall 0 1) stepDot t 1 :=
  ((cjet_cstep _).cd (by simp)).mono_set fun _ hx => mem_closedBall_zero_iff.mp hx

theorem hasDerivAt_cstep (t) : HasDerivAt cstep (stepDot t) t := by
  rw [stepDot, dirDerivWithin_univ]
  exact (regular_cstep.regAt Filter.univ_mem).diff.hasFDerivAt.hasDerivAt

theorem stepDot_silent {t} (h : t ∉ Ioo (0 : 𝓡) 1) : stepDot t = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, cstep =ᶠ[nhds t] fun _ => c := by
    rcases le_or_gt t 0 with h0 | h0
    · exact ⟨_, flat_cstep_left h0⟩
    · exact ⟨_, flat_cstep_right (le_of_not_gt fun ht => h ⟨h0, ht⟩)⟩
  rw [stepDot, dirDerivWithin_univ, hc.fderiv_eq, ← dirDerivWithin_univ, dirDerivWithin_const]

/-! ## Affine copies -/

/-- Smooth step with start `a` and width `d`. -/
def cramp (a d t : 𝓡) : 𝓡 := cstep ((t - a) / d)

namespace cramp
variable {a d t : 𝓡}

theorem left (h : 0 < d) (ht : t ≤ a) : cramp a d t = 0 :=
  cstep_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) h.le)

theorem right (h : 0 < d) (ht : a + d ≤ t) : cramp a d t = 1 :=
  cstep_one_of_one_le ((one_le_div₀ h).mpr (le_sub_iff_add_le'.mpr ht))

theorem monotone (h : 0 ≤ d) : Monotone (cramp a d) :=
  fun _ _ hxy => monotone_cstep (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) h)

theorem reg (a d) : Regular (cramp a d) := by
  unfold cramp
  simp only [div_eq_mul_inv]
  exact regular_cstep.after ((RegularOn.id.sub (.const _)).mul (.const _))

theorem jetNorm_rel {r : ℝ} (hr : r ≤ ‖d‖) :
    JetBound {v | ‖v‖ ≤ r} (cramp a d) t ‖cramp a d t‖ := by
  rw [show cramp a d = fun x => cstep (-(d⁻¹ * a) + d⁻¹ * x) from funext fun _ =>
    congrArg cstep (by ring)]
  refine (cjet_cstep_rel _).comp_affine_one _ _ (fun v hv => ?_)
  rw [Set.mem_ofPred, norm_mul, norm_inv]
  exact (mul_le_mul_of_nonneg_left (le_trans hv hr) (by positivity)).trans inv_mul_le_one

theorem jetNorm {r : ℝ} (hr : r ≤ ‖d‖) :
    JetBound {v | ‖v‖ ≤ r} (cramp a d) t 1 :=
  (jetNorm_rel hr).mono (cjet_cstep _).norm

def raw (a d t : ℝ) : ℝ := Real.smoothTransition ((t - a) / d)

theorem sm {A D} (ha : Represents A a) (hd : Represents D d) (h : d ≠ 0) :
    SMRep (fun i => raw (A i) (D i)) (cramp a d) := by
  unfold cramp raw
  simp only [div_eq_mul_inv]
  exact sm_cstep.comp ((SMRepOn.id.sub (.const ha)).mul (.const (hd.inv h)))
    (Set.mapsTo_univ _ _)

omit [Scale]
variable {a d t : ℝ}

theorem raw_left_of_nonneg (h : 0 ≤ d) (ht : t ≤ a) : raw a d t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) h)

theorem raw_left (h : 0 < d) (ht : t ≤ a) : raw a d t = 0 :=
  raw_left_of_nonneg h.le ht

theorem raw_right (h : 0 < d) (ht : a + d ≤ t) : raw a d t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div₀ h).mpr (le_sub_iff_add_le'.mpr ht))

theorem raw_smooth (a d) : ContDiff ℝ ∞ (raw a d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)

end cramp
end AsymptoticField

end

end OAI.Analysis
