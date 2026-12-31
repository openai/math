module

public import OAI.Analysis.AsymptoticField.ElemBasic
public import OAI.Analysis.AsymptoticField.Regular
public import OAI.Analysis.AsymptoticField.Point
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Colombeau elementary regularity
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology FastCol

variable [Scale] {a b : 𝓡} {r : ℝ}

private lemma slope_between (ha : ExpOK a) (hb : ExpOK b) (hne : b ≠ a) :
    slope cexp a b ∈ uIcc (cexp a) (cexp b) := by
  wlog h : a < b
  · rw [slope_comm, uIcc_comm]
    exact this hb ha hne.symm (lt_of_le_of_ne (le_of_not_gt h) hne)
  have hd := sub_pos.mpr h
  rw [uIcc_of_le (cexp_le_cexp hb h.le), mem_Icc, slope_def_field,
    le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · simpa only [mul_add, mul_one, ← le_sub_iff_add_le] using cexp_tangent ha hb
  · linarith only [cexp_tangent hb ha]

lemma hasDerivAt_cexp (ha : ExpOK a) : HasDerivAt cexp (cexp a) a := by
  have hm := isOpen_expOK.mem_nhds ha
  have ht : Tendsto cexp (𝓝[≠] a) (𝓝 (cexp a)) :=
    (niOn_cexp.continuousOn.continuousAt hm).continuousWithinAt
  have h : ∀ᶠ b in 𝓝[≠] a, slope cexp a b ∈ uIcc (cexp a) (cexp b) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hm, self_mem_nhdsWithin] with b hb hn
    exact slope_between ha hb hn
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (h.mono fun _ hb => hb.1)
    (h.mono fun _ hb => hb.2)
  · simpa using (tendsto_const_nhds (x := cexp a)).min ht
  · simpa using (tendsto_const_nhds (x := cexp a)).max ht

private lemma cexp_clog_neg (ha : a < 0) : -(cexp (clog a)) = a := by
  rw [← clog_abs a, cexp_clog (abs_pos.mpr ha.ne), abs_of_neg ha, neg_neg]

lemma hasDerivAt_clog (ha : a ≠ 0) : HasDerivAt clog a⁻¹ a := by
  have hc := niOn_clog.continuousOn.continuousAt (compl_singleton_mem_nhds ha)
  have hd := hasDerivAt_cexp (expOK_clog a)
  rcases ha.lt_or_gt with h|h
  · have hn := hd.neg
    rw [cexp_clog_neg h] at hn
    exact .of_local_left_inverse hc hn ha (by
      filter_upwards [gt_mem_nhds h] with y hy
      exact cexp_clog_neg hy)
  · rw [cexp_clog h] at hd
    exact .of_local_left_inverse hc hd ha (by
      filter_upwards [lt_mem_nhds h] with y hy
      exact cexp_clog hy)

lemma hasDerivAt_crpow (ha : a ≠ 0) (r : ℝ) :
    HasDerivAt (fun x => crpow x r) (crpow a r * (a⁻¹ * fixed r)) a := by
  have hd := (hasDerivAt_cexp (expOK_clog_mul a r)).comp_of_eq _
    ((hasDerivAt_clog ha).mul_const (fixed r)) rfl
  rw [crpow_def ha]
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [compl_singleton_mem_nhds ha] with y hy
    exact crpow_def hy r)

lemma hasDerivAt_csqrt (ha : 0 < a) : HasDerivAt csqrt (2 * csqrt a)⁻¹ a := by
  have hc : ContinuousAt csqrt a := ni_csqrt.continuousOn.continuousAt univ_mem
  have hd : HasDerivAt (fun x => x*x) (2 * csqrt a) (csqrt a) := by
    simpa [two_mul] using (hasDerivAt_id' (csqrt a)).fun_mul (hasDerivAt_id' _)
  exact .of_local_left_inverse hc hd
    (mul_ne_zero two_ne_zero (csqrt_pos.mpr ha).ne') (by
      filter_upwards [lt_mem_nhds ha] with y hy
      exact (sq _).symm.trans (sq_csqrt (show 0 < y from hy).le))

lemma cds_cexp {S : Set 𝓡} (hs : S ∈ 𝓝 a) (ha : ExpOK a) (vs : List 𝓡) :
    cds S vs cexp a = vs.prod * cexp a := by
  induction vs generalizing a with
  | nil => simp [cds]
  | cons v vs ih =>
    have hd : HasDerivAt (cds S vs cexp) (vs.prod * cexp a) a := by
      apply ((hasDerivAt_cexp ha).const_mul _).congr_of_eventuallyEq
      filter_upwards [eventually_eventually_nhds.mpr hs, isOpen_expOK.mem_nhds ha] with y hy hy'
      exact ih hy hy'
    rw [cds, dirDerivWithin, fderivWithin_of_mem_nhds hs, hd.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, List.prod_cons, mul_assoc]

lemma regularOn_cexp : RegularOn cexp {x : 𝓡 | ExpOK x} :=
  niOn_cexp.regularOn_ode (v := fun p => p.2) RegularOn.id.snd
    (fun _ ha => (hasDerivAt_cexp ha).hasDerivWithinAt)

lemma regularOn_clog : RegularOn clog ({0}ᶜ : Set 𝓡) :=
  niOn_clog.regularOn_ode (v := fun p => p.1⁻¹) (RegularOn.id.fst.inv (fun _ hp => hp.1))
    (fun _ ha => (hasDerivAt_clog ha).hasDerivWithinAt)

lemma regularOn_crpow (r : ℝ) : RegularOn (fun a => crpow a r) ({0}ᶜ : Set 𝓡) :=
  (regularOn_cexp.comp (regularOn_clog.mul (RegularOn.const (fixed r)))
    (fun _ _ => expOK_clog_mul ..)).congr (fun _ ha => crpow_def ha r)

lemma regularOn_csqrt : RegularOn csqrt (Ioi 0) :=
  ((regularOn_crpow (1/2)).mono (show Ioi 0 ⊆ ({0}ᶜ : Set 𝓡)
    from fun _ ha => (mem_Ioi.mp ha).ne')).congr
      (fun _ ha => (crpow_one_div_two (mem_Ioi.mp ha).le).symm)

lemma regularAt_cexp (ha : ExpOK a) : RegularAt cexp a :=
  regularOn_cexp.regAt (isOpen_expOK.mem_nhds ha)

lemma regularAt_clog (ha : a ≠ 0) : RegularAt clog a :=
  regularOn_clog.regAt (compl_singleton_mem_nhds ha)

lemma regularAt_crpow (ha : a ≠ 0) (r : ℝ) : RegularAt (fun x => crpow x r) a :=
  (regularOn_crpow r).regAt (compl_singleton_mem_nhds ha)

lemma regularAt_csqrt (ha : 0 < a) : RegularAt csqrt a :=
  regularOn_csqrt.regAt (lt_mem_nhds ha)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X} {f : X → 𝓡}

@[fun_prop] lemma NearlyInternalOn.cexp (hf : NearlyInternalOn f S) (h : ∀ x ∈ S, ExpOK (f x)) :
    NearlyInternalOn (fun x => cexp (f x)) S :=
  niOn_cexp.comp hf (fun _ hx => h _ hx)

@[fun_prop] lemma NearlyInternalOn.clog (hf : NearlyInternalOn f S) (h : ∀ x ∈ S, f x ≠ 0) :
    NearlyInternalOn (fun x => clog (f x)) S :=
  niOn_clog.comp hf (fun _ hx => h _ hx)

@[fun_prop] lemma NearlyInternalOn.csqrt (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => csqrt (f x)) S :=
  ni_csqrt.after hf

@[fun_prop] lemma NearlyInternalOn.crpow (hf : NearlyInternalOn f S) (h : ∀ x ∈ S, f x ≠ 0) (r : ℝ) :
    NearlyInternalOn (fun x => crpow (f x) r) S :=
  (niOn_crpow r).comp hf (fun _ hx => h _ hx)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {x : X}

@[fun_prop] lemma RegularOn.cexp (hf : RegularOn f S) (h : ∀ x ∈ S, ExpOK (f x)) :
    RegularOn (fun x => cexp (f x)) S :=
  regularOn_cexp.comp hf (fun _ hx => h _ hx)

@[fun_prop] lemma RegularOn.clog (hf : RegularOn f S) (h : ∀ x ∈ S, f x ≠ 0) :
    RegularOn (fun x => clog (f x)) S :=
  regularOn_clog.comp hf (fun _ hx => h _ hx)

@[fun_prop] lemma RegularOn.csqrt (hf : RegularOn f S) (h : ∀ x ∈ S, 0 < f x) :
    RegularOn (fun x => csqrt (f x)) S :=
  regularOn_csqrt.comp hf (fun _ hx => h _ hx)

@[fun_prop] lemma RegularOn.crpow (hf : RegularOn f S) (h : ∀ x ∈ S, f x ≠ 0) (r : ℝ) :
    RegularOn (fun x => crpow (f x) r) S :=
  (regularOn_crpow r).comp hf (fun _ hx => h _ hx)

@[fun_prop] lemma RegularAt.cexp (hf : RegularAt f x) (h : ExpOK (f x)) :
    RegularAt (fun x => cexp (f x)) x :=
  (regularAt_cexp h).comp hf

@[fun_prop] lemma RegularAt.clog (hf : RegularAt f x) (h : f x ≠ 0) :
    RegularAt (fun x => clog (f x)) x :=
  (regularAt_clog h).comp hf

@[fun_prop] lemma RegularAt.csqrt (hf : RegularAt f x) (h : 0 < f x) :
    RegularAt (fun x => csqrt (f x)) x :=
  (regularAt_csqrt h).comp hf

@[fun_prop] lemma RegularAt.crpow (hf : RegularAt f x) (h : f x ≠ 0) (r : ℝ) :
    RegularAt (fun x => crpow (f x) r) x :=
  (regularAt_crpow h r).comp hf

end AsymptoticField

end

end OAI.Analysis
