module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Basic
public import OAI.NumberTheory.BSD.C11.F.Resolve.Localize
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

public section

open MeasureTheory Filter Set OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {α : Type*} [MeasurableSpace α]

section

variable {μ ν : Measure α} [IsFiniteMeasure ν]

lemma EventAdditive.improve {d : Set α → ℝ} (hd : EventAdditive d)
    (hm : μ ≤ ν) {g : α → ℝ} (hi : Integrable g ν)
    {φ : ℝ → ℝ} (hp : Integrable (fun a => φ (g a)) μ)
    (hl : ∀ x y, φ y - φ x ≤ |x - y|)
    (hb : ∀ s, MeasurableSet s → ∀ r,
      d s ≤ φ r * μ.real s + ∫ a in s, |g a - r| ∂ν)
    {s : Set α} (hs : MeasurableSet s) :
    d s ≤ ∫ a in s, φ (g a) ∂μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hm
  refine hd.localize_le (.setIntegral hp) 2 hi ?_ hs
  intro s hs r
  have hcost := (hi.sub' (integrable_const r)).abs
  have h : (∫ a in s, φ r - φ (g a) ∂μ) ≤ ∫ a in s, |g a - r| ∂ν :=
    (integral_mono ((integrable_const (φ r)).sub hp.integrableOn)
      (hcost.mono_measure hm).integrableOn (fun a => hl _ _)).trans
      (integral_mono_measure (Measure.restrict_mono_measure hm _)
        (.of_forall fun _ => abs_nonneg _) hcost.integrableOn)
  rw [integral_sub (integrable_const _) hp.integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm] at h
  linarith only [h, hb s hs r]

end

namespace Degree

variable {L : Type*} [RankLat L]

/-- One-sided upper score estimates. -/
structure UpperScore (D : Degree L) (x : Label L α) (g : α → ℝ) : Prop where
  integrable : Integrable g x.mass
  d_le {s : Set α} (hs : MeasurableSet s) : D.d (x.ev s) ≤ ∫ a in s, g a ∂x.mass
  call_le (t : ℝ) : D.call t ≤ ∫ a, max (g a - t) 0 ∂x.mass

/-- One-sided lower score estimates on event degrees. -/
structure LowerScore (D : Degree L) (x : Label L α) (g : α → ℝ) : Prop where
  integrable : Integrable g x.mass
  le_d {s : Set α} (hs : MeasurableSet s) : (∫ a in s, g a ∂x.mass) ≤ D.d (x.ev s)

variable {D : Degree L} {x : Label L α} {f g : α → ℝ}

lemma resolved_of_sandwich (hs : x.All D.Splits)
    (h : D.UpperScore x g) (k : D.LowerScore x g) : D.Resolved x g :=
  EventDensity.resolved
    ⟨h.integrable, reg_ev hs, fun ht => le_antisymm (h.d_le ht) (k.le_d ht)⟩ h.call_le

lemma LowerScore.mono (h : D.LowerScore x g)
    (hi : Integrable f x.mass) (hle : f ≤ᵐ[x.mass] g) : D.LowerScore x f :=
  ⟨hi, fun hs => (integral_mono_ae hi.integrableOn h.integrable.integrableOn
    (ae_restrict_of_ae hle)).trans (h.le_d hs)⟩

lemma UpperScore.mono (h : D.UpperScore x f)
    (hi : Integrable g x.mass) (hle : f ≤ᵐ[x.mass] g) : D.UpperScore x g where
  integrable := hi
  d_le hs := (h.d_le hs).trans (integral_mono_ae h.integrable.integrableOn hi.integrableOn
    (ae_restrict_of_ae hle))
  call_le t := by
    refine (h.call_le t).trans (integral_mono_ae
      (integrableCall h.integrable t) (integrableCall hi t) ?_)
    filter_upwards [hle] with a ha
    exact max_le_max (sub_le_sub_right ha _) le_rfl

section comparisons

variable {ν : Measure α} [IsFiniteMeasure ν]

lemma upperScore_of_crude (hs : x.All D.Splits)
    (hi : Integrable g ν) (hm : x.mass ≤ ν)
    (h : ∀ s, MeasurableSet s → ∀ r,
      D.callOn (x.ev s) r ≤ ∫ a in s, |g a - r| ∂ν) :
    D.UpperScore x g := by
  have hj := hi.mono_measure hm
  refine ⟨hj, ?_, ?_⟩
  · intro s hs'
    refine (eventAdditive_d hs).improve (φ := id) hm hi hj ?_ ?_ hs'
    · intro a b
      simpa only [id, neg_sub] using neg_le_abs (a-b)
    · intro s hs' r
      rw [← sub_le_iff_le_add', ← x.len_ev]
      exact (D.le_callOn (reg_ev hs s) le_rfl r).trans (h _ hs' _)
  · intro t
    rw [← D.callOn_top, ← x.ev_univ, ← setIntegral_univ]
    refine (eventAdditive_call hs t).improve (φ := fun r => max (r - t) 0)
      hm hi (integrableCall hj t) ?_ ?_ .univ
    · intro a b
      rw [sub_le_iff_le_add]
      exact max_le (by linarith only [neg_le_abs (a-b), le_max_left (a-t) 0])
        (add_nonneg (abs_nonneg _) (le_max_right ..))
    · intro s hs' r
      rw [← x.len_ev]
      apply D.callOn_le
      intro u hu hus
      have he : D.d u - t * len u = (r-t) * len u + (D.d u - r * len u) := by ring
      exact he.trans_le (add_le_add
        (mul_le_mul (le_max_left ..) (len_mono hus) (len_nonneg _) (le_max_right ..))
        ((D.le_callOn hu hus r).trans (h _ hs' _)))

lemma lowerScore_of_crude (hs : x.All D.Splits)
    (hi : Integrable g ν) (hm : x.mass ≤ ν)
    (h : ∀ s, MeasurableSet s → ∀ r,
      -D.d (x.ev s) ≤ -r * len (x.ev s) + ∫ a in s, |g a - r| ∂ν) :
    D.LowerScore x g := by
  have hj := hi.mono_measure hm
  refine ⟨hj, ?_⟩
  intro s hs'
  rw [← neg_le_neg_iff, ← integral_neg]
  refine (eventAdditive_d hs).neg.improve (φ := (- ·)) hm hi hj.neg ?_ ?_ hs'
  · intro a b
    simpa only [neg_sub_neg] using le_abs_self (a-b)
  · simpa only [x.len_ev] using h

variable {L' : Type*} [RankLat L'] {E : Degree L'} {y : Label L' α}

/-- Upper estimates by inclusion. -/
lemma Resolved.upper (h : E.Resolved y g)
    (hs : x.All D.Splits)
    (i : L → L') (him : Monotone i) (hil : ∀ u, len (i u) = len u)
    (hr : ∀ u, D.reg u → E.reg (i u))
    (hd : ∀ u, D.reg u → E.d (i u) = D.d u)
    (he : ∀ s, MeasurableSet s → i (x.ev s) ≤ y.ev s) :
    D.UpperScore x g := by
  have hm : x.mass ≤ y.mass := Measure.le_iff.mpr fun s hs => by
    rw [← x.ofReal_len_ev, ← hil, ← y.ofReal_len_ev]
    exact ENNReal.ofReal_le_ofReal (len_mono (he _ hs))
  refine upperScore_of_crude hs h.integrable hm fun s hs r =>
    D.callOn_le fun u hu hus => ?_
  rw [← hd _ hu, ← hil]
  refine (E.le_callOn (hr u hu) ((him hus).trans (he _ hs)) r).trans ?_
  rw [h.callOn]
  exact integral_mono (integrableCall h.integrable r).integrableOn
    (h.integrable.sub (integrable_const r)).abs.integrableOn
    (fun _ => max_le (le_abs_self _) (abs_nonneg _))

/-- Lower estimates by quotient, using its preimage map on cuts. -/
lemma Resolved.lower (h : E.Resolved y g)
    (hs : x.All D.Splits)
    (i : L → L')
    (hil : ∀ u, total L' - len (i u) = total L - len u)
    (hr : ∀ u, D.reg u → E.reg (i u))
    (hd : ∀ u, D.reg u → E.d ⊤ - E.d (i u) = D.d ⊤ - D.d u)
    (he : ∀ s, MeasurableSet s → y.ev s ≤ i (x.ev s)) :
    D.LowerScore x g := by
  have hl (s : Set α) : total L' - len (i (x.cell s).no) = len (x.ev s) := by
    rw [hil, ← (x.cell s).len_add, add_sub_cancel_right]; rfl
  have hle (s : Set α) (hs' : MeasurableSet s) :
      (y.cell s).no ≤ i (x.cell s).no := by
    rw [x.no_cell hs', y.no_cell hs']; exact he _ hs'.compl
  have hm : x.mass ≤ y.mass := Measure.le_iff.mpr fun s hs' => by
    rw [← x.ofReal_len_ev, ← y.ofReal_len_ev, ← hl, ← (y.cell s).len_add]
    exact ENNReal.ofReal_le_ofReal
      (sub_le_iff_le_add.mpr (add_le_add le_rfl (len_mono (hle s hs'))))
  refine lowerScore_of_crude hs h.integrable hm ?_
  intro s hs' r
  have hc : E.putOn (y.ev s) r ≤ ∫ a in s, |g a - r| ∂y.mass := by
    rw [h.putOn]
    refine integral_mono (integrablePut h.integrable r).integrableOn
      (h.integrable.sub' (integrable_const r)).abs.integrableOn (fun a => ?_)
    rw [abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)
  -- Test put by pulling back the complement, then intersecting.
  let u := i (x.cell s).no
  let v := y.ev s
  have hu : E.reg u := hr _ (hs s).no
  have hv : E.reg v := h.reg _
  have huv : u ⊔ v = ⊤ := by
    rw [sup_comm]
    exact top_unique ((y.cell s).sup_eq_top.symm.le.trans (sup_le_sup le_rfl (hle s hs')))
  have hvlen := len_val u v
  rw [huv, len_top] at hvlen
  have hvlen' : len v - len (u ⊓ v) = len (x.ev s) := by
    rw [← hl]
    change _ = _ - len u
    linarith only [hvlen]
  have hvd : -D.d (x.ev s) ≤ E.d (u ⊓ v) - E.d v := by
    have hs' := E.supermod hu hv
    rw [huv] at hs'
    have hud : E.d ⊤ - E.d u = D.d (x.ev s) := by
      unfold u; rw [hd _ (hs s).no, ← (hs s).d_add, add_sub_cancel_right]; rfl
    rw [← hud]
    linarith only [hs']
  have hk := (E.le_putOn (E.reg_inf hu hv) inf_le_right r).trans hc
  rw [hvlen'] at hk
  exact hvd.trans (by rw [neg_mul, neg_add_eq_sub]; exact le_sub_iff_add_le.mpr hk)

end comparisons

/-! ## Stability under parameter limits -/

section limits

variable {P V : Type*} [TopologicalSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {v : α → V} {T : P → V →ₗ[ℝ] ℝ}

private lemma continuous_score_call (hi : Integrable v x.mass)
    (hc : ∀ w, Continuous (fun p => T p w)) (t : ℝ) :
    Continuous (fun p => ∫ a, max (T p (v a) - t) 0 ∂x.mass) := by
  have ht : Continuous (fun p => (T p).toContinuousLinearMap) :=
    continuous_clm_apply.mpr hc
  suffices Continuous (fun l : V →L[ℝ] ℝ =>
      ∫ a, max (l (v a) - t) 0 ∂x.mass) from this.comp ht
  apply LipschitzWith.continuous (K := ⟨∫ a, ‖v a‖ ∂x.mass,
    integral_nonneg (fun _ => norm_nonneg _)⟩)
  refine lipschitzWith_iff_dist_le_mul.mpr fun l k => ?_
  rw [Real.dist_eq, dist_eq_norm, ← integral_sub
    (integrableCall (l.integrable_comp hi) t) (integrableCall (k.integrable_comp hi) t)]
  change _ ≤ (∫ a, ‖v a‖ ∂x.mass) * ‖l - k‖
  rw [mul_comm, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact (l - k).le_opNorm _

private lemma continuous_score_d (hi : Integrable v x.mass)
    (hc : ∀ w, Continuous (fun p => T p w)) (s : Set α) :
    Continuous (fun p => ∫ a in s, T p (v a) ∂x.mass) := by
  have := FiniteDimensional.complete ℝ V
  exact (hc _).congr fun p =>
    ((T p).toContinuousLinearMap.integral_comp_comm hi.integrableOn).symm

lemma isClosed_lowerScore {D : P → Degree L}
    (hd : ∀ u, Continuous (fun p => (D p).d u))
    (hi : Integrable v x.mass) (hc : ∀ w, Continuous (fun p => T p w)) :
    IsClosed {p | (D p).LowerScore x (fun a => T p (v a))} := by
  rw [← closure_subset_iff_isClosed]
  intro p hp
  refine ⟨(T p).toContinuousLinearMap.integrable_comp hi, ?_⟩
  intro s hs
  refine closure_minimal ?_
    (isClosed_le (continuous_score_d hi hc s) (hd (x.ev s))) hp
  exact fun q (hq : (D q).LowerScore _ _) => hq.le_d hs

lemma isClosed_upperScore {D : P → Degree L}
    (hr : ∀ p q, (D p).reg = (D q).reg)
    (hd : ∀ u, Continuous (fun p => (D p).d u))
    (hi : Integrable v x.mass) (hc : ∀ w, Continuous (fun p => T p w)) :
    IsClosed {p | (D p).UpperScore x (fun a => T p (v a))} := by
  rw [← closure_subset_iff_isClosed]
  intro p hp
  refine ⟨(T p).toContinuousLinearMap.integrable_comp hi, ?_, ?_⟩
  · intro s hs
    refine closure_minimal ?_
      (isClosed_le (hd (x.ev s)) (continuous_score_d hi hc s)) hp
    exact fun q (hq : (D q).UpperScore _ _) => hq.d_le hs
  · intro t
    apply (D p).call_le
    intro u hu
    refine closure_minimal ?_
      (isClosed_le ((hd u).sub (continuous_const (y := t * len u)))
        (continuous_score_call hi hc t)) hp
    intro q (hq : (D q).UpperScore _ _)
    exact ((D q).le_call (hr p q ▸ hu) t).trans (hq.call_le t)

end limits
end Degree
end OAI.NumberTheory.BSD
