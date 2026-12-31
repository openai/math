module

public import OAI.MeasureTheory.Langlands.AddsTo
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integration in two steps

For occupation densities of a nested family we want to integrate over the
base, then over layers, without proving joint measurability or choosing
representatives. In the centered case it suffices to test masks.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace OAI.MeasureTheory.Langlands

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

structure IterAdds (μ : Measure α) (ν : Measure β) (f : α → β → ℝ) (x : ℝ) : Prop where
  inner (t) : Integrable (f t) ν
  outer : AddsTo μ (fun t => ∫ z, f t z ∂ν) x

namespace IterAdds

variable {f g : α → β → ℝ} {x y : ℝ}

theorem of_addsTo {v : α → ℝ} (hv : AddsTo μ v x) (hf : ∀ t, AddsTo ν (f t) (v t)) :
    IterAdds μ ν f x :=
  ⟨fun t => (hf t).integrable, hv.congr fun t => (hf t).eq.symm⟩

theorem congr (h : IterAdds μ ν f x) (e : ∀ t, f t =ᵐ[ν] g t) : IterAdds μ ν g x :=
  of_addsTo h.outer fun t => (AddsTo.of_integrable (h.inner t)).congr_ae (e t)

theorem zero : IterAdds μ ν (fun _ _ => 0) 0 :=
  of_addsTo (.zero μ) fun _ => .zero _

theorem byRow (h : IterAdds μ ν f x) (t) : AddsTo ν (f t) (∫ z, f t z ∂ν) :=
  AddsTo.of_integrable (h.inner t)

theorem add (h : IterAdds μ ν f x) (k : IterAdds μ ν g y) :
    IterAdds μ ν (fun t z => f t z + g t z) (x + y) :=
  of_addsTo (h.outer.add k.outer) fun t => (h.byRow t).add (k.byRow t)

theorem sub (h : IterAdds μ ν f x) (k : IterAdds μ ν g y) :
    IterAdds μ ν (fun t z => f t z - g t z) (x - y) :=
  of_addsTo (h.outer.sub k.outer) fun t => (h.byRow t).sub (k.byRow t)

theorem const_mul (h : IterAdds μ ν f x) (c : ℝ) :
    IterAdds μ ν (fun t z => c * f t z) (c * x) :=
  of_addsTo (h.outer.const_mul c) fun t => (h.byRow t).const_mul c

theorem mono (h : IterAdds μ ν f x) (k : IterAdds μ ν g y) (le : ∀ t, f t ≤ᵐ[ν] g t) :
    x ≤ y :=
  h.outer.mono k.outer fun t => (h.byRow t).mono_ae (k.byRow t) (le t)

private theorem dct {v : ℕ → α → ℝ} {u b : α → ℝ}
    (iv : ∀ n, Integrable (v n) μ) (ib : Integrable b μ)
    (hb : ∀ n, ∀ᵐ t ∂μ, ‖v n t‖ ≤ b t)
    (hu : ∀ᵐ t ∂μ, Tendsto (v · t) atTop (𝓝 (u t))) :
    Integrable u μ ∧ Tendsto (fun n => ∫ t, v n t ∂μ) atTop (𝓝 (∫ t, u t ∂μ)) := by
  have mv := fun n => (iv n).aestronglyMeasurable
  refine ⟨ib.mono' ?_ ?_, tendsto_integral_of_dominated_convergence b mv ib hb hu⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop mv hu
  · filter_upwards [ae_all_iff.mpr hb, hu] with t ht hl
    exact le_of_tendsto' hl.norm ht

theorem of_limit {v : ℕ → α → β → ℝ} {r : ℕ → ℝ}
    (hv : ∀ n, IterAdds μ ν (v n) (r n)) (hx : Tendsto r atTop (𝓝 x))
    (hg : IterAdds μ ν g y)
    (hb : ∀ n t, ∀ᵐ z ∂ν, ‖v n t z‖ ≤ g t z)
    (hf : ∀ t, ∀ᵐ z ∂ν, Tendsto (v · t z) atTop (𝓝 (f t z))) :
    IterAdds μ ν f x := by
  have ih := fun t =>
    dct (fun n => (hv n).inner t) (hg.inner t) (hb · t) (hf t)
  refine ⟨fun t => (ih t).1, ?_⟩
  obtain ⟨hi, hl⟩ := dct (fun n => (hv n).outer.integrable) hg.outer.integrable
    (fun n => Eventually.of_forall fun t => norm_integral_le_of_norm_le (hg.inner t) (hb n t))
    (Eventually.of_forall fun t => (ih t).2)
  exact ⟨hi, tendsto_nhds_unique (hl.congr fun n => (hv n).outer.eq) hx⟩

theorem weight (hm : ∀ s, MeasurableSet s → IterAdds μ ν (fun t => s.indicator (f t)) 0)
    {w : β → ℝ} (mw : Measurable w)
    (hg : IterAdds μ ν g y) (hb : ∀ t, ∀ᵐ z ∂ν, ‖w z‖ * ‖f t z‖ ≤ g t z) :
    IterAdds μ ν (fun t z => w z * f t z) 0 := by
  have aux (a : SimpleFunc β ℝ) : IterAdds μ ν (fun t z => a z * f t z) 0 := by
    induction a using SimpleFunc.induction with
    | @const c s hs =>
      have h := (hm s hs).const_mul c
      rw [mul_zero] at h
      refine h.congr fun t => Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ s <;> simp [hz]
    | add _ h k =>
      simpa [add_mul] using h.add k
  refine of_limit (fun n => aux (SimpleFunc.approxOn _ mw Set.univ 0 trivial n))
    tendsto_const_nhds (hg.add hg) ?_ ?_
  · intro n t
    filter_upwards [hb t] with z hz
    rw [norm_mul]
    apply le_trans _ (add_le_add hz hz)
    rw [← add_mul]
    gcongr
    exact SimpleFunc.norm_approxOn_zero_le ..
  · exact fun t => Eventually.of_forall fun z =>
      (SimpleFunc.tendsto_approxOn mw _ (by simp)).mul tendsto_const_nhds

theorem norm_of_sign (h : IterAdds μ ν f x)
    (hs : ∀ t, 0 ≤ᵐ[ν] f t ∨ f t ≤ᵐ[ν] 0) :
    IterAdds μ ν (fun t z => ‖f t z‖) (∫ t, ‖∫ z, f t z ∂ν‖ ∂μ) := by
  apply of_addsTo (AddsTo.of_integrable h.outer.integrable.norm)
  intro t
  rcases hs t with hn|hn
  · rw [Real.norm_of_nonneg (integral_nonneg_of_ae hn)]
    exact (h.byRow t).congr_ae (hn.mono fun z hz => (Real.norm_of_nonneg hz).symm)
  · rw [Real.norm_eq_abs, abs_of_nonpos (integral_nonpos_of_ae hn)]
    exact (h.byRow t).neg.congr_ae (hn.mono fun z hz => by
      change -f t z = ‖f t z‖
      rw [Real.norm_eq_abs, abs_of_nonpos hz])

end IterAdds

end OAI.MeasureTheory.Langlands
