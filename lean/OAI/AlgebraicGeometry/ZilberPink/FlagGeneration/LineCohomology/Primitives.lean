module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PositivityCriterion
import OAI.NumberTheory.Transcendence.Curves.Integrals.Basic

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Primitives through a coordinate

On a descent surface. In particular a simply connected cover yields primitives.
Adapts and applies release library: WordDeriv.primitive,
Curves.exists_primitive, also cf. Geo.RET.Trace.holIsoAt_induced.
-/
open OAI.NumberTheory.Transcendence
open Set Topology Filter
open FiberVariation

variable {Y : Type} [TopologicalSpace Y] {z : Y → ℂ}

section
open Curves Analytic

private lemma prim_one [SimplyConnectedSpace Y] (h : IsLocalHomeomorph z)
    (g : Y → ℂ) (hg : ∀ {y t}, Branch z y t → DifferentiableAt ℂ (g ∘ y) t) :
    ∃ f : Y → ℂ, ∀ {y t}, Branch z y t → HasDerivAt (f ∘ y) (g (y t)) t := by
  let := Plots.induced z
  have hz : ∀ x, HolAt z x := fun _ => regAt_induced _ h.continuous
  have cert : ∀ x : Y, ∃ e : Chart Y ℂ, x ∈ e.source ∧ z = e := by
    intro x
    obtain ⟨e,xe,eq⟩ := h x
    refine ⟨⟨e, ?_, ?_⟩, xe,eq⟩
    · rw [← eq]; exact fun _ _ => hz _
    · intro t ht
      refine regAt_induced_of_comp z
        ((e.open_target.eventually_mem ht).mono fun _ hw => e.symm.continuousAt hw)
        (regAt_id.congr ?_)
      rw [eq]; exact EventuallyEq.symm (e.eventually_right_inverse ht)
  have : IsAnalyticCurve Y := ⟨fun x => by obtain ⟨e,a,-⟩ := cert x; exact ⟨e,a⟩⟩
  have a (x) : HolAt g x := by
    obtain ⟨e,hx,b⟩ := cert x
    rw [← e.left_inv hx, ← e.symm.regAt_comp_iff le_rfl (e.map_source hx), holAt_iff]
    have d : DifferentiableOn ℂ (g ∘ e.symm) e.target := by
      intro t ht
      refine (hg ⟨e.symm.continuousAt ht, ?_⟩).differentiableWithinAt
      exact (e.open_target.eventually_mem ht).mono fun u hu =>
        (congrFun b (e.symm u)).trans (e.right_inv hu)
    exact d.analyticOnNhd e.open_target _ (e.map_source hx)
  obtain ⟨f,hf,df⟩ := exists_primitive (Classical.ofNonempty : Y)
    (OneForm.mul _ a (OneForm.d z hz)) (by
      intro γ; rw [Subsingleton.elim γ (.refl _)]; simp)
  refine ⟨f, ?_⟩
  intro y t e
  have k : HolAt y t := by
    obtain ⟨c,hc,b⟩ := cert (y t)
    have ev : id =ᶠ[𝓝 t] c ∘ y :=
      e.2.symm.trans (Eventually.of_forall fun _ => congrFun b _)
    have m : HolAt (c ∘ y) t := regAt_id.congr ev
    exact ((show HolAt c.symm ((c ∘ y) t) from c.symm_regAt (c.map_source hc)).comp m).congr
      ((e.1.eventually (c.open_source.eventually_mem hc)).mono fun _ hu => c.left_inv hu)
  refine ((hf _).comp k).analyticAt.differentiableAt.hasDerivAt.congr_deriv ?_
  rw [← OneForm.d_eval f hf k, df, OneForm.mul_eval, OneForm.d_eval _ _ k, e.2.deriv_eq,
    deriv_id, mul_one]
end

lemma existsPrimitive [SimplyConnectedSpace Y] {n : Type} [Fintype n]
    (h : IsLocalHomeomorph z)
    {g : Y → n → ℂ} (hg : ∀ {y t}, Branch z y t → DifferentiableAt ℂ (g ∘ y) t)
    (x : Y) (c : n → ℂ) :
    ∃ f, (∀ {y t}, Branch z y t → HasDerivAt (f ∘ y) (g (y t)) t) ∧ f x = c := by
  choose f hf using fun i => prim_one h (fun x => g x i)
    (fun e => differentiableAt_pi.mp (hg e) i)
  refine ⟨fun y i => f i y - f i x + c i, fun e =>
    hasDerivAt_pi.mpr fun i => ((hf i e).sub_const _).add_const _, funext fun i => ?_⟩
  simp

lemma existsPrimitive_const [PreconnectedSpace Y] {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
    (h : IsLocalHomeomorph z) {f : Y → R}
    (d : ∀ {y t}, Branch z y t → HasDerivAt (f ∘ y) 0 t) (x y : Y) :
    f x = f y := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace ?_ x y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro w
  obtain ⟨e,hw,rfl⟩ := h w
  obtain ⟨r,hr,u⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hw)
  have a t (ht : t ∈ Metric.ball (e w) r) : HasDerivAt (f ∘ e.symm) 0 t :=
    d ⟨e.symm.continuousAt (u ht), e.eventually_right_inverse (u ht)⟩
  filter_upwards [e.open_source.eventually_mem hw,
    e.continuousAt hw (Metric.ball_mem_nhds _ hr)] with v hv hm
  rw [← e.left_inv hw, ← e.left_inv hv]
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ..).isPreconnected
    (fun _ ht => (a _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (a _ ht).deriv) hm (Metric.mem_ball_self hr)
