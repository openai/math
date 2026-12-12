module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.ComputableInstances
public import OAI.NumberTheory.Transcendence.Eff.MatrixESA
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDeriv
public import OAI.NumberTheory.Transcendence.Geo.An.IFT

/-!
# Ambient lenses

On an analytic neighborhood retract U, projecting along
a linear space back to U gives a local analytic map. If U
is semialgebraic we can describe such lenses semialgebraically.
We don't need to make an effective choice: later we impose
constraints for *all* lenses, checking differentiability on balls.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Filter Topology Matrix Metric

variable {i : Type} [Fintype i]
abbrev Optic (i : Type) := (i → ℂ) × ℝ × Matrix i i ℂ

variable (U : Set (i → ℂ))

def hits (c : Optic i) (y z : i → ℂ) : Prop :=
  z ∈ U ∧ dist z c.1 < c.2.1 ∧ c.2.2 *ᵥ z = c.2.2 *ᵥ y

def focus (c : Optic i) (y : i → ℂ) :=
  if h : ∃! z, hits U c y z then h.exists.choose else 0

lemma focus_graph (c : Optic i) (y z : i → ℂ) :
    focus U c y = z ↔ if ∃! z, hits U c y z then hits U c y z else 0 = z := by
  unfold focus
  split_ifs with h
  · exact ⟨by rintro rfl; exact h.exists.choose_spec, h.unique h.exists.choose_spec⟩
  · rfl

lemma can_focus [ERep i] [Easy i] (s : Can (esa (fun x => x ∈ U))) :
    Can (esa (fun p : Optic i × _ => focus U p.1 p.2)) := by
  eff_apply esa.of_graph
  · esa_eff
  have graph (c : Optic i) (y z : i → ℂ) :
      focus U c y = z ↔ ((∃! x, hits U c y x) ∧ hits U c y z) ∨
        (¬ (∃! x, hits U c y x) ∧ 0 = z) := by
    rw [focus_graph]
    by_cases h : ∃! x, hits U c y x <;> simp [h]
  simp only [graph, ExistsUnique, hits]
  esa_eff

def Retracts (x : i → ℂ) (r : (i → ℂ) → (i → ℂ)) : Prop :=
  AnalyticAt ℂ r x ∧ ∀ᶠ y in 𝓝 x, r y ∈ U ∧ (y ∈ U → r y = y)

open OAI.NumberTheory.Transcendence.Analytic in
lemma exists_focus (x) (hx : x ∈ U)
    (r) (hr : Retracts U x r) :
    ∃ c, Retracts U x (focus U c) := by
  obtain ⟨a,h⟩ := hr
  have rx : r x = x := h.self_of_nhds.2 hx
  have t : Tendsto r (𝓝 x) (𝓝 x) := by simpa only [ContinuousAt,rx] using a.continuousAt
  let L := fderiv ℂ r x
  have d : HasFDerivAt r L x := a.differentiableAt.hasFDerivAt
  have idem : r ∘ r =ᶠ[𝓝 x] r := by
    filter_upwards [h,t.eventually h] with y h₁ h₂
    exact h₂.2 h₁.1
  have lp (y) : L (L y) = L y :=
    DFunLike.congr_fun ((HasFDerivAt.comp x (by rwa [rx] : HasFDerivAt r L (r x)) d).unique
      (d.congr_of_eventuallyEq idem)) y
  let f y := y - r y - L (y - r y) + L (r y)
  have af : AnalyticAt ℂ f x := ((analyticAt_id.sub a).sub
    ((L.analyticAt _).comp (analyticAt_id.sub a))).add ((L.analyticAt _).comp a)
  have df (y) : fderiv ℂ f x y = y := by
    have m := (hasFDerivAt_id x).sub d
    erw [((m.sub (L.hasFDerivAt.comp x m)).add (L.hasFDerivAt.comp x d)).fderiv]
    simp [lp]
  obtain ⟨-,g,hg,left,right⟩ := HolIsoAt.of_fderiv_bijective (holAt_of_analyticAt af)
    (by rw [show ⇑(fderiv ℂ f x) = id from funext df]; exact Function.bijective_id)
  have fx : f x = L x := by simp [f, rx]
  rw [fx] at hg right
  have gx : g (L x) = x := by rw [←fx]; exact left.self_of_nhds
  have ag := hg.analyticAt.comp (L.analyticAt _)
  have m : ∀ᶠ y in 𝓝 x, y ∈ U → g (L y) = y := by
    filter_upwards [h,left] with y u b v
    have : f y = L y := by simp [f,u.2 v]
    rw [← this]; exact b
  obtain ⟨s,sp,hs⟩ := Metric.eventually_nhds_iff.mp m
  let c : Optic i := (x, s, LinearMap.toMatrix' L.toLinearMap)
  have lm (z) : c.2.2 *ᵥ z = L z := LinearMap.toMatrix'_mulVec _ _
  let q y := r (g (L y))
  have aq : AnalyticAt ℂ q x := a.comp_of_eq ag gx
  have qx : q x = x := by simp only [q,gx,rx]
  have ln (z) : L (f z) = L (r z) := by unfold f; rw [map_add,map_sub,lp,lp,sub_self,zero_add]
  have e : ∀ᶠ y in 𝓝 x, hits U c y (q y) := by
    filter_upwards [ag.continuousAt.eventually (show _ from gx.symm ▸ h),
      aq.continuousAt.eventually (ball_mem_nhds (q x) sp),
      L.continuous.continuousAt.eventually right] with y hy hy₂ hy₃
    rw [qx] at hy₂
    refine ⟨hy.1,hy₂,?_⟩
    rw [lm,lm]
    unfold q
    rw [← ln, show f (g (L y)) = L y from hy₃, lp]
  have u {y z} (a : hits U c y z) : g (L y) = z := by
    have v := a.2.2
    rw [lm,lm] at v
    exact v ▸ hs a.2.1 a.1
  have n : q =ᶠ[𝓝 x] focus U c := by
    filter_upwards [e] with y b
    symm
    rw [focus_graph, ite_eq_left (show ∃! z, hits U c y z from
      ⟨_,b,fun _ v => (u v).symm.trans (u b)⟩)]
    exact b
  refine ⟨_, aq.congr n, ?_⟩
  filter_upwards [e,n,m] with y b e a
  rw [← e]
  exact ⟨b.1, fun v => (u b).symm.trans (a v)⟩

end OAI.AlgebraicGeometry.ZilberPink.Listing
