module

public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# A semialgebraic implicit function

Choose a root strictly closer to the seed than every other root.
At a nonsingular solution with the correct seed, this selection
agrees locally with the analytic implicit function.
-/

public section
noncomputable section

namespace OAI.Analysis.Nash.ClosestRoot

open Filter Set Topology
open scoped ContDiff

variable {E Y Z : Type*}

section

variable [Dist Y] [Zero Z]

@[expose] def IsStrictNearestRoot (f : E × Y → Z) (a : E → Y) (x : E) (y : Y) : Prop :=
  f (x,y) = 0 ∧ ∀ z, f (x,z) = 0 → dist z (a x) ≤ dist y (a x) → z = y

open Classical in
/-- Choose the strict nearest root to `a x`, using the seed when no such root exists. -/
def nearestRoot (f : E × Y → Z) (a : E → Y) (x : E) : Y :=
  if h : ∃ y, IsStrictNearestRoot f a x y then h.choose else a x

variable {f : E × Y → Z} {a : E → Y} {x : E} {y : Y}

lemma nearestRoot_eq_of_isStrictNearestRoot (h : IsStrictNearestRoot f a x y) :
    nearestRoot f a x = y := by
  have w : ∃ y, IsStrictNearestRoot f a x y := ⟨y,h⟩
  rw [nearestRoot, dite_eq_left w]
  rcases le_total (dist w.choose (a x)) (dist y (a x)) with l | l
  · exact h.2 _ w.choose_spec.1 l
  exact (w.choose_spec.2 y h.1 l).symm

lemma nearestRoot_eq_iff :
    nearestRoot f a x = y ↔
      IsStrictNearestRoot f a x y ∨ ((¬ ∃ z, IsStrictNearestRoot f a x z) ∧ a x = y) := by
  constructor
  · rintro rfl
    rw [nearestRoot]
    split
    · exact .inl (Exists.choose_spec _)
    · exact .inr ⟨by assumption,rfl⟩
  · rintro (w | ⟨nw,e⟩)
    · exact nearestRoot_eq_of_isStrictNearestRoot w
    · rw [nearestRoot, dite_eq_right nw, e]

open OAI.NumberTheory.Transcendence.Geo

lemma nearestRoot_semialgebraic {k : Set ℝ} [SACoord E] [SACoord Y] [SACoord Z]
    [SAObject k Y] [SADist k Y]
    [SAObject k Z] [Add Z] [SAAdd k Z]
    (hf : SA k f) (ha : SA k a) :
    SA k (nearestRoot f a) := by
  rw [SA.graph_iff]
  simp only [nearestRoot_eq_iff, IsStrictNearestRoot]
  sadef

end

section

variable [TopologicalSpace E] [MetricSpace Y] [Zero Z]
  {f : E × Y → Z} {a g : E → Y} {x : E}

/-- A continuous implicit solution at the seed agrees locally with the nearest-root selection. -/
lemma eventuallyEq_nearestRoot (ha : ContinuousAt a x) (hg : ContinuousAt g x)
    (he : g x = a x)
    (h : ∀ᶠ p in 𝓝 (x, a x), f p = 0 ↔ g p.1 = p.2) :
    g =ᶠ[𝓝 x] nearestRoot f a := by
  rw [nhds_prod_eq] at h
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ht
  have d : ∀ᶠ w in 𝓝 x, dist (g w) (a w) + dist (a w) (a x) < r :=
    ((hg.dist ha).add (ha.dist continuousAt_const)).eventually
      (gt_mem_nhds (by simp [he,hr]))
  filter_upwards [hs, d] with w hw dw
  have cut (z : Y) (hz : dist z (a w) ≤ dist (g w) (a w)) : f (w,z) = 0 ↔ g w = z :=
    hst (a := (w,z)) ⟨hw, hb ((dist_triangle z (a w) (a x)).trans_lt
      ((add_le_add_left hz _).trans_lt dw))⟩
  exact (nearestRoot_eq_of_isStrictNearestRoot
    ⟨(cut (g w) le_rfl).mpr rfl, fun z e hz => ((cut z hz).mp e).symm⟩).symm

end

variable {𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    {x : E}

lemma analytic_implicit {f : E × Y → Z} {a : E → Y}
    (hf : AnalyticAt 𝕜 f (x,a x)) (ha : ContinuousAt a x)
    (he : f (x,a x) = 0)
    (hd : (fderiv 𝕜 (fun y => f (x,y)) (a x)).IsInvertible) :
    AnalyticAt 𝕜 (nearestRoot f a) x ∧ nearestRoot f a x = a x ∧
    (∀ᶠ t in 𝓝 x, f (t, nearestRoot f a t) = 0) ∧
    (∀ᶠ p in 𝓝 (x, a x), f p = 0 ↔ nearestRoot f a p.1 = p.2) := by
  change (fderiv 𝕜 (f ∘ Prod.mk x) (a x)).IsInvertible at hd
  rw [(hf.differentiableAt.hasFDerivAt.comp (a x)
    (hasFDerivAt_prodMk_right x _)).fderiv] at hd
  have hc := hf.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  have ag := (hc.contDiffAt_implicitFunction pn hd).analyticAt
  have eg := hc.implicitFunction_apply_self pn hd
  have h := hc.eventually_apply_eq_iff_implicitFunction pn hd
  simp only [he] at h
  have e := eventuallyEq_nearestRoot ha ag.continuousAt eg h
  refine ⟨ag.congr e, e.self_of_nhds.symm.trans eg, ?_, ?_⟩
  · filter_upwards [hc.eventually_apply_implicitFunction pn hd, e] with t ht et
    exact et ▸ ht.trans he
  · filter_upwards [h, continuousAt_fst.eventually e] with p hp ep
    exact ep ▸ hp

lemma analytic_implicit_scalar {f : E × 𝕜 → 𝕜} {a : E → 𝕜} {d : 𝕜}
    (hf : AnalyticAt 𝕜 f (x,a x)) (ha : ContinuousAt a x)
    (he : f (x,a x) = 0)
    (hd : HasDerivAt (fun y => f (x,y)) d (a x))
    (hne : d ≠ 0) :
    AnalyticAt 𝕜 (nearestRoot f a) x ∧ nearestRoot f a x = a x ∧
    (∀ᶠ t in 𝓝 x, f (t, nearestRoot f a t) = 0) ∧
    (∀ᶠ p in 𝓝 (x, a x), f p = 0 ↔ nearestRoot f a p.1 = p.2) := by
  apply analytic_implicit hf ha he
  rw [hd.hasFDerivAt.fderiv]
  exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 d hne), rfl⟩

end OAI.Analysis.Nash.ClosestRoot
