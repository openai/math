module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Connected.LocallyPathConnected

import Mathlib.Analysis.Convex.PathConnected
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# Analyticity along plots

Local analytic parametrizations propagate equality of germs along paths.
The same argument compares analytic continuations along paths with a common
projection and shows that deleting the zero locus of a nonzero analytic
function preserves path connectivity between its nonzero points.
-/

@[expose] public section

namespace OAI.Analysis

open Set Filter
open scoped _root_.Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type} [Fintype ι] {p : X → (ι → ℂ)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### A parametrization condition -/

/-- A plot continuous near its center whose projection is analytic there. -/
structure AnalyticPlot (p : X → (ι → ℂ)) {n : Type} [Fintype n]
    (v : n → ℂ) (φ : (n → ℂ) → X) : Prop where
  eventually_continuousAt : ∀ᶠ t in 𝓝 v, ContinuousAt φ t
  analyticAt : AnalyticAt ℂ (fun t => p (φ t)) v

theorem AnalyticPlot.eventually {n : Type} [Fintype n] {v φ} (h : AnalyticPlot p (n := n) v φ) :
    ∀ᶠ w in 𝓝 v, AnalyticPlot p w φ := by
  filter_upwards [h.eventually_continuousAt.eventually_nhds, h.analyticAt.eventually_analyticAt]
  exact fun _ hc ha => ⟨hc, ha⟩

/-- A function is analytic after composition with each analytic plot. -/
def AnalyticAlongPlots (p : X → (ι → ℂ)) (f : X → E) : Prop :=
  ∀ {n : Type} [Fintype n] {v : n → ℂ} {φ}, AnalyticPlot p v φ → AnalyticAt ℂ (fun t => f (φ t)) v

/-- Every point admits an analytic plot that carries its neighborhood filter onto the target. -/
def HasAnalyticParametrizations (p : X → (ι → ℂ)) : Prop :=
  ∀ x : X, ∃ (n : Type) (_ : Fintype n) (v : n → ℂ) (φ : (n → ℂ) → X),
    AnalyticPlot p v φ ∧ φ v = x ∧ Filter.map φ (𝓝 v) = 𝓝 x

namespace HasAnalyticParametrizations

variable (hp : HasAnalyticParametrizations p)
include hp

theorem locallyPathConnectedSpace : LocallyPathConnectedSpace X := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x u hu hx
  obtain ⟨n, _, v, φ, h, rfl, hn⟩ := hp x
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (h.eventually_continuousAt.and (h.eventually_continuousAt.self_of_nhds.eventually (hu.mem_nhds hx)))
  have bv := Metric.mem_ball_self (x := v) hr
  have hpc := ((convex_ball v r).isPathConnected ⟨v, bv⟩).image'
    (f := φ) (fun _ hz => (hb hz).1.continuousWithinAt)
  rw [← hn]
  exact mem_of_superset (image_mem_map (Metric.ball_mem_nhds v hr))
    (hpc.subset_pathComponentIn (mem_image_of_mem _ bv)
      (image_subset_iff.mpr fun _ hz => (hb hz).2))

theorem continuous {f : X → E} (hf : AnalyticAlongPlots p f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n, _, v, φ, h, rfl, hn⟩ := hp x
  unfold ContinuousAt
  rw [← hn, tendsto_map'_iff]
  exact (hf h).continuousAt

theorem isClopen_eventuallyEq {f g : X → E} (hf : AnalyticAlongPlots p f) (hg : AnalyticAlongPlots p g) :
    IsClopen {x | f =ᶠ[𝓝 x] g} := by
  refine ⟨?_, isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨n, _, v, φ, h, rfl, hn⟩ := hp x
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h.eventually
  have af : AnalyticOnNhd ℂ (f ∘ φ) (Metric.ball v r) := fun _ hw => hf (hb hw)
  have ag : AnalyticOnNhd ℂ (g ∘ φ) (Metric.ball v r) := fun _ hw => hg (hb hw)
  have bn := Metric.ball_mem_nhds v hr
  rw [mem_closure_iff_frequently, ← hn, frequently_map] at hx
  obtain ⟨w, he, hw⟩ := (hx.and_eventually bn).exists
  change ∀ᶠ z in 𝓝 (φ v), f z = g z
  rw [← hn, eventually_map]
  exact (af.eqOn_of_preconnected_of_eventuallyEq ag (convex_ball ..).isPreconnected hw
    ((hb hw).eventually_continuousAt.self_of_nhds.eventually he)).eventuallyEq_of_mem bn

theorem eventuallyEq_of_joined {x y : X} (j : Joined x y)
    {f g : X → E} (hf : AnalyticAlongPlots p f) (hg : AnalyticAlongPlots p g) (h : f =ᶠ[𝓝 x] g) :
    f =ᶠ[𝓝 y] g := by
  obtain ⟨γ⟩ := j
  have h0 : 0 ∈ γ ⁻¹' {z | f =ᶠ[𝓝 z] g} := by simpa
  have h1 : 1 ∈ γ ⁻¹' {z | f =ᶠ[𝓝 z] g} := by
    rw [((hp.isClopen_eventuallyEq hf hg).preimage γ.continuous).eq_univ ⟨0, h0⟩]
    trivial
  simpa using h1

theorem comp_isLocalHomeomorph {g : Y → X} (hg : IsLocalHomeomorph g) :
    HasAnalyticParametrizations (p ∘ g) := by
  intro y
  obtain ⟨e, hy, rfl⟩ := hg y
  obtain ⟨n, _, v, φ, h, hv, hn⟩ := hp (e y)
  have het : ∀ᶠ t in 𝓝 v, φ t ∈ e.target :=
    h.eventually_continuousAt.self_of_nhds.eventually (e.open_target.mem_nhds (hv.symm ▸ e.map_source hy))
  refine ⟨n, _, v, e.symm ∘ φ, ⟨?_, ?_⟩, by simp [hv, e.left_inv hy], ?_⟩
  · filter_upwards [het, h.eventually_continuousAt] with t ht hc using (e.symm.continuousAt ht).comp hc
  · refine h.analyticAt.congr ?_
    filter_upwards [het] with t ht using congrArg p (e.right_inv ht).symm
  · rw [← Filter.map_map, hn, e.symm.map_nhds_eq (e.map_source hy), e.left_inv hy]

theorem joinedIn_ne_zero {x y : X} (j : Joined x y) {f : X → ℂ} (hf : AnalyticAlongPlots p f)
    (hx : f x ≠ 0) (hy : f y ≠ 0) :
    JoinedIn {z | f z ≠ 0} x y := by
  classical
  have := hp.locallyPathConnectedSpace
  let V := {z | f z ≠ 0}
  have join {z} (h : f z ≠ 0) : ∀ᶠ w in 𝓝 z, JoinedIn V z w :=
    pathComponentIn_mem_nhds ((hp.continuous hf).continuousAt.eventually_ne h)
  let f2 := fun z => f z * f z
  let g := fun z => if JoinedIn V x z then f2 z else 0
  have hg : AnalyticAlongPlots p g := by
    intro n _ v φ h
    rw [OAI.NumberTheory.Transcendence.Analytic.analyticAt_iff]
    filter_upwards [h.eventually] with w hw
    have d := (hf hw).differentiableAt
    by_cases hz : f (φ w) = 0
    · have d2 : HasFDerivAt (fun z => f2 (φ z)) (0 : _ →L[ℂ] _) w := by
        apply (d.hasFDerivAt.mul d.hasFDerivAt).congr_fderiv
        ext
        simp [hz]
      refine ⟨0, hasFDerivAt_iff_isLittleO.mpr (Asymptotics.IsBigO.trans_isLittleO
        (Asymptotics.isBigO_of_le _ ?_) (hasFDerivAt_iff_isLittleO.mp d2))⟩
      intro t
      simp [g, f2, hz]
      split <;> simp
      positivity
    · have e := hw.eventually_continuousAt.self_of_nhds.eventually (join hz)
      by_cases hzw : JoinedIn V x (φ w)
      · exact (d.mul d).congr_of_eventuallyEq (e.mono fun _ ht => ite_eq_left (hzw.trans ht))
      · exact (differentiableAt_const _).congr_of_eventuallyEq
          (e.mono fun _ ht => ite_eq_right fun h' => hzw (h'.trans ht.symm))
  have eq := (hp.eventuallyEq_of_joined (g := f2) j hg (fun h => (hf h).mul (hf h))
    ((join hx).mono fun _ ht => ite_eq_left ht)).self_of_nhds
  by_contra hn
  have : f2 y ≠ 0 := mul_ne_zero hy hy
  exact this (eq.symm.trans (ite_eq_right hn))

end HasAnalyticParametrizations

section Pull

variable {Z : Type}

abbrev FiberProduct (f : X → Z) (g : Y → Z) : Set (X × Y) :=
  {q | f q.1 = g q.2}

variable [TopologicalSpace Z] {f : X → Z} {g : Y → Z}

private theorem isOpenMap_fiberProduct_fst (hf : Continuous f) (hg : IsOpenMap g) :
    IsOpenMap (fun t : FiberProduct f g => t.val.1) := by
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨⟨x, y⟩, h⟩ V hV
  rw [mem_map, mem_nhds_subtype] at hV
  obtain ⟨_, hw, hs⟩ := hV
  obtain ⟨_, hx, _, hy, hh⟩ := mem_nhds_prod_iff.mp hw
  have := hg.image_mem_nhds hy
  rw [← show f x = g y from h] at this
  refine mem_of_superset (inter_mem hx (hf.continuousAt this)) ?_
  rintro x' ⟨hx', y', hy', e⟩
  exact hs (a := ⟨(x', y'), e.symm⟩) (hh ⟨hx', hy'⟩)

theorem isLocalHomeomorph_fiberProduct_fst (hf : Continuous f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (fun t : FiberProduct f g => t.val.1) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro q
  obtain ⟨e, he, rfl⟩ := hg q.val.2
  have ho : IsOpen {t : FiberProduct f e | t.val.2 ∈ e.source} :=
    e.open_source.preimage continuous_subtype_val.snd
  refine ⟨_, ho.mem_nhds he, .of_continuous_injective_isOpenMap
    (continuous_subtype_val.fst.comp continuous_subtype_val)
    ?_ ((isOpenMap_fiberProduct_fst hf hg.isOpenMap).comp ho.isOpenEmbedding_subtypeVal.isOpenMap)⟩
  intro a b heq
  exact Subtype.ext (Subtype.ext (Prod.ext heq (e.injOn a.property b.property
    (a.val.property.symm.trans ((congrArg f heq).trans b.val.property)))))

end Pull

variable {κ : Type} [Fintype κ] {V : Set (κ → ℂ)}

/-- Analytic continuations of the same germ agree at the endpoints of aligned paths. -/
theorem AnalyticAlongPlots.eq_of_aligned_paths (hp : HasAnalyticParametrizations p) {a : X → V} {b : Y → V}
    (ha : AnalyticAlongPlots p (fun x => (a x).val)) (hb : IsLocalHomeomorph b)
    {f : X → E} (hf : AnalyticAlongPlots p f) {g : Y → E} (hg : AnalyticAlongPlots (fun y => (b y).val) g)
    {x x' : X} {y y' : Y} (γ : Path x x') (δ : Path y y')
    (aligned : ∀ t, a (γ t) = b (δ t))
    (c : V → E) (hc : f =ᶠ[𝓝 x] c ∘ a) (hc' : g =ᶠ[𝓝 y] c ∘ b) :
    f x' = g y' := by
  let P := FiberProduct a b
  let q (t : P) := t.val.1
  let r (t : P) := t.val.2
  have cq : Continuous q := continuous_subtype_val.fst
  have cr : Continuous r := continuous_subtype_val.snd
  have hq : IsLocalHomeomorph q :=
    isLocalHomeomorph_fiberProduct_fst (continuous_induced_rng.mpr (hp.continuous ha)) hb
  have test {n : Type} [Fintype n] {v : n → ℂ} {φ} (h : AnalyticPlot (p ∘ q) v φ) :
      AnalyticPlot p v (q ∘ φ) :=
    ⟨h.eventually_continuousAt.mono fun _ he => cq.continuousAt.comp he, h.analyticAt⟩
  have hu : AnalyticAlongPlots (p ∘ q) (f ∘ q) := fun h => hf (test h)
  have he (t) : a (q t) = b (r t) := t.property
  have hv : AnalyticAlongPlots (p ∘ q) (g ∘ r) := by
    intro n _ v φ h
    refine hg (φ := r ∘ φ) ⟨h.eventually_continuousAt.mono (fun _ h' => cr.continuousAt.comp h'), ?_⟩
    exact (ha (test h)).congr (Eventually.of_forall fun z =>
      congrArg Subtype.val (he (φ z)))
  have start : a x = b y := by simpa using aligned 0
  have stop : a x' = b y' := by simpa using aligned 1
  have j : Joined (⟨(x, y), start⟩ : P) ⟨(x', y'), stop⟩ :=
    ⟨{ toFun t := ⟨(γ t, δ t), aligned t⟩
       source' := Subtype.ext (Prod.ext γ.source δ.source)
       target' := Subtype.ext (Prod.ext γ.target δ.target) }⟩
  refine ((hp.comp_isLocalHomeomorph hq).eventuallyEq_of_joined j hu hv ?_).self_of_nhds
  filter_upwards [cq.continuousAt.eventually hc, cr.continuousAt.eventually hc'] with z hz hz'
  exact hz.trans ((congrArg c (he z)).trans hz'.symm)

end OAI.Analysis
