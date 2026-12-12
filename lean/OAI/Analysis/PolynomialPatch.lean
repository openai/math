module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import OAI.Topology.ChartRestriction
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian

/-!
# Smooth polynomial patches

Local polynomial equations with an invertible ambient derivative give
coordinates and an analytic retraction onto their common zero locus.
The construction also describes finite products in block coordinates.
-/

open Set Filter Topology MvPolynomial

namespace OAI.Analysis

open OAI.NumberTheory.Transcendence OAI.Topology

/-- Locally smooth polynomial patch over algebraic numbers. -/
@[expose] public def IsSmoothPolynomialPatch {ι : Type} [Fintype ι] (s : Set (ι → ℂ)) : Prop :=
  ∀ x ∈ s, ∃ (t : Set ι) (p : ι → MvPolynomial ι qbar),
    Function.Bijective (fderiv ℂ (fun y i => aeval y (p i)) x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ s ↔ ∀ i ∈ t, aeval y (p i) = 0

variable {K : Type*} [CommSemiring K] [Algebra K ℂ] {ι : Type} [Fintype ι]
  {s : Set (ι → ℂ)}

/-- An analytic patch in coordinates, using only an implicit polynomial map. -/
public theorem exists_polynomial_chart {x : ι → ℂ} (hx : x ∈ s)
    (t : Set ι) (p : ι → MvPolynomial ι K)
    (hb : Function.Bijective (fderiv ℂ (fun y i => aeval y (p i)) x))
    (he : ∀ᶠ y in 𝓝 x, y ∈ s ↔ ∀ i ∈ t, aeval y (p i) = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (q : κ → MvPolynomial ι K)
      (h : OpenPartialHomeomorph s (κ → ℂ)),
      ⟨x, hx⟩ ∈ h.source ∧ (∀ y i, h y i = aeval y.val (q i)) ∧
      AnalyticOnNhd ℂ (Subtype.val ∘ h.symm) h.target := by
  classical
  obtain ⟨e, eq, eh, en⟩ := PolyImplicit.exists_inverse p x (by
    rw [← PolyImplicit.matrix_fderiv_aeval, LinearMap.det_toMatrix']
    exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).mpr hb)).ne_zero)
  let i (z : (↥(tᶜ) → ℂ)) (j : ι) := if h : j ∈ t then 0 else z ⟨j, h⟩
  let u (y : ι → ℂ) (j : ↥(tᶜ)) := y j.val
  have hu : Continuous u := continuous_pi fun j => continuous_apply _
  have han (z) : AnalyticAt ℂ i z := by
    apply AnalyticAt.pi
    intro j
    by_cases h : j ∈ t
    · simpa only [i, dite_eq_left h] using analyticAt_const
    · simp only [dite_eq_right h]
      let l : (↥(tᶜ) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ⟨j, h⟩
      exact l.analyticAt _
  have hi : Continuous i := continuous_iff_continuousAt.mpr fun z => (han z).continuousAt
  have hui : Function.LeftInverse u i := fun z => funext fun j => dite_eq_right j.property
  have hs : ∀ᶠ y in 𝓝 x, y ∈ s ↔ e y = i (u (e y)) := he.mono fun y hy => by
    rw [hy, eq]
    constructor
    · intro hz
      funext j
      by_cases hj : j ∈ t <;> simp [i, hj, u, hz]
    · intro h j hj
      simpa [i, hj] using congrFun h j
  let g := e.symm.restr {y | AnalyticAt ℂ e.symm y}
  have hg : x ∈ g.symm.source :=
    ⟨eh, mem_interior_iff_mem_nhds.mpr (en.analyticAt.eventually_analyticAt)⟩
  obtain ⟨h, hx', heq, ht, hinv⟩ := exists_subtype_chart_of_locally_split (x := (⟨x, hx⟩ : s)) g.symm hu hi hui hg hs
  refine ⟨↥(tᶜ), inferInstance, fun j => p j.val, h, hx', fun y j => ?_, fun z hz => ?_⟩
  · rw [heq]
    exact congrFun (congrFun eq y.val) j.val
  · have ha : AnalyticAt ℂ g (i z) :=
      show i z ∈ {y | AnalyticAt ℂ e.symm y} from interior_subset (ht hz).2
    exact (ha.comp (han z)).congr ((hinv.eventuallyEq_of_mem (h.open_target.mem_nhds hz)).symm)

public theorem exists_analytic_retraction {x : ι → ℂ} (hx : x ∈ s)
    (t : Set ι) (p : ι → MvPolynomial ι K)
    (hb : Function.Bijective (fderiv ℂ (fun y i => aeval y (p i)) x))
    (he : ∀ᶠ y in 𝓝 x, y ∈ s ↔ ∀ i ∈ t, aeval y (p i) = 0) :
    ∃ f, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ s ∧ (y ∈ s → f y = y) := by
  obtain ⟨κ, _, q, h, hx', heq, ha⟩ := exists_polynomial_chart hx t p hb he
  let g (y : ι → ℂ) (i) := aeval y (q i)
  have hg : AnalyticAt ℂ g x := AnalyticAt.pi fun i =>
    (PolyImplicit.contDiff_aeval (q i)).analyticOnNhd x (mem_univ _)
  have e (y : s) : g y.val = h y := (funext (heq y)).symm
  refine ⟨_, (ha _ (h.map_source hx')).comp_of_eq hg (e ⟨x, hx⟩), ?_⟩
  obtain ⟨U, hU, hsub⟩ := (show h.source ∈ comap Subtype.val (𝓝 x) by
    exact (nhds_subtype s (⟨x, hx⟩ : s)) ▸ h.open_source.mem_nhds hx')
  filter_upwards [hU] with y hy
  refine ⟨(h.symm _).property, fun ys => ?_⟩
  let z : s := ⟨y, ys⟩
  change (h.symm (g z.val)).val = z.val
  rw [e z, h.left_inv (hsub hy)]

namespace IsSmoothPolynomialPatch

public theorem exists_chart (hs : IsSmoothPolynomialPatch s) {x : s} :
    ∃ (κ : Type) (_ : Fintype κ) (q : κ → MvPolynomial ι qbar)
      (h : OpenPartialHomeomorph s (κ → ℂ)),
      x ∈ h.source ∧ (∀ y i, h y i = aeval y.val (q i)) ∧
      AnalyticOnNhd ℂ (Subtype.val ∘ h.symm) h.target := by
  obtain ⟨t, p, hb, he⟩ := hs _ x.property
  exact exists_polynomial_chart x.property t p hb he

public theorem exists_analytic_retraction_at (hs : IsSmoothPolynomialPatch s) {x : ι → ℂ} (hx : x ∈ s) :
    ∃ f, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ s ∧ (y ∈ s → f y = y) := by
  obtain ⟨t, p, hb, he⟩ := hs _ hx
  exact exists_analytic_retraction hx t p hb he

/-- Product patches (in flattened coordinates). -/
public theorem sigma {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    {S : ∀ i, Set (B i → ℂ)} (h : ∀ i, IsSmoothPolynomialPatch (S i)) :
    IsSmoothPolynomialPatch {x : (Sigma B → ℂ) | ∀ i, x ∘ Sigma.mk i ∈ S i} := by
  let L (i : I) : (Sigma B → ℂ) →L[ℂ] (B i → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ⟨i, j⟩
  intro x hx
  choose t p hb he using fun i => h i (L i x) (hx i)
  let P (j : Sigma B) := rename (Sigma.mk j.1) (p j.1 j.2)
  let f i (y : B i → ℂ) j := aeval y (p i j)
  let F (y : Sigma B → ℂ) j := aeval y (P j)
  have comp (i) : (L i) ∘ F = f i ∘ L i := by
    funext y j
    exact aeval_rename _ _ _
  refine ⟨{j | j.2 ∈ t j.1}, P, ?_, ?_⟩
  · have d (i) : DifferentiableAt ℂ (f i) (L i x) :=
      differentiableAt_pi.mpr fun j =>
        ((PolyImplicit.contDiff_aeval _).analyticOnNhd _ (mem_univ _)).differentiableAt
    have D : DifferentiableAt ℂ F x :=
      differentiableAt_pi.mpr fun j =>
        ((PolyImplicit.contDiff_aeval _).analyticOnNhd _ (mem_univ _)).differentiableAt
    suffices h : Function.Injective (fderiv ℂ F x).toLinearMap from
      ⟨h, LinearMap.injective_iff_surjective.mp h⟩
    intro u v huv
    change (fderiv ℂ F x) u = _ at huv
    funext ⟨i, j⟩
    suffices e : L i u = L i v from congrFun e j
    apply (hb i).1
    have e := congrArg (fun g => fderiv ℂ g x) (comp i)
    rw [fderiv_comp _ (L i).differentiableAt D, fderiv_comp _ (d i) (L i).differentiableAt,
      (L i).fderiv, (L i).fderiv] at e
    change ((fderiv ℂ (f i) (L i x)).comp (L i)) u =
      ((fderiv ℂ (f i) (L i x)).comp (L i)) v
    rw [← e]
    exact congrArg (L i) huv
  · have step (i) : ∀ᶠ y in 𝓝 x, L i y ∈ S i ↔ ∀ j ∈ t i, f i (L i y) j = 0 :=
      (L i).continuous.continuousAt.eventually (he i)
    filter_upwards [eventually_all.mpr step] with y hy
    simp only [Sigma.forall, P, aeval_rename]
    exact forall_congr' hy

end IsSmoothPolynomialPatch

end OAI.Analysis
