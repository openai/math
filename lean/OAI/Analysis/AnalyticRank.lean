module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.Basic
import OAI.Analysis.AnalyticLocalInverse
import Mathlib.Analysis.Calculus.MeanValue
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Analytic constant rank

For a locally constant rank map, use linear combinations of its output
and selected source coordinates as local coordinates. This gives
parametrizations of the fibers and equations for the local image.
-/

namespace OAI.Analysis.AnalyticRank

open Filter Topology Metric Function Module
open OAI.NumberTheory.Transcendence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {ι : Type*} [Fintype ι]

noncomputable def coordinateRestriction {d : ℕ} (j : Fin d ↪ ι) : (ι → ℂ) →L[ℂ] Fin d → ℂ :=
  .pi fun i => .proj (j i)

/-- Choose coordinates which, together with the image component, give
an isomorphism on tangent spaces. -/
lemma exists_bijective_coordinates (L : (ι → ℂ) →L[ℂ] F) :
    ∃ (p : F →L[ℂ] L.range) (d : ℕ) (j : Fin d ↪ ι),
      Bijective ((p.comp L).prod (coordinateRestriction j)) := by
  obtain ⟨p₀, hp₀⟩ := (LinearMap.id : L.range →ₗ[ℂ] L.range).exists_extend
  let p := p₀.toContinuousLinearMap
  let d := finrank ℂ L.ker
  obtain ⟨A, j, -, hker, hid⟩ := Groups.exists_mat_pivot (n := Fin d) L.ker (by simp [d])
  refine ⟨p, d, j, ?_⟩
  let e := ((p.comp L).prod (coordinateRestriction j)).toLinearMap
  have hi : Injective e := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    have hk : x ∈ L.ker := by
      let y : L.range := ⟨L x, x, rfl⟩
      have : y = 0 := (LinearMap.congr_fun hp₀ y).symm.trans (congrArg Prod.fst hx)
      exact congrArg Subtype.val this
    rw [← hker] at hk
    obtain ⟨v, rfl⟩ := hk
    have hv : (A.submatrix j id).mulVec v = 0 := congrArg Prod.snd hx
    rw [hid, Matrix.one_mulVec] at hv
    rw [hv, map_zero]
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [finrank_prod, show finrank ℂ (Fin d → ℂ) = d by simp]
  exact L.toLinearMap.finrank_range_add_finrank_ker.symm

section Factor

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  {p : F →L[ℂ] U} {f : E → F} {g : U × V → E} {z : U × V}

omit [FiniteDimensional ℂ E] [NormedSpace ℝ V] in
lemma hasFDerivAt_vertical_zero (hf : DifferentiableAt ℂ f (g z))
    (hg : DifferentiableAt ℂ g z)
    (h : ∀ᶠ w in 𝓝 z, p (f (g w)) = w.1)
    (hr : finrank ℂ (fderiv ℂ f (g z)).range = finrank ℂ U) :
    HasFDerivAt (fun v => f (g (z.1, v))) (0 : V →L[ℂ] F) z.2 := by
  let A := fderiv ℂ f (g z)
  let B := fderiv ℂ g z
  have hd : HasFDerivAt (f ∘ g) (A.comp B) z :=
    hf.hasFDerivAt.comp z hg.hasFDerivAt
  have hp : p.comp (A.comp B) = .fst ℂ U V :=
    (p.hasFDerivAt.comp z hd).unique
      ((ContinuousLinearMap.fst ℂ U V).hasFDerivAt.congr_of_eventuallyEq h)
  -- Thus p identifies range(A) with U.
  let P := p.toLinearMap.comp A.range.subtype
  let C (zw : U × V) : A.range := ⟨A (B zw), _, rfl⟩
  have hC (zw : U × V) : P (C zw) = zw.1 := DFunLike.congr_fun hp zw
  have hi : Injective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr
      fun u => ⟨_, hC (u, 0)⟩
  have hz : (A.comp B).comp (.inr ℂ U V) = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have : C (0, v) = 0 := hi ((hC (0, v)).trans (map_zero P).symm)
    exact congrArg Subtype.val this
  rw [← hz]
  have hv : HasFDerivAt (fun v => (z.1, v)) (.inr ℂ U V) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact hd.comp _ hv

lemma eventually_factor_through_first (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z)
    (h : ∀ᶠ w in 𝓝 z, p (f (g w)) = w.1)
    (hr : ∀ᶠ y in 𝓝 (g z), finrank ℂ (fderiv ℂ f y).range = finrank ℂ U) :
    ∀ᶠ w in 𝓝 z, f (g w) = f (g (w.1, z.2)) := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ F
  have hv : ∀ᶠ w in 𝓝 z, HasFDerivAt (fun v => f (g (w.1, v))) (0 : V →L[ℂ] F) w.2 := by
    filter_upwards [hg.eventually_analyticAt,
      hg.continuousAt.eventually (hf.eventually_analyticAt.and hr),
      h.eventually_nhds] with w hw ⟨ha, hrank⟩ he
    exact hasFDerivAt_vertical_zero ha.differentiableAt hw.differentiableAt he hrank
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp hv
  filter_upwards [ball_mem_nhds z hr0] with w hw
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hw
  have hd (v) (h : v ∈ ball z.2 r) :
      HasFDerivAt (fun v => f (g (w.1, v))) (0 : V →L[ℂ] F) v :=
    @hr (w.1, v) (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hw.1, h⟩)
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z.2 r).isPreconnected
    (fun v h => (hd v h).differentiableAt.differentiableWithinAt)
    (fun v h => (hd v h).fderiv) hw.2 (mem_ball_self hr0)

end Factor

variable {f : (ι → ℂ) → F} {x : ι → ℂ}

/-- Rank theorem: use as local coordinates some linear components
of the map and some of the original coordinates. The map then depends
only on the former. -/
public theorem exists_rank_chart (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x,
      finrank ℂ (fderiv ℂ f y).range = finrank ℂ (fderiv ℂ f x).range) :
    let R := (fderiv ℂ f x).range
    ∃ (p : F →L[ℂ] R) (d : ℕ) (j : Fin d ↪ ι) (g : R × (Fin d → ℂ) → ι → ℂ),
      let e := fun y => (p (f y), y ∘ j)
      AnalyticAt ℂ e x ∧ AnalyticAt ℂ g (e x) ∧
      (∀ᶠ y in 𝓝 x, g (e y) = y) ∧
      (∀ᶠ z in 𝓝 (e x), e (g z) = z) ∧
      ∀ᶠ z in 𝓝 (e x), f (g z) = f (g (z.1, x ∘ j)) := by
  intro R
  let A := fderiv ℂ f x
  obtain ⟨p, d, j, hb⟩ := exists_bijective_coordinates A
  let e := fun y => (p (f y), coordinateRestriction j y)
  have he : AnalyticAt ℂ e x :=
    ((p.analyticAt _).comp hf).prod ((coordinateRestriction j).analyticAt _)
  have hd : HasFDerivAt e ((p.comp A).prod (coordinateRestriction j)) x :=
    (p.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).prodMk (coordinateRestriction j).hasFDerivAt
  have := FiniteDimensional.complete ℂ R
  obtain ⟨g, hg, hl, ht⟩ := exists_analytic_localInverse he (by rw [hd.fderiv]; exact hb)
  refine ⟨p, d, j, g, he, hg, hl, ht, ?_⟩
  exact eventually_factor_through_first (z := e x) (by rw [hl.self_of_nhds]; exact hf) hg
    (p := p) (ht.mono fun z hz => congrArg Prod.fst hz)
    (by rw [hl.self_of_nhds]; exact hr)

/-- Coordinate-parametrized local fiber. -/
public theorem exists_fiber_chart (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x,
      finrank ℂ (fderiv ℂ f y).range = finrank ℂ (fderiv ℂ f x).range) :
    ∃ (d : ℕ) (j : Fin d ↪ ι) (α : (Fin d → ℂ) → ι → ℂ),
      AnalyticAt ℂ α (x ∘ j) ∧ α (x ∘ j) = x ∧
      (∀ᶠ t in 𝓝 (x ∘ j), f (α t) = f x ∧ α t ∘ j = t) ∧
      (∀ᶠ y in 𝓝 x, f y = f x → α (y ∘ j) = y) := by
  obtain ⟨p, d, j, g, -, hg, hl, ht, hfiber⟩ := exists_rank_chart hf hr
  let u (t : Fin d → ℂ) := (p (f x), t)
  have hu : AnalyticAt ℂ u (x ∘ j) := analyticAt_const.prod analyticAt_id
  refine ⟨d, j, g ∘ u, hg.comp hu, hl.self_of_nhds, ?_, ?_⟩
  · filter_upwards [hu.continuousAt.eventually (hfiber.and ht)] with t ⟨h, h'⟩
    exact ⟨h.trans (congrArg f hl.self_of_nhds), congrArg Prod.snd h'⟩
  · filter_upwards [hl] with y hy e
    rw [e] at hy
    exact hy

/-- Local image equations whose differential kernel is contained in the derivative image. -/
public theorem exists_local_image_equations (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x,
      finrank ℂ (fderiv ℂ f y).range = finrank ℂ (fderiv ℂ f x).range) :
    ∃ φ : F → F, AnalyticAt ℂ φ (f x) ∧
      (∀ᶠ y in 𝓝 x, φ (f y) = 0) ∧
      (fderiv ℂ φ (f x)).ker ≤ (fderiv ℂ f x).range := by
  obtain ⟨p, d, j, g, he, hg, hl, -, hfiber⟩ := exists_rank_chart hf hr
  let r z := g (p z, x ∘ j)
  have hr : AnalyticAt ℂ r (f x) :=
    hg.comp (f := fun z => (p z, x ∘ j)) ((p.analyticAt _).prod analyticAt_const)
  have hx : r (f x) = x := hl.self_of_nhds
  let φ z := z - f (r z)
  have hff : AnalyticAt ℂ f (r (f x)) := hx.symm ▸ hf
  refine ⟨φ, analyticAt_id.sub (hff.comp hr), ?_, ?_⟩
  · filter_upwards [hl, he.continuousAt.eventually hfiber] with y hy h
    exact sub_eq_zero.mpr ((congrArg f hy.symm).trans h)
  · have hd := (hasFDerivAt_id _).sub
      (hff.differentiableAt.hasFDerivAt.comp _ hr.differentiableAt.hasFDerivAt)
    rw [hx] at hd
    change HasFDerivAt φ _ _ at hd
    rw [hd.fderiv]
    intro z hz
    have : z = fderiv ℂ f x (fderiv ℂ r (f x) z) := sub_eq_zero.mp hz
    exact ⟨_, this.symm⟩

end OAI.Analysis.AnalyticRank
