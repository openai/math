module

public import OAI.AlgebraicGeometry.Langlands.Betti.Null
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Analytic nullity via local charts
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open Set Filter Topology MeasureTheory MvPolynomial
open scoped Polynomial

variable {n : ℕ}

lemma line {p : MvPolynomial (Fin n) ℂ} {x : V n} (h : eval x p ≠ 0) (y : V n) :
    ∀ᵐ t : ℂ, eval (x + t • y) p ≠ 0 := by
  let a (i : Fin n) : Polynomial ℂ :=
    Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)
  let f := aeval a p
  have eq (t : ℂ) : f.eval t = eval (x + t • y) p := by
    have : (Polynomial.aeval t).comp (aeval a) = aeval (x + t • y) := by ext; simp [a]; exact mul_comm _ _
    simpa using DFunLike.congr_fun this p
  have nz : f ≠ 0 := fun e ↦ h (by simpa [e] using (eq 0).symm)
  simp_rw [← eq]
  have set : {t : ℂ | f.eval t = 0} = ↑f.roots.toFinset := by
    ext; simp [Polynomial.mem_roots nz, Polynomial.IsRoot]
  rw [ae_iff]
  simpa [set] using f.roots.toFinset.finite_toSet.measure_zero (μ := volume)

variable {p : MvPolynomial (Fin n) ℂ}

public lemma poly_null (h : p ≠ 0) : volume {x : V n | eval x p = 0} = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : V n, eval x p ≠ 0 := by
    by_contra! e
    exact h (MvPolynomial.funext fun x ↦ by rw [e, map_zero])
  have g : ∀ᵐ t : ℂ, ∀ᵐ y : V n, eval (x + t • y) p ≠ 0 := by
    refine (Measure.ae_ae_comm ?_).mpr (Eventually.of_forall (line hx))
    exact (isOpen_ne_fun (p.continuous_eval.comp
      (continuous_const.add (continuous_fst.smul continuous_snd))) continuous_const).measurableSet
  obtain ⟨t, e, h⟩ := ((show ∀ᵐ t : ℂ, t ≠ 0 by simp [ae_iff]).and g).exists
  rw [ae_iff] at h
  let f (y : V n) := x + t • y
  have d : Differentiable ℝ f := by unfold f; fun_prop
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ d.differentiableOn h)
  intro y hy
  have eq : f (t⁻¹ • (y-x)) = y := by simp [f, smul_smul, mul_inv_cancel₀ e]
  refine ⟨_, not_not.mpr ?_, eq⟩
  change eval (f _) p = 0
  rw [eq]
  exact hy

public lemma poly_dense (h : p ≠ 0) :
    Dense {x : V n | eval x p ≠ 0} :=
  Measure.dense_of_ae (μ := volume) (ae_iff.mpr (by simpa using poly_null h))

open TopologicalSpace

lemma null_local (s : Set (V n))
    (h : ∀ x ∈ s, ∃ u, IsOpen u ∧ x ∈ u ∧ volume (s ∩ u) = 0) :
    volume s = 0 := by
  choose u o m h using fun x : s ↦ h x x.property
  obtain ⟨t, c, e⟩ := isOpen_iUnion_countable u o
  have := c.to_subtype
  refine measure_mono_null ?_ (measure_iUnion_null (fun i : t ↦ h i))
  intro x hx
  obtain ⟨i, i', hi⟩ := mem_iUnion₂.mp (e.symm ▸ mem_iUnion.mpr ⟨_, m ⟨x, hx⟩⟩)
  exact mem_iUnion.mpr ⟨⟨i, i'⟩, hx, hi⟩

lemma pull_null (s : Set (V n))
    (h : ∀ x ∈ s, ∃ (f : V n → V n) (t : Set (V n)),
      IsoAt f x ∧ volume t = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ s → f y ∈ t) :
    volume s = 0 := by
  refine null_local s (fun x hx ↦ ?_)
  obtain ⟨f, t, ⟨e, m, g⟩, n, h⟩ := h x hx
  obtain ⟨u, k, o, v⟩ := mem_nhds_iff.mp (((e.open_source.eventually_mem m).and g).and h)
  refine ⟨u, o, v, measure_mono_null (t := e.symm '' (t ∩ e.target)) ?_ ?_⟩
  · rintro y ⟨ys, yu⟩
    obtain ⟨⟨m, g⟩, p⟩ := k yu
    exact ⟨_, ⟨g ▸ p ys, e.map_source m⟩, e.left_inv m⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_
      (measure_mono_null inter_subset_left n)
    intro z hz
    exact ((e.holoAt_symm hz.2).analytic.restrictScalars.differentiableAt).differentiableWithinAt

variable {X : Type} [TopologicalSpace X] [PlotSpace X]

public lemma local_null (s : Set X)
    (h : ∀ x ∈ s, ∃ (f : X → V n) (t : Set (V n)),
      IsoAt f x ∧ volume t = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ s → f y ∈ t) :
    PatchNull n s := by
  intro e
  refine pull_null _ (fun x hx ↦ ?_)
  obtain ⟨f, t, i, v, k⟩ := h _ hx.2
  exact ⟨_, _, i.comp (e.isoAt hx.1), v,
    ((e.plot hx.1).continuousAt.eventually k).mono (fun _ p m ↦ p m.2)⟩

end OAI.AlgebraicGeometry.Langlands.Betti.An
