module

public import OAI.NumberTheory.Transcendence.Shared.Laplacian

/-!
# Laplacian jets

Two twice continuously differentiable germs have the same Laplacian jet
when their values, first derivatives, and Laplacians agree at the origin.
These data are preserved by products, smooth postcomposition, and holomorphic
changes of disk coordinate fixing the origin.
-/

@[expose] public noncomputable section

namespace OAI.Analysis

open Filter Topology Laplacian InnerProductSpace Complex
open OAI.NumberTheory.Transcendence

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- C² germs with same value, derivative and Laplacian at zero. -/
structure SameLaplacianJet (f g : ℂ → E) : Prop where
  left : ContDiffAt ℝ 2 f 0
  right : ContDiffAt ℝ 2 g 0
  value : f 0 = g 0
  first : fderiv ℝ f 0 = fderiv ℝ g 0
  lap : Δ f 0 = Δ g 0

namespace SameLaplacianJet

variable {f g : ℂ → E}

lemma refl (c : ContDiffAt ℝ 2 f 0) : SameLaplacianJet f f :=
  ⟨c, c, rfl, rfl, rfl⟩

lemma symm (h : SameLaplacianJet f g) : SameLaplacianJet g f :=
  ⟨h.right, h.left, h.value.symm, h.first.symm, h.lap.symm⟩

lemma trans {u : ℂ → E} (h : SameLaplacianJet f g) (k : SameLaplacianJet g u) : SameLaplacianJet f u :=
  ⟨h.left, k.right, h.value.trans k.value, h.first.trans k.first, h.lap.trans k.lap⟩

lemma const (x : E) : SameLaplacianJet (fun _ => x) (fun _ => x) :=
  refl contDiffAt_const

lemma of_eventuallyEq (h : f =ᶠ[𝓝 0] g) (hg : ContDiffAt ℝ 2 g 0) :
    SameLaplacianJet f g :=
  ⟨hg.congr_of_eventuallyEq h, hg, h.self_of_nhds, h.fderiv_eq, (laplacian_congr_nhds h).self_of_nhds⟩

lemma congr {u v : ℂ → E} (h : SameLaplacianJet f g) (l : u =ᶠ[𝓝 0] f) (r : v =ᶠ[𝓝 0] g) :
    SameLaplacianJet u v :=
  (of_eventuallyEq l h.left).trans (h.trans (of_eventuallyEq r h.right).symm)

lemma flat_iff (x : E) :
    SameLaplacianJet f (fun _ => x) ↔ ContDiffAt ℝ 2 f 0 ∧ f 0 = x ∧
      fderiv ℝ f 0 = 0 ∧ Δ f 0 = 0 := by
  constructor
  · intro h
    exact ⟨h.left, h.value, by simp [h.first], by simp [h.lap]⟩
  · rintro ⟨c, h, d, k⟩
    exact ⟨c, contDiffAt_const, h, by simp [d], by simp [k]⟩

lemma prodMk {u v : ℂ → F} (h : SameLaplacianJet f g) (k : SameLaplacianJet u v) :
    SameLaplacianJet (fun z => (f z, u z)) (fun z => (g z, v z)) where
  left := h.left.prodMk k.left
  right := h.right.prodMk k.right
  value := by rw [h.value, k.value]
  first := by
    rw [((h.left.differentiableAt (by decide)).hasFDerivAt.prodMk
          (k.left.differentiableAt (by decide)).hasFDerivAt).fderiv,
        ((h.right.differentiableAt (by decide)).hasFDerivAt.prodMk
          (k.right.differentiableAt (by decide)).hasFDerivAt).fderiv, h.first, k.first]
  lap := by rw [Lap.prodMk h.left k.left, Lap.prodMk h.right k.right, h.lap, k.lap]

lemma postcomp (h : SameLaplacianJet f g) {u : E → F} (c : ContDiffAt ℝ 2 u (g 0)) :
    SameLaplacianJet (fun z => u (f z)) (fun z => u (g z)) := by
  have d : ContDiffAt ℝ 2 u (f 0) := h.value.symm ▸ c
  change SameLaplacianJet (u ∘ f) (u ∘ g)
  refine ⟨d.comp _ h.left, c.comp _ h.right, congrArg u h.value, ?_, ?_⟩
  · rw [fderiv_comp _ (d.differentiableAt (by decide)) (h.left.differentiableAt (by decide)),
        fderiv_comp _ (c.differentiableAt (by decide)) (h.right.differentiableAt (by decide)),
        h.first, h.value]
  · rw [Lap.comp orthonormalBasisOneI d h.left, Lap.comp orthonormalBasisOneI c h.right,
        h.first, h.value, h.lap]

lemma mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g u v : ℂ → R}
    (h : SameLaplacianJet f g) (k : SameLaplacianJet u v) :
    SameLaplacianJet (fun z => f z * u z) (fun z => g z * v z) :=
  (h.prodMk k).postcomp (u := fun x => x.1 * x.2) (by fun_prop)

private lemma scale (B : ℂ →L[ℝ] ℂ →L[ℝ] E) (a : ℂ) :
    B a a + B (I * a) (I * a) = ‖a‖ ^ 2 • (B 1 1 + B I I) := by
  have h : a.re • (1 : ℂ) + a.im • I = a := by simp [real_smul]
  have k : I * (a.re • (1 : ℂ) + a.im • I) = a.re • I - a.im • (1 : ℂ) := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, I_mul_I, sub_eq_add_neg, smul_neg]
  rw [← normSq_eq_norm_sq, normSq_apply]
  conv_lhs => rw [← h, k]
  simp only [map_add, map_smul, map_sub, add_apply, sub_apply, smul_apply]
  module

lemma lap_comp {φ : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f (φ z))
    (hφ : AnalyticAt ℂ φ z) :
    Δ (f ∘ φ) z = ‖deriv φ z‖ ^ 2 • Δ f (φ z) := by
  have q := hφ.harmonicAt
  have d (v) : fderiv ℝ φ z v = v * deriv φ z := by
    rw [(hφ.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  rw [Lap.comp orthonormalBasisOneI hf q.1, q.2.self_of_nhds, Pi.zero_apply, map_zero, zero_add,
      Lap.coord orthonormalBasisOneI]
  simpa [d] using scale (fderiv ℝ (fderiv ℝ f) (φ z)) (deriv φ z)

lemma precomp (h : SameLaplacianJet f g) {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (e : φ 0 = 0) :
    SameLaplacianJet (f ∘ φ) (g ∘ φ) := by
  have c : ContDiffAt ℝ 2 φ 0 := hφ.harmonicAt.1
  have l : ContDiffAt ℝ 2 f (φ 0) := e.symm ▸ h.left
  have r : ContDiffAt ℝ 2 g (φ 0) := e.symm ▸ h.right
  refine ⟨l.comp _ c, r.comp _ c, by simpa [e] using h.value, ?_, ?_⟩
  · rw [fderiv_comp _ (l.differentiableAt (by decide)) (c.differentiableAt (by decide)),
        fderiv_comp _ (r.differentiableAt (by decide)) (c.differentiableAt (by decide)),
        e, h.first]
  · rw [lap_comp l hφ, lap_comp r hφ, e, h.lap]

lemma tangent {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (e : φ 0 = 0) :
    SameLaplacianJet φ (fun z => z * deriv φ 0) := by
  have q := hφ.harmonicAt
  have r := (show AnalyticAt ℂ (fun z => z * deriv φ 0) 0 by fun_prop).harmonicAt
  refine ⟨q.1, r.1, by simp [e], ?_, q.2.self_of_nhds.trans r.2.self_of_nhds.symm⟩
  rw [(hφ.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact ((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ 0)).restrictScalars ℝ).fderiv.symm

end SameLaplacianJet

end OAI.Analysis
