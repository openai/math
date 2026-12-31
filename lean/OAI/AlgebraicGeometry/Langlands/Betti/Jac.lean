module

public import OAI.AlgebraicGeometry.Langlands.Betti.Iso
public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Top
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Graded
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
Top coefficient transformation and Jacobians.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

variable {n : ℕ}

namespace Cot
open Module

lemma dual_vec (i j : Axis n) :
    dual i (vec j) = if i = j then 1 else 0 := by
  simp [dual_apply, Finsupp.single_apply, eq_comm, apply_ite]

def vecEquiv : Cot n ≃ₗ[ℂ] (Axis n → ℂ) where
  toFun u i := u (vec i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ∑ i, f i • dual i
  left_inv := dual_repr
  right_inv f := by funext j; simp [dual_vec]

def vecBasis : Basis (Axis n) ℂ (Cot n) :=
  .ofEquivFun vecEquiv

lemma vecBasis_repr (u : Cot n) (i) : vecBasis.repr u i = u (vec i) :=
  Basis.ofEquivFun_repr_apply vecEquiv u i

lemma vecBasis_apply (i : Axis n) : vecBasis i = dual i := by
  apply vecBasis.repr.injective
  ext j
  rw [Basis.repr_self, vecBasis_repr, dual_vec]
  simp [Finsupp.single_apply]

def precomp (L : V n →L[ℝ] V n) : Cot n →ₗ[ℂ] Cot n where
  toFun u := u.comp L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma precomp_det (L : V n →L[ℝ] V n) :
    (precomp L).det = (L.det : ℂ) := by
  have h : LinearMap.toMatrix vecBasis vecBasis (precomp L) =
      (Complex.ofRealHom.mapMatrix (LinearMap.toMatrix vec vec L.toLinearMap)).transpose := by
    ext i j : 2
    rw [LinearMap.toMatrix_apply, vecBasis_apply, vecBasis_repr]
    change dual j (L (vec i)) =
      ((LinearMap.toMatrix vec vec L.toLinearMap j i : ℝ) : ℂ)
    rw [dual_apply, LinearMap.toMatrix_apply]
    rfl
  rw [← LinearMap.det_toMatrix vecBasis, h, Matrix.det_transpose,
    ← RingHom.map_det, LinearMap.det_toMatrix]
  rfl

end Cot

lemma Blade.top_pull (L : V n →L[ℝ] V n) (a : Blade n) :
    top (pull L a) = (L.det : ℂ) * top a := by
  rw [← Cot.precomp_det]
  exact top_along (Cot.precomp L) a

lemma det_real (L : V n →L[ℂ] V n) :
    (L.restrictScalars ℝ).det = ‖L.det‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply]
  exact LinearMap.det_restrictScalars (f := L.toLinearMap)

variable {f : V n → V n} {x : V n}

lemma jac_nonneg (hf : Plot f x) : 0 ≤ (fderiv ℝ f x).det := by
  rw [hf.analyticAt.differentiableAt.fderiv_restrictScalars ℝ, det_real]
  exact sq_nonneg _

lemma jac_ne_iff (hf : Plot f x) : (fderiv ℝ f x).det ≠ 0 ↔ IsoAt f x := by
  rw [hf.analyticAt.differentiableAt.fderiv_restrictScalars ℝ]
  rw [ContinuousLinearMap.det, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_not, LinearMap.ker_eq_bot]
  refine ⟨fun h => hf.holoAt.iso_of_bijective ⟨h, ?_⟩, fun hi => hi.bijective.1⟩
  exact LinearMap.injective_iff_surjective
    (f := (fderiv ℂ f x).toLinearMap) |>.mp h

lemma IsoAt.jac_pos (hi : IsoAt f x) : 0 < (fderiv ℝ f x).det :=
  have hf := plot_iff.mpr hi.holoAt
  lt_of_le_of_ne (jac_nonneg hf) ((jac_ne_iff hf).mpr hi).symm

namespace Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X]
  (a : Form X) {p : V n → X} {z : V n}

lemma top_patch (hp : Plot p z) {e : Patch X n} (hx : p z ∈ e.target) :
    Blade.top (a.ev p z) = ((fderiv ℝ (e.symm ∘ p) z).det : ℂ) *
      Blade.top (a.ev e (e.symm (p z))) := by
  rw [a.patch hp hx, Blade.top_pull]

lemma top_zero_of_not_iso [PureDim X n] (hp : Plot p z) (h : ¬ IsoAt p z) :
    Blade.top (a.ev p z) = 0 := by
  obtain ⟨e, hx⟩ := PureDim.patch (n := n) (p z)
  have hj : (fderiv ℝ (e.symm ∘ p) z).det = 0 := by
    by_contra hj
    exact h ((e.flip.isoAt hx).of_comp hp.continuousAt
      ((jac_ne_iff ((e.holoAt_symm hx).plot hp)).mp hj))
  rw [a.top_patch hp hx, hj, Complex.ofReal_zero, zero_mul]

lemma top_proj (p : V n → X) (z) :
    Blade.top ((proj (2*n) a).ev p z) = Blade.top (a.ev p z) := by
  simp [proj, Blade.top_paint, two_mul]

lemma proj_top_zero (n) [PureDim X n]
    (h : ∀ e : Patch X n, ∀ z ∈ e.source, Blade.top (a.ev e z) = 0) :
    proj (2*n) a = 0 := by
  apply ext_patch n
  intro e z hz
  rw [proj, ev_paint, Blade.paint_top, h e z hz, zero_smul, ev_zero]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
