module

public import OAI.Analysis.Sard.FlatPoints

/-! Local coordinates with a prescribed scalar function as first coordinate. -/

namespace OAI

@[expose] public section
open Set Function Filter Module ContinuousLinearMap
open scoped ContDiff Topology
noncomputable section
namespace Analysis.Sard
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
lemma exists_smooth_inverse_chart {g : E→F} {x} (c : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (J : Bijective (fderiv ℝ g x)) : ∃ f : OpenPartialHomeomorph E F, (f:E→F)=g ∧ x∈ f.source ∧
    ∀ᶠ y in 𝓝 (g x), ContDiffAt ℝ ∞ (f.symm) y := by
  let := FiniteDimensional.complete ℝ E
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g x) (LinearMap.ker_eq_bot.mpr J.1)
    (LinearMap.range_eq_top.mpr J.2)
  let C := c.self_of_nhds
  let K : HasFDerivAt g L.toContinuousLinearMap x := (C.differentiableAt (by simp)).hasFDerivAt
  let e := C.toOpenPartialHomeomorph g K (by simp)
  have E : x ∈ e.source := C.mem_toOpenPartialHomeomorph_source K (by simp)
  have Z : e x ∈ e.target := e.map_source E
  have w : (e : _ → _) = g := rfl
  have a : 𝓝 (e x) = 𝓝 (g x) := by rfl
  have k : Tendsto e.symm (𝓝 (g x)) (𝓝 x) := by
    have H := e.continuousAt_symm Z; rw[← a]; simpa [ContinuousAt, e.left_inv E] using H
  refine ⟨e, w, E,?_⟩
  have H := ContinuousLinearEquiv.nhds L
  have J : ∀ᶠ z in 𝓝 x, (fderiv ℝ g z).IsInvertible := ((C.fderiv_right (m:=∞) (by simp)).continuousAt) H
  filter_upwards [k.eventually J, k.eventually c, e.open_target.mem_nhds Z] with y ⟨R, m⟩ h i
  apply e.contDiffAt_symm (f₀' := R) i
  · rw[w]; exact m.symm ▸ (h.differentiableAt (by simp)).hasFDerivAt
  exact h

abbrev Kernel (A : E →L[ℝ] ℝ) := ↥(LinearMap.ker A.toLinearMap)
omit [FiniteDimensional ℝ E] in
lemma surjective_of_ne_zero {A : E →L[ℝ] ℝ} (p : A ≠ 0) : Surjective A := by
  have k : ∃ x, A x ≠ 0 := by by_contra! h; exact p (DFunLike.ext _ _ h)
  obtain ⟨x, h⟩ := k
  intro y; refine ⟨(y/A x) • x,?_⟩; simp[h]
lemma finrank_kernel_add_one {A : E →L[ℝ] ℝ} (p : A ≠ 0) : finrank ℝ
    (Kernel A) + 1 = finrank ℝ E := by
 have T := A.toLinearMap.finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr (surjective_of_ne_zero p)] at T
 simpa [add_comm, Kernel] using T
lemma finrank_kernel_lt {A : E →L[ℝ] ℝ} (p : A ≠ 0) : finrank ℝ (Kernel A) < finrank ℝ E := by
 have T := finrank_kernel_add_one p; omega
lemma exists_equiv_prod_kernel (A : E →L[ℝ] ℝ) (p : A≠0) : ∃ f : E ≃L[ℝ] ℝ × Kernel A, ∀ x,
    (f x).1=A x := by
 let K := Kernel A
 obtain ⟨p0,j⟩ := LinearMap.exists_extend (LinearMap.id : K →ₗ[ℝ] K)
 let Q := A.toLinearMap.prod p0
 have a := finrank_kernel_add_one p
 have r : Bijective Q := by
   suffices J : Injective Q from ⟨J, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw[finrank_prod (M := ℝ)]; simp; change finrank ℝ E = _ + finrank ℝ (Kernel A); omega)).mp J⟩
   intro x y h
   let m : K := ⟨x-y, by rw [LinearMap.mem_ker, map_sub, show A.toLinearMap x = A.toLinearMap y from congrArg Prod.fst h, sub_self]⟩
   have w : m = 0 := by
     rw[← LinearMap.id_apply (R := ℝ) m, ← j]
     change p0 (x-y) = _
     rw[map_sub, show p0 x = p0 y from congrArg Prod.snd h, sub_self]
   exact sub_eq_zero.mp (congrArg Subtype.val w)
 exact ⟨(LinearEquiv.ofBijective Q r).toContinuousLinearEquiv, fun _ => rfl⟩
structure SubmersionChart (f : E → ℝ) (x : E) where
 chart : OpenPartialHomeomorph E (ℝ× Kernel (fderiv ℝ f x))
 mem_source : x ∈ chart.source
 smooth_near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (chart:E→ℝ× Kernel _) y
 smooth_inverse_near : ∀ᶠ y in 𝓝 (chart x), ContDiffAt ℝ ∞ (chart.symm:_→_) y
 fst_eq : ∀ y, (chart y).1 = f y

lemma exists_submersionChart {f : E→ℝ} {x} (j : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (p : fderiv ℝ f x≠0) : Nonempty (SubmersionChart f x) := by
 obtain ⟨A, W⟩ := exists_equiv_prod_kernel (fderiv ℝ f x) p
 let r : E → ℝ× Kernel (fderiv ℝ f x) := fun y => (f y, (A y).2)
 have R : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y := j.mono fun y k=> k.prodMk (A.contDiff.contDiffAt.snd)
 have e : fderiv ℝ r x = A.toContinuousLinearMap := by
   let P := (ContinuousLinearMap.snd ℝ ℝ (Kernel (fderiv ℝ f x))).comp A.toContinuousLinearMap
   have Q : HasFDerivAt P P x := P.hasFDerivAt
   have D := ((j.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk Q).fderiv
   change fderiv ℝ r x = _ at D
   rw [D]; exact DFunLike.ext _ _ (fun y => Prod.ext (W y).symm rfl)
 obtain ⟨g, b, r, u⟩ := exists_smooth_inverse_chart R (show Bijective (fderiv ℝ r x) from e ▸ A.bijective)
 refine ⟨g, r, ?_,?_,?_⟩
 · rw [b]; exact R
 · rwa [show g x = _ from congrFun b _]
 exact fun x => congrArg Prod.fst (congrFun b x)
end Analysis.Sard

end

end

end OAI
