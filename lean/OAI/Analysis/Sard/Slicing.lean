module

public import OAI.Analysis.Sard.RankZero

/-! Critical values of maps preserving the first coordinate are null by slicing. -/

namespace OAI

@[expose] public section
open Set Function Filter Module MeasureTheory Measure ContinuousLinearMap
open scoped ContDiff Topology
noncomputable section
namespace Analysis.Sard
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ E] in
lemma eventually_surjective_fderiv {f : E → F} {x} (p : ContDiffAt ℝ ∞ f x)
    (h : Surjective (fderiv ℝ f x)) :
   ∀ᶠ y in 𝓝 x, Surjective (fderiv ℝ f y) := by
 obtain ⟨K, j⟩ := (fderiv ℝ f x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
 have A : ContinuousAt (fun y => (fderiv ℝ f y).comp K) x :=
   (((p.fderiv_right (m :=∞) (by simp)).clm_comp contDiffAt_const).continuousAt)
 have := FiniteDimensional.complete ℝ F
 have R := ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ F)
 have W : ∀ᶠ T in 𝓝 ((fderiv ℝ f x).comp K), T.IsInvertible := j ▸ R
 filter_upwards [A.eventually W] with y ⟨e, k⟩
 have m : Surjective ((fderiv ℝ f y).comp K) := by rw [← k]; exact e.surjective
 exact Surjective.of_comp m
omit [FiniteDimensional ℝ E] in
lemma isCompact_inter_criticalPoints {T U : Set E} (c : IsCompact T) (u : T ⊆ U) {f : E → F}
    (p : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    IsCompact (T ∩ criticalPoints f U) := by
 refine c.of_isClosed_subset ?_ inter_subset_left
 rw[← closure_eq_iff_isClosed]; apply subset_antisymm _ subset_closure
 intro x h
 have a : x ∈ T := closure_minimal inter_subset_left c.isClosed h
 refine ⟨a, u a, fun H => ?_⟩
 have r := (mem_closure_iff_nhds.mp h)
 obtain ⟨y, w, b⟩ := r _ (eventually_surjective_fderiv (p x (u a)) H)
 exact b.2.2 w
open Metric
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma criticalPoint_slice {S : Set (ℝ × E)} (o : IsOpen S) (f : ℝ×E → ℝ×F)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (p : ∀ x ∈ S, (f x).1 = x.1)
    (I : ℝ) (x : E) (h : (I, x) ∈ criticalPoints f S) :
    x ∈ criticalPoints (fun y => (f (I, y)).2) (Prod.mk I ⁻¹' S) := by
 let Q := fderiv ℝ f (I, x)
 let y : ℝ×E := (I, x)
 let z := inr ℝ ℝ E
 have r u : (Q u).1 = u.1 := by
   have v : Prod.fst ∘ f =ᶠ[𝓝 (I,x)] Prod.fst := Filter.eventuallyEq_of_mem (o.mem_nhds h.1) (fun x m=> p x m)
   exact DFunLike.congr_fun ((show (fst ℝ ℝ F).comp Q = fst ℝ ℝ E from (((fst ℝ ℝ F).hasFDerivAt.comp y ((k y h.1).differentiableAt (by simp)).hasFDerivAt).fderiv).symm.trans (v.fderiv_eq.trans ((fst ℝ ℝ E).fderiv)))) u
 have l : HasFDerivAt (fun y => (I, y)) z x := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
 have J := ((((snd ℝ ℝ F).hasFDerivAt.comp y ((k y h.1).differentiableAt (by simp)).hasFDerivAt)).comp x l).fderiv
 refine ⟨h.1, fun m => h.2 ?_⟩
 rintro ⟨a, b⟩
 obtain ⟨w, c⟩ := m (b-(Q (a, 0)).2)
 refine ⟨(a, 0)+z w, Prod.ext ?_ ?_⟩
 · change (Q _).1 = a; simp[r, z]
 · change (Q (_+_)).2 = _
   rw [map_add, Prod.snd_add]
   change fderiv ℝ ((((snd ℝ ℝ F) : ℝ × F → F) ∘ f) ∘ Prod.mk I) x w = _ at c
   rw[J] at c; change (Q (z w)).2 = _ at c
   rw[c]; simp

section
variable [MeasurableSpace F] [BorelSpace F]
lemma measure_criticalValues_of_preserves_fst
 (H : SardProperty E F)
 {ν : Measure (ℝ×F)} [IsAddHaarMeasure ν] (f : ℝ×E → ℝ×F) (S : Set (ℝ×E)) (o : IsOpen S)
    (k : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (p : ∀ x ∈ S, (f x).1 = x.1) : ν (f '' criticalPoints f S) = 0 := by
 classical
 refine measure_image_eq_zero_of_local ν f _ (fun x m => ?_)
 let := FiniteDimensional.proper_real E
 obtain ⟨K, j, q, C⟩ := exists_compact_subset o m.1
 replace q := mem_interior_iff_mem_nhds.mp q
 have B := isCompact_inter_criticalPoints j C k
 refine ⟨K, q,?_⟩
 let T := f '' (K ∩ criticalPoints f S)
 have L : MeasurableSet T := (B.image_of_continuousOn (fun y ℓ => (k y (C ℓ.1)).continuousAt.continuousWithinAt)).measurableSet
 let μ : Measure F := addHaar
 suffices R : ((volume : Measure ℝ).prod μ) T = 0 from (absolutelyContinuous_isAddHaarMeasure _ _) R
 rw [ Measure.prod_apply L ]
 refine (lintegral_congr_ae ?_).trans lintegral_zero
 refine Filter.Eventually.of_forall fun I => ?_
 let G (x : E) := (f (I, x)).2
 let U := Prod.mk I ⁻¹' S
 have c : ∀ x ∈ U, ContDiffAt ℝ ∞ G x := fun x g => ((k _ g).comp x (contDiffAt_const.prodMk contDiffAt_id)).snd
 refine measure_mono_null ?_ (H _ U (o.preimage (continuous_const.prodMk continuous_id)) c μ)
 rintro y ⟨⟨z, v⟩, r, r'⟩
 have Z : z = I := (p _ r.2.1).symm.trans (congrArg Prod.fst r')
 subst z; exact ⟨v, criticalPoint_slice o f k p I v r.2, congrArg Prod.snd r'⟩
end
end Analysis.Sard

end

end

end OAI
