module

public import OAI.GeometricTopology.PeriodicCurve.Parametrization

namespace OAI

@[expose] public section

/-!
Local Euclidean charts on the square boundary, the open solid torus and their products.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open DifferentialTopology InvarianceOfDomain TorusSubdivision TorusCompression TorusEmbedding

lemma isOpenMap_fourierCharacter : IsOpenMap circleParam := by
 have t : IsOpenMap circleAt := circleEquiv.symm.isOpenMap.comp
     (angleEquiv.isOpenMap.comp QuotientAddGroup.isOpenMap_coe)
 convert! circleEquiv.isOpenMap.comp t using 1
 ext s : 1; unfold comp; rw[circleAt_eq_fourierCharacter]
 exact (circleEquiv.apply_symm_apply _).symm

lemma euclideanAt_complexCircle (x : DifferentialTopology.unitCircle) :
    InvarianceOfDomain.EuclideanAt 1 x := by
 obtain ⟨s, rfl⟩ := circleParam_surj x
 let k:ℝ≃ₜIoo (-1:ℝ) 1:=(orderIsoIooNegOneOne ℝ).toHomeomorph
 let g (r : ℝ) : ℝ := s+(1/4)*(k r).val
 have e : IsOpenEmbedding g := (Homeomorph.addLeft s).isOpenEmbedding.comp
     ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
       (Units.mk0 (1/4 : ℝ) (by norm_num))).toHomeomorph.isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp k.isOpenEmbedding))
 have a : IsOpenEmbedding (circleParam ∘ g) := by
   refine .of_continuous_injective_isOpenMap (continuous_fourierCharacter.comp e.continuous) ?_
      (isOpenMap_fourierCharacter.comp e.isOpenMap)
   intro u v j
   apply e.injective
   exact (circleParam_eq_of_close (show |g u-g v|<1 by
     unfold g; rw[abs_lt]; constructor<;>linarith[(k u).prop.1, (k u).prop.2, (k v).prop.1, (k v).prop.2])).mp j

 have h := EuclideanAt.of_model (n := 1) (by simp) a (k.symm ⟨0, by norm_num⟩)
 simpa [g] using h

lemma euclideanAt_squareBoundary (x : SquareBoundary) : EuclideanAt 1 x :=
 circleEquiv.symm_apply_apply x ▸ (euclideanAt_complexCircle (circleEquiv x)).transport _ circleEquiv.symm.isOpenEmbedding

variable {X Y : Type} [TopologicalSpace X][TopologicalSpace Y] {m n : ℕ}

/-- Combine two local Euclidean claims. -/
lemma euclideanAt_prod {x : X} {y : Y} (u : EuclideanAt m x) (v : EuclideanAt n y) : EuclideanAt
    (m+n) (x, y) := by
 rcases u with ⟨f, a, t, rfl⟩
 rcases v with ⟨g, b, s, rfl⟩
 exact EuclideanAt.of_model (by simp [CoordinateSpace]) (a.prodMap b) (t, s)

lemma euclideanAt_normedSpace {E : Type}
    [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E = n) (x : E) : EuclideanAt n x := EuclideanAt.of_model dim .id _

lemma euclideanAt_openSolidTorus (x : OpenSolidTorus) : EuclideanAt 3 x :=
    euclideanAt_prod (m := 2) (euclideanAt_normedSpace (by simp) _) (euclideanAt_squareBoundary _)
lemma euclideanAt_bandSpace (x : BandSpace) : EuclideanAt 4 x :=
    euclideanAt_prod (n := 1) (euclideanAt_openSolidTorus _) (euclideanAt_normedSpace (by simp) _)

/-- Open set from a larger closed map -/
lemma isOpen_image_of_injOn (u :∀ x : X, EuclideanAt n x) (v :∀ y : Y, EuclideanAt n y)
   {K A : Set X} {f : X → Y} (h : ContinuousOn f K) (j : InjOn f K)
    (l : A ⊆ K) (o : IsOpen A) : IsOpen (f '' A) := isOpen_iff_mem_nhds.mpr <| by
 rintro _ ⟨x, i, rfl⟩
 exact image_mem_nhds (u _) (v _) (h.mono l) (j.mono l) (o.mem_nhds i)

lemma interior_image_of_injOn [T2Space X][T2Space Y]
    (u :∀ x : X, EuclideanAt n x) (v :∀ y : Y, EuclideanAt n y)
    {K : Set X} {f : X → Y} (c : IsCompact K) (h : ContinuousOn f K) (j : InjOn f K) :
    interior (f '' K) = f '' interior K := by
 let p := CompactGraph.ofInjection c f h rfl j
 apply Subset.antisymm _
     (interior_maximal (image_mono interior_subset)
        (isOpen_image_of_injOn u v h j interior_subset isOpen_interior))
 intro y t
 obtain ⟨x, w⟩ := p.target_iff.mpr (interior_subset t)
 exact ⟨x, mem_interior_of_embedding (v _) (u _) p.symm w t, (CompactGraph.ofInjection_iff.mp w).2⟩

end GeometricTopology

end

end

end OAI
