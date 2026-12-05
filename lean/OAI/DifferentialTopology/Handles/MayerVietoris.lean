module

public import OAI.DifferentialTopology.Handles.SecondHomology

/-! Mayer–Vietoris arguments for the homology of a handle attachment. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
open AlgebraicTopology AlgebraicTopology.AugmentedComplex AlgebraicTopology.AugmentedSingular

lemma lift_kernel_class_to_overlap {f : X → Y} (i : IsEmbedding f) {B : Set Y}
    (w : univ ⊆ interior (range f) ∪ interior B)
    {x : reducedH₂ X} (r : inducedMapH₂ f x = 0) :
    ∃ y, inducedMapH₂ (Subtype.val : (f ⁻¹' B) → X) y = x := by
 let q : C(X, Y) := ⟨f, i.continuous⟩
 rw [inducedMapH₂_act continuous_subtype_val]
 apply ((pair_seq _).exact_middle (k := ℤ) x).mp
 apply (excision q i (k := ℤ) w 3).injective
 rw [map_zero,←LinearMap.comp_apply,←Hom.homologyMap_comp]
 unfold relativePushforward
 rw [Subcomplex.relativeMap_exit, Hom.homologyMap_comp]
 change (supportedComplex _ _).quotientMap.homologyMap 3 ((mapChains q).homologyMap 3 x) = _
 rw [show (mapChains q).homologyMap 3 x = 0 from (inducedMapH₂_act i.continuous).symm ▸ r, map_zero]

lemma chainMap_eq_of_support {A : Set X} {f g : C(X, Y)}
   (e : EqOn f g A) (x : ChainGroup ℤ X 3) (a : SupportedIn A x) :
 (mapChains f).f x = (mapChains g).f x := by
 obtain ⟨z, rfl⟩ := (subspaceInclusion_range (n := 3) (k := ℤ) A).ge a
 rw [pushforward_comp, pushforward_comp, show f.comp (subtypeMap A) = g.comp (subtypeMap A) from ContinuousMap.ext
      fun _ => e (Subtype.prop _)]

lemma chainMap_sub_eq_on_cover
    {f g h i : C(X, Y)} {A B : Set X}
    (w : univ ⊆ interior A ∪ interior B)
    (a : EqOn f g A) (b : EqOn h i A)
    (l : EqOn f h B) (r : EqOn g i B) :
    (mapChains (k := ℤ) f).homologyMap 3 - (mapChains g).homologyMap 3 = (mapChains h).homologyMap 3 - (mapChains i).homologyMap 3 := by
 rw [← Hom.homologyMap_sub,← Hom.homologyMap_sub]
 apply LinearMap.ext
 intro v
 obtain ⟨u, rfl⟩ := ((quasiIso_of_interior_cover (k := ℤ) w) 3).surjective v
 obtain ⟨⟨x, p⟩, q, rfl⟩ := eq_class u
 erw [Hom.homologyMap_class, Hom.homologyMap_class]
 apply (class_eq _ _).mpr
 refine ((IsBoundary.iff_exists _).mpr ⟨0, (map_zero _).trans (Eq.symm ?_)⟩)
 change (mapChains f).f x - ((mapChains g).f x) - ((mapChains h).f x - (mapChains i).f x) = 0
 obtain ⟨y, t, z, u, rfl⟩ := (mem_sum_iff A B _).mp p
 rw [map_add, map_add, map_add, map_add, chainMap_eq_of_support a y t,
    chainMap_eq_of_support b y t, chainMap_eq_of_support l z u, chainMap_eq_of_support r z u]
 abel

lemma inducedMap_sub_eq_on_cover {f g h i : X → Y} {A B : Set X}
   (w : univ ⊆ interior A ∪ interior B)
   (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) (ci : Continuous i)
   (a : EqOn f g A) (b : EqOn h i A)
   (l : EqOn f h B) (r : EqOn g i B) (x : reducedH₂ X) :
 inducedMapH₂ f x - inducedMapH₂ g x = inducedMapH₂ h x - inducedMapH₂ i x := by
 rw [inducedMapH₂_act cf, inducedMapH₂_act cg, inducedMapH₂_act ch, inducedMapH₂_act ci]
 exact LinearMap.congr_fun (chainMap_sub_eq_on_cover
   (f := ⟨_, cf⟩) (g := ⟨_, cg⟩) (h := ⟨_, ch⟩) (i := ⟨_, ci⟩) w a b l r) x

end DifferentialTopology.Handles

end

end

end OAI
