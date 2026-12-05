module

public import OAI.AlgebraicTopology.SingularChains.Excision

namespace OAI

@[expose] public section
/-!
Excision comparison maps, open chart or respecting compact sets.
-/
namespace AlgebraicTopology.SingularChains
open Set Function Topology Chains
noncomputable section
variable (R : Type*) [CommRing R] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
namespace Rel
variable (U : Set X) (V : Set Y) (f : C(X, Y))
abbrev relativeComplex := (subcomplexOf R U).quotientComplex
def inducedRelativeMap (h : MapsTo f U V) : ChainMap (relativeComplex R U)
    (relativeComplex R V) := Subcomplex.quotientChainMap (A := subcomplexOf R U) (F := subcomplexOf R V) (f := inducedMap R f) (pushforward_support R f h)
lemma inducedRelativeMap_apply {n} (h : MapsTo f U V) (x) : (inducedRelativeMap R U V f h).f n
    ((subcomplexOf R U).quotientMap.f n x) = (subcomplexOf R V).quotientMap.f n
    (pushforward R f n x) := rfl
lemma inducedRelativeMap_id :
    (inducedRelativeMap R U U (ContinuousMap.id X) (Set.mapsTo_id _)) = ChainMap.id
    (relativeComplex R U) := by
 apply ChainMap.ext; funext n; apply LinearMap.ext; intro x; obtain ⟨x, rfl⟩ := (subcomplexOf R U).shortExact.sur n x; erw [inducedRelativeMap_apply, pushforward_id]; rfl
lemma inducedRelativeMap_inclusion {U V : Set X} (k : U ⊆ V) : inducedRelativeMap R U V
    (ContinuousMap.id X) k = Subcomplex.extend (subcomplex_mono k) := by
 apply ChainMap.ext; funext n; apply LinearMap.ext; intro x; obtain ⟨x, rfl⟩ := (subcomplexOf R U).shortExact.sur n x; erw [inducedRelativeMap_apply, pushforward_id, Subcomplex.extend_quotient]
lemma extend_trans (U' V' : Set X) (k : U ⊆ U') (l : U' ⊆ V') : Subcomplex.extend
    (subcomplex_mono (R := R) (k.trans l)) = (Subcomplex.extend (subcomplex_mono l)).comp
    (Subcomplex.extend (subcomplex_mono k)) := by
 apply ChainMap.ext; funext n; apply LinearMap.ext; intro x; obtain ⟨x, rfl⟩ := (subcomplexOf R U).shortExact.sur n x; rfl
lemma inducedRelativeMap_comp (W : Set Z) (g : C(Y, Z)) (h : MapsTo f U V) (p : MapsTo g V W) :
    inducedRelativeMap R U W (g.comp f) (p.comp h) = (inducedRelativeMap R V W g p).comp (inducedRelativeMap R U V f h) := by
 apply ChainMap.ext; funext n; apply LinearMap.ext; intro x; obtain ⟨x, rfl⟩ := (subcomplexOf R U).shortExact.sur n x; exact congrArg ((subcomplexOf R W).quotientMap.f n) (pushforward_comp R f g n x).symm

open Excision
variable {n : ℕ}
lemma mem_subordinateChains_iff (i : IsEmbedding f) (x : Chains R Y n) : x ∈ smallChains R
    (range f) V n ↔ ∃ y, x-pushforward R f n y ∈ supportedIn R V n := by
 rw [smallChains_eq_sup, Submodule.mem_sup,← Set.image_univ,← Chains.exact_spatial R f i.isInducing]; constructor
 · rintro ⟨y, ⟨z, u, rfl⟩, w, t, rfl⟩; refine ⟨z,?_⟩; rwa [add_sub_cancel_left]
 rintro ⟨y,h⟩; exact ⟨_,⟨y,mem_supportedIn_univ y,rfl⟩,_,h,by rw [add_sub_cancel]⟩ -- revise

lemma mem_chainsInUnion (_p : IsOpen V) (_i : IsOpenEmbedding f) (k : range f ∪ V = Set.univ)
    (x : Chains R Y n) : x ∈ chainsInUnion R
    (range f) V n := by rw [chainsInUnion, k]; exact mem_supportedIn_univ x
lemma exists_relative_preimage (p : IsOpen V) (i : IsOpenEmbedding f)
    (k : range f ∪ V = Set.univ) (x : Chains R Y n)
   (h : (coverComplex R (range f) V).quotientMap.f n x ∈ (coverComplex R (range f) V).quotientComplex.Z n) :
     ∃ u t, x-boundary R n u-pushforward R f n t ∈ supportedIn R V n := by
 obtain ⟨u, _, v⟩ := Excision.homologous_small i.isOpen_range p x (mem_chainsInUnion R V f p i k x) h; obtain ⟨w, h⟩ := (mem_subordinateChains_iff R V f i.isEmbedding _).1 v; exact ⟨u, w, h⟩
variable {V}

-- iterate formulas into relative classes
theorem excision (p : IsOpen V) (i : IsOpenEmbedding f) (k : range f ∪ V = Set.univ) :
    (inducedRelativeMap R (f ⁻¹' V) V f (fun _ h => h)).IsQuasiIso := by
 intro n; let B := subcomplexOf R V; let A := subcomplexOf R (f ⁻¹' V); constructor
 · apply (ChainMap.inj_H _ _).mpr; intro x hx b; obtain ⟨x, rfl⟩ := A.shortExact.sur n x; change B.quotientMap.f _ (pushforward R f n x) ∈ B.quotientComplex.boundarySubmodule n at b; obtain ⟨u, q⟩ := B.relative_boundary_iff.mp b; change Chains R Y (n+1) at u; change Chains R X n at x; let d := coverComplex R (range f) V; have h : d.quotientMap.f (n+1) u ∈ d.quotientComplex.Z (n+1) := d.relative_cycle_iff.mpr ((mem_subordinateChains_iff R V f i.isEmbedding (boundary R n u)).mpr ⟨x, (supportedIn R V n).neg_mem_iff.mp (by rw [neg_sub]; exact q)⟩)
   obtain ⟨y, t, v⟩ := exists_relative_preimage R V f p i k u h; apply A.relative_boundary_iff.mpr; refine ⟨t, mem_preimage_support R f i.isEmbedding _ ?_⟩; have l : boundary R n (u-boundary R (n+1) y-pushforward R f (n+1) t) ∈ supportedIn R V n := B.domain v
   rw [map_sub,map_sub, show boundary R n (boundary R (n+1) y)=0 from (singularComplex R Y).sq n y] at l -- bd notation
   change pushforward R f n (x-boundary R n t) ∈ _; rw [map_sub, commutes_boundary]; change (pushforward R f n x-boundary R n u) ∈ _ at q; exact Eq.mp (by congr 1; abel) (Submodule.add_mem _ q l)
 apply (ChainMap.sur_H _ n).mpr; intro y t; obtain ⟨x, rfl⟩ := B.shortExact.sur _ y; change Chains R Y n at x; let C := coverComplex R (range f) V; have le_c : B ≤ C := le_sup_right; have v : C.quotientMap.f n x ∈ C.quotientComplex.Z n := by
   erw [← Subcomplex.extend_quotient le_c]; exact (Subcomplex.extend le_c).cycles t
 obtain ⟨u, z, e⟩ := exists_relative_preimage R V f p i k x v; have h : B.quotientMap.f n (pushforward R f n z) = B.quotientMap.f n x-B.quotientMap.f n ((singularComplex R Y).d n u) := (show B.quotientMap.f n (x-boundary R n u) = _ from B.quotientMap_eq_iff.mpr e).symm.trans (map_sub (B.quotientMap.f n) x ((singularComplex R Y).d n u))
 have w : B.quotientMap.f n (pushforward R f n z) ∈ B.quotientComplex.Z n := by rw [h]; exact Submodule.sub_mem _ t (B.quotientMap.cycles ((singularComplex R Y).bound_cycle n u))
 have a : A.quotientMap.f n z ∈ A.quotientComplex.Z n := by
   cases n with
   | zero => simp
   | succ n => erw [Subcomplex.relative_cycle_iff] at w ⊢; exact mem_preimage_support R f i.isEmbedding (boundary R n z) (by erw [commutes_boundary]; exact w)
 refine ⟨_, a, -(B.quotientMap.f _ u),?_⟩; change B.quotientComplex.d n (-(B.quotientMap.f _ u)) = B.quotientMap.f n (pushforward R f n z)-B.quotientMap.f n x; erw [h, map_neg,← B.quotientMap.comm]; abel
end Rel
end
end AlgebraicTopology.SingularChains

end

end OAI
