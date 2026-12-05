module

public import OAI.AlgebraicTopology.LocalHomology.RelativeSolutions
public import Mathlib.Topology.Homotopy.Lifting

namespace OAI

@[expose] public section
/-!
# Covering space of local solutions to the boundary equation

Uses support continuity. Sections will lift to the homological top two computations.
-/
namespace AlgebraicTopology.LocalHomology
open Set Function Topology Filter TopologicalSpace Metric SingularChains Chains Rel
open RelativeChains
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] {n : ℕ}
variable (z : Chains R X n)
-- not sigma topology!
structure PrimitiveGerms where
  basepoint : X
  value : PrimitiveClass z {basepoint}
namespace PrimitiveGerms
variable {U V K : Set X}
def ofClass (K) (x : X) (h : x ∈ K) (c : PrimitiveClass z K) : PrimitiveGerms z :=
    ⟨x, PrimitiveClass.toLocalHomology z h c⟩
def localSection {K} (c : PrimitiveClass z K) (x : interior K) : PrimitiveGerms z :=
    ofClass z K x (interior_subset x.prop) c
instance : TopologicalSpace (PrimitiveGerms z) where
 IsOpen U := ∀ K (c : PrimitiveClass z K), IsOpen (localSection z c ⁻¹' U)
 isOpen_univ := by simp
 isOpen_inter _ _ h t := fun K c => by rw [preimage_inter]; exact (h K c).inter (t K c)
 isOpen_sUnion u h := fun K c => by simp only [preimage_sUnion]; exact isOpen_iUnion (fun i => isOpen_iUnion (fun t => h i t K c))
lemma isOpen_iff_preimage (U : Set (PrimitiveGerms z)) : IsOpen U ↔ ∀ K
    (c : PrimitiveClass z K), IsOpen (localSection z c ⁻¹' U) := Iff.rfl
lemma continuous_projection : Continuous (basepoint (z:=z)) := continuous_def.mpr (fun _ v=> (isOpen_iff_preimage z _).2 (fun K _=> v.preimage (continuous_subtype_val (p:=fun x => x∈ interior K)))) -- syntax
lemma continuous_section (c : PrimitiveClass z K) : Continuous (localSection z c) :=
    continuous_def.mpr fun _ h => h K c
-- equality with cast
lemma mk_eq_iff {x : X} {u v : PrimitiveClass z {x}} :
    (⟨x, u⟩ : PrimitiveGerms z) =⟨x, v⟩ ↔ u = v := by simp
lemma injective_section (c : PrimitiveClass z K) : Injective (localSection z c) := fun _ _ p => Subtype.ext (congrArg basepoint p)

variable [T2Space X]
lemma isOpenMap_section (c : PrimitiveClass z K) : IsOpenMap (localSection z c) := by
 intro U u; obtain ⟨x, v, rfl⟩ := PrimitiveClass.exists_representative z c; apply (isOpen_iff_preimage ..).2; intro F d; obtain ⟨y, k, rfl⟩ := PrimitiveClass.exists_representative z d; refine isOpen_iff_mem_nhds.mpr ?_; rintro ⟨q, l⟩ ⟨⟨t, w⟩, b, h⟩
 obtain rfl : t = q := congrArg basepoint h; have a : x-y ∈ boundaries R {t} (n+1) := (PrimitiveClass.equal_iff z x y (restrict_primitive (singleton_subset_iff.mpr (interior_subset w)) v) (restrict_primitive (singleton_subset_iff.mpr (interior_subset l)) k)).1 (show _ from (mk_eq_iff z).1 h); obtain ⟨P, p, T, a⟩ := boundaries_nhds a
 let L : Set X := (fun x : ↥(interior K) => (x : X)) '' U; have g : IsOpen L := isOpen_interior.isOpenMap_subtype_val U u
 have gf : L ∩ P ∈ 𝓝 t := (g.inter p).mem_nhds ⟨mem_image_of_mem _ b, T (mem_singleton _)⟩; refine mem_of_superset ((continuous_subtype_val (p := fun x => x ∈ interior F)).continuousAt.preimage_mem_nhds gf) ?_; rintro ⟨s, m⟩ ⟨⟨⟨s', m'⟩, b, r⟩, hh⟩; dsimp at r; subst s'; refine ⟨⟨s, m'⟩, b, (mk_eq_iff z).2 ?_⟩; change PrimitiveClass.toLocalHomology z _ _ = PrimitiveClass.toLocalHomology z _ _; rw [PrimitiveClass.toLocalHomology, PrimitiveClass.toLocalHomology, PrimitiveClass.restrict_class_of_chain, PrimitiveClass.restrict_class_of_chain, PrimitiveClass.equal_iff]; exact boundaries_antitone (singleton_subset_iff.mpr hh) a
lemma isOpenEmbedding_section (c : PrimitiveClass z K) : IsOpenEmbedding (localSection z c) :=
    .of_continuous_injective_isOpenMap (continuous_section z c) (injective_section z c) (isOpenMap_section z c)
variable (h : z ∈ (singularComplex R X).Z n) (f : EuclideanChart X (n+1)) (t : ConvexPatch f K)
def localTrivialization (p : (interior K) × PrimitiveClass z K) := localSection z p.2 p.1
include t h
lemma isOpenEmbedding_localTrivialization : IsOpenEmbedding (localTrivialization z (K := K)) := by
 apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_prod_of_discrete_right.mpr (fun c => continuous_section z c)) _ (isOpenMap_prod_of_discrete_right.mpr (fun c => isOpenMap_section z c)); rintro ⟨x, u⟩ ⟨y, v⟩ p; obtain rfl : x = y := Subtype.ext (congrArg basepoint p); have a : u = v := (PrimitiveClass.bijective_toStalk z ((complementComplex R K).quotientMap.cycles h) t (interior_subset x.prop)).1 ((mk_eq_iff z).1 p); rw [a]
lemma range_localTrivialization : range
    (localTrivialization z (K := K)) = basepoint ⁻¹' interior K := by
 ext x; constructor; rintro ⟨⟨x, a⟩, rfl⟩; exact x.prop
 cases x with
 | mk x u => intro p; change x ∈ interior K at p; obtain ⟨c, e⟩ := (PrimitiveClass.bijective_toStalk z ((complementComplex R K).quotientMap.cycles h) t (interior_subset p)).2 u; exact ⟨(⟨x, p⟩, c), (mk_eq_iff z).2 e⟩
lemma isEvenlyCovered_projection {y} (w : y ∈ interior K) : IsEvenlyCovered
    (basepoint (z := z)) y (PrimitiveClass z K) := by
 let H := ((isOpenEmbedding_localTrivialization z h f t).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr (range_localTrivialization z h f t)); refine ⟨inferInstance, interior K, w, isOpen_interior, isOpen_interior.preimage (continuous_projection z), H.symm,?_⟩; intro q; obtain ⟨⟨a, c⟩, rfl⟩ := H.surjective q; rw [Homeomorph.symm_apply_apply]; rfl
omit t
include h in
lemma isCoveringMap_projection (k : HasEuclideanAtlas X (n+1)) : IsCoveringMap
    (basepoint (z := z)) := by
 intro x; obtain ⟨f, t⟩ := k x; obtain ⟨U, u, p, _⟩ := ConvexPatch.exists_near _ t univ_mem; exact (isEvenlyCovered_projection z h f u (mem_interior_iff_mem_nhds.mpr p)).to_isEvenlyCovered_preimage
end PrimitiveGerms
end
end AlgebraicTopology.LocalHomology

end

end OAI
