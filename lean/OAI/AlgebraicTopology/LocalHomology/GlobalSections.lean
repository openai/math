module

public import OAI.AlgebraicTopology.LocalHomology.CoveringSpace

namespace OAI

@[expose] public section
/-!
Sections global, via simple connectivity and compact joint.
-/
namespace AlgebraicTopology.LocalHomology
open Set Function Topology Filter TopologicalSpace Metric SingularChains Chains Rel
open RelativeChains PrimitiveGerms
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] [T2Space X] {n : ℕ}
variable (z : Chains R X n) (H : HasEuclideanAtlas X (n+1)) {K L : Set X}
namespace PrimitiveClass
variable {z}
def RepresentsSection (F : C(X, PrimitiveGerms z)) {K} (a : PrimitiveClass z K) : Prop :=
    ∀ x (h : x ∈ K), ofClass z K x h a = F x
variable (F : C(X, PrimitiveGerms z))
omit [T2Space X] in
lemma represents_restriction {a : PrimitiveClass z K} (e : L ⊆ K) (h : RepresentsSection F a) : RepresentsSection F (restrictClass z e a) := fun x k => by rw [← h x (e k)]; apply (PrimitiveGerms.mk_eq_iff z).2; exact restriction_comp z _ e _
def HasRepresentative (K) := ∃ a : PrimitiveClass z K, RepresentsSection F a
include H in
lemma represented_union (a : IsCompact K) (b : IsCompact L) (p : HasRepresentative F K)
    (q : HasRepresentative F L) : HasRepresentative F (K ∪ L) := by
 obtain ⟨c, u⟩ := p; obtain ⟨d, v⟩ := q; let l : K ∩ L ⊆ K := inter_subset_left; let r : K ∩ L ⊆ L := inter_subset_right
 obtain ⟨w, t, h⟩ := glue _ a.isClosed b.isClosed c d (compatible z H (a.inter b) (fun x p => (mk_eq_iff z).1 (((represents_restriction F l u) x p).trans (((represents_restriction F r v) x p).symm))))
 refine ⟨w, fun x p =>?_⟩; rcases p with i|j
 · rw [← u x i,← t]; exact (mk_eq_iff z).2 (restriction_comp z (singleton_subset_iff.mpr i) subset_union_left w).symm
 rw [← v x j,← h]; exact (mk_eq_iff z).2 (restriction_comp z (singleton_subset_iff.mpr j) subset_union_right w).symm
include H in
lemma represented_finite_union {ι : Type*} (S : ι → Set X) (k : Finset ι)
    (a : ∀ i, IsCompact (S i)) (b : ∀ i, HasRepresentative F (S i)) : HasRepresentative F
    (⋃ i ∈ k, S i) := by
 classical
 induction k using Finset.induction with
 | empty => simp; exact ⟨ofPrimitive z ∅ 0 (by rw [IsPrimitive, complementChains, compl_empty]; exact mem_supportedIn_univ _), fun _ h => False.elim h⟩
 | insert i r h ih => rw [Finset.set_biUnion_insert]; exact represented_union H _ (a i) (r.isCompact_biUnion fun j _ => a j) (b i) ih
omit [T2Space X] in
lemma exists_stalk_value (e : ∀ x, (F x).basepoint = x) (x) : ∃ y : PrimitiveClass z
    {x}, ⟨x, y⟩ = F x := by
 specialize e x; generalize w : F x = p at *; cases p; dsimp at e; subst x; exact ⟨_, rfl⟩
include H in
lemma exists_representable_neighborhood (u : z ∈ (singularComplex R X).Z n)
    (e : ∀ x, (F x).basepoint = x) (x : X) : ∃ V :
    Set X, V ∈ 𝓝 x ∧ IsCompact V ∧ HasRepresentative F V := by
 obtain ⟨f, h⟩ := H x; obtain ⟨V, v, k, _⟩ := ConvexPatch.exists_near _ h univ_mem; obtain ⟨y, a⟩ := exists_stalk_value F e x; let j : x ∈ interior V := mem_interior_iff_mem_nhds.mpr k; obtain ⟨z', b⟩ := (bijective_toStalk z ((complementComplex R V).quotientMap.cycles u) v (interior_subset j)).2 y
 have hU : F ⁻¹' range (localSection z z') ∈ 𝓝 x := ((isOpenEmbedding_section z z').isOpen_range.preimage F.continuous).mem_nhds (show F x ∈ range (localSection z z') from ⟨⟨x, j⟩, (show localSection z z' ⟨x, j⟩ =⟨x, y⟩ from (PrimitiveGerms.mk_eq_iff z).2 b).trans a⟩)
 obtain ⟨W, s, p, w⟩ := ConvexPatch.exists_near _ h (inter_mem k hU); have angularLength : W ⊆ V := w.trans inter_subset_left
 refine ⟨W, p, s.isCompact, restrictClass z angularLength z', fun a i =>?_⟩; obtain ⟨⟨b, u'⟩, d⟩ := (w i).2; obtain rfl : b = a := (show b = (F a).basepoint from congrArg PrimitiveGerms.basepoint d).trans (e a); rw [← d]; exact (mk_eq_iff z).2 (restriction_comp z (singleton_subset_iff.mpr i) angularLength z')
include H in
theorem represented_compact (u : z ∈ (singularComplex R X).Z n) (e : ∀ x, (F x).basepoint = x)
    (k : IsCompact K) : HasRepresentative F K := by
 choose B a b c using exists_representable_neighborhood H F u e; obtain ⟨s, h⟩ := k.elim_finite_subcover (fun i => interior (B i)) (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (a x)⟩); have p : K ⊆ ⋃ i ∈ s, B i := h.trans (iUnion₂_mono fun i _ => interior_subset); obtain ⟨t, v⟩ := represented_finite_union H F B s b c; exact ⟨_, represents_restriction F p v⟩
def globalSection (z : Chains R X n) (e : PrimitiveClass z univ) : C(X, PrimitiveGerms z) :=
    ContinuousMap.comp ⟨localSection z e, continuous_section z e⟩ ⟨fun x => ⟨x, by simp⟩, by fun_prop⟩
omit [T2Space X] in
lemma globalSection_apply (e : PrimitiveClass z univ) (x) : globalSection z e x = ofClass z _ x
    (mem_univ _) e := rfl

-- the map for compact simply-connected closed space
variable [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
include H in
theorem mono (u : z ∈ (singularComplex R X).Z n) (x : X) : Bijective
    (toLocalHomology z (mem_univ x)) := by
 have L (v : PrimitiveClass z {x}) := (isCoveringMap_projection z u H).existsUnique_continuousMap_lifts (ContinuousMap.id X) x ⟨x, v⟩ rfl
 constructor
 · intro c d h; have w : globalSection z c = globalSection z d := (L (toLocalHomology z _ c)).unique ⟨globalSection_apply .., rfl⟩ ⟨(mk_eq_iff z).2 h.symm, rfl⟩; exact compatible z H isCompact_univ fun y _ => (mk_eq_iff z).1 (show PrimitiveGerms.ofClass z _ y _ _ = PrimitiveGerms.ofClass z _ y _ _ from DFunLike.congr_fun w y)
 intro v; obtain ⟨F, ⟨w, a⟩⟩ := (L v).exists; obtain ⟨c, t⟩ := represented_compact H F u (congrFun a) isCompact_univ; exact ⟨c, (mk_eq_iff z).1 ((t x (mem_univ _)).trans w)⟩
end PrimitiveClass
end
end AlgebraicTopology.LocalHomology

end

end OAI
