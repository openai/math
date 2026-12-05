module

public import OAI.AlgebraicTopology.LocalHomology.Stalks

namespace OAI

@[expose] public section
/-!
Relative primitives and their restrictions.
-/
namespace AlgebraicTopology.LocalHomology
open Set Function Topology Filter TopologicalSpace Metric SingularChains Chains Rel
open RelativeChains
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] {K L U : Set X} {x : X} {n : ℕ}

def PrimitiveClass (z : Chains R X n) (K : Set X) :=
    {l : Chains R X (n+1) ⧸ boundaries R K (n+1) // ∃ c, IsPrimitive K z c ∧ (boundaries R K _).mkQ c = l}
namespace PrimitiveClass
variable (z : Chains R X n)
-- view only the fibre as discrete
instance (K) : TopologicalSpace (PrimitiveClass z K) := ⊥
instance (K) : DiscreteTopology (PrimitiveClass z K) := ⟨rfl⟩
def ofPrimitive (K) (y : Chains R X (n+1)) (h : IsPrimitive K z y) : PrimitiveClass z K :=
    ⟨(boundaries R K _).mkQ y, y, h, rfl⟩
lemma exists_representative (c : PrimitiveClass z K) :
    ∃ x h, ofPrimitive z K x h = c := by obtain ⟨x, h, e⟩ := c.property; exact ⟨x, h, Subtype.ext e⟩
lemma equal_iff (x y : Chains R X (n+1)) (h : IsPrimitive K z x) (t : IsPrimitive K z y) :
    ofPrimitive z K x h = ofPrimitive z K y t ↔ x-y ∈ boundaries R K (n+1) :=
    Subtype.ext_iff.trans (Submodule.Quotient.eq _)

def restrictClass (p : L ⊆ K) (x : PrimitiveClass z K) : PrimitiveClass z L :=
     ⟨Submodule.mapQ _ (boundaries R L _) LinearMap.id (fun _ t => boundaries_antitone p t) x.val, by obtain ⟨x, h, rfl⟩ := exists_representative z x; exact ⟨x, restrict_primitive p h, rfl⟩⟩
lemma restrict_class_of_chain (p : L ⊆ K) (x h) : restrictClass z p
    (ofPrimitive z K x h) = ofPrimitive z L x (restrict_primitive p h) := rfl
lemma restriction_comp (a : U ⊆ L) (b : L ⊆ K) (x) : restrictClass z a
    (restrictClass z b x) = restrictClass z
    (a.trans b) x := by obtain ⟨x, h, rfl⟩ := exists_representative z x; rw [restrict_class_of_chain, restrict_class_of_chain, restrict_class_of_chain]
abbrev toLocalHomology (p : x ∈ K) := restrictClass z (singleton_subset_iff.mpr p)
lemma exists_primitive (l : z ∈ cycles R K n) (w : Subsingleton (relativeHomology R Kᶜ n)) :
    ∃ x, IsPrimitive K z x := by
 obtain ⟨y, t⟩ := (mem_boundaries_iff _).1 ((void_iff ..).1 w l); exact ⟨y, (complementChains R K n).neg_mem_iff.mp (by rwa [neg_sub])⟩
lemma stalk_nonempty [T1Space X] (k : HasEuclideanAtlas X (n+1))
    (e : z ∈ (singularComplex R X).Z n) (x : X) : Nonempty (PrimitiveClass z {x}) := by
 obtain ⟨y,t⟩:= exists_primitive z ((complementComplex R {x}).quotientMap.cycles e) (HomologyAt.vanishes_elsewhere _ k x n (by omega)); exact ⟨ofPrimitive _ _ _ t⟩ -- ..
-- level-map lift of units
lemma pull (p : L ⊆ K) (u : Surjective ((Subcomplex.extend (subcomplex_mono (R := R) (compl_subset_compl.mpr p))).homologyMap (n+1)))
    (x : Chains R X (n+1)) (e : x ∈ cycles R L (n+1)) : ∃ y ∈ cycles R K (n+1), y-x ∈ boundaries R L (n+1) := by
 let l := complementComplex R L; obtain ⟨b, a, t⟩ := (ChainMap.sur_H _ _).1 u (quotientMap R L (n+1) x) e; obtain ⟨y, rfl⟩ := (complementComplex R K).shortExact.sur _ b; refine ⟨y, a,?_⟩; change quotientMap R L (n+1) _ ∈ l.quotientComplex.boundarySubmodule (n+1); erw [map_sub]; exact t
lemma bijective_toStalk [T2Space X] (e : z ∈ cycles R K n) {f : EuclideanChart X (n+1)}
    (A : ConvexPatch f K) {x : X} (p : x ∈ K) : Bijective (toLocalHomology z p) := by
 obtain ⟨P, t, h, rfl⟩ := A.exists_compact_convex; rcases p with ⟨x, i, rfl⟩; have b : {(f.val x)} ⊆ f.val '' P := singleton_subset_iff.mpr (mem_image_of_mem _ i); have w := HomologyAt.quasiIso_restrict_point R f t h i (compl_subset_compl.mpr b); constructor
 · intro a z' v; obtain ⟨y, k, rfl⟩ := exists_representative z a; obtain ⟨y', k', rfl⟩ := exists_representative z z'; unfold toLocalHomology at v; rw [restrict_class_of_chain, restrict_class_of_chain] at v; exact (equal_iff ..).2 (RelativeChains.localize_at_point (f.val x) _ (mem_image_of_mem _ i) w (y-y') (difference_mem_cycles _ k k') ((equal_iff z y y' (restrict_primitive b k) (restrict_primitive b k')).1 v))
 intro a; obtain ⟨y, c, rfl⟩ := exists_representative z a; have : Subsingleton (relativeHomology R ({f.val x}ᶜ : Set X) n) := by have := Suspension.rel_else R n n (by omega); exact (HomologyAt.chartEquiv R f x n).injective.subsingleton
 obtain ⟨d,e⟩:= exists_primitive z e (w n).1.subsingleton; obtain ⟨p,h',l⟩:= pull b (w _).2 (y-d) (difference_mem_cycles _ c (restrict_primitive b e)); have t : IsPrimitive (f.val '' P) z (p+d) := relative_boundary_congr _ (show p+d-d∈ cycles R _ _ by rwa [add_sub_cancel_right]) e; refine ⟨ofPrimitive _ _ _ t,?_⟩; unfold toLocalHomology; rw [restrict_class_of_chain,equal_iff,show p+d-y=p-(y-d) by abel]; exact l

lemma compatible {x y : PrimitiveClass z K} [T2Space X] (k : HasEuclideanAtlas X (n+1))
    (v : IsCompact K) (e : ∀ p, ∀ h : p ∈ K, toLocalHomology z h x = toLocalHomology z h y) : x = y := by
 obtain ⟨x, h, rfl⟩ := exists_representative z x; obtain ⟨y, t, rfl⟩ := exists_representative z y; apply (equal_iff ..).2; refine HomologyAt.detects_compact R k v n le_rfl _ (difference_mem_cycles _ h t) ?_; intro p a; exact (equal_iff z x y (restrict_primitive (singleton_subset_iff.mpr a) h) (restrict_primitive (singleton_subset_iff.mpr a) t)).1 (e p a)
lemma glue (p : IsClosed K) (q : IsClosed L) (x : PrimitiveClass z K) (y : PrimitiveClass z L)
    (e : restrictClass z (show K ∩ L ⊆ K from inter_subset_left) x = restrictClass z inter_subset_right y) : ∃ a : PrimitiveClass z (K ∪ L), restrictClass z subset_union_left a = x ∧ restrictClass z subset_union_right a = y := by
 obtain ⟨x, h, rfl⟩ := exists_representative z x; obtain ⟨y, t, rfl⟩ := exists_representative z y; rw [restrict_class_of_chain, restrict_class_of_chain, equal_iff] at e; obtain ⟨b, v, w, k⟩ := glue_primitives K L p q h t e; refine ⟨ofPrimitive z _ _ v,?_,?_⟩ <;> rw [restrict_class_of_chain, equal_iff] <;> assumption
end PrimitiveClass
end
end AlgebraicTopology.LocalHomology

end

end OAI
