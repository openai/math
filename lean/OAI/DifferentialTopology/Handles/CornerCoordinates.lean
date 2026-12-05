module

public import OAI.DifferentialTopology.Handles.TorusCoordinates

/-! Local coordinates for the two circles at a corner. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I : Type} {V W : Set complexTwoSpace}

/-- The germs needed by AmbientTowerDomain. -/
structure CornerTorusCondition {V : Set complexTwoSpace} (a : I → Collar V)
    (χ : I → ambientSelfMap) : Prop where
 admissibleSquare:∀ᶠr in 𝓝[>] 0,
   ∀ i, DiffeoOn (χ i) (puncturedBidisk r) ∧
    ∀ x ∈ puncturedBidisk r, χ i x ∈ V ∧
       (χ i x ∈ collarUnion a ↔ PositiveRays x) ∧
       (PositiveRays x → χ i x ∈ (a i).interiorSupport)
 intersects:∀ᶠr in 𝓝[>] 0,Pairwise (Disjoint on fun i=>χ i '' puncturedBidisk r)
 avoidsCompact :∀ K ⊆ V, IsCompact K →
    ∀ᶠr in 𝓝[>] 0,∀i, Disjoint (χ i '' puncturedBidisk r) K

variable {a : I → Collar V} {χ : I → ambientSelfMap}
open TorusSquare

namespace CornerTorusCondition
variable (c : CornerTorusCondition a χ)
include c
lemma exists_simultaneous_torusCharts
   (e : collarUnion a ⊆ W) (l :∃ K ⊆ V, IsCompact K ∧ W ⊆ collarUnion a ∪ K)
   (b :∀ i, (a i).interiorSupport ⊆ regularLocus W) :
    ∃ h : ℝ, 0<h ∧ Pairwise (Disjoint on fun i => χ i '' puncturedBidisk h) ∧
        ∀ i, TorusChart V W (a i).interiorSupport (χ i) h := by

 obtain ⟨K, u, k, m⟩ := l
 obtain ⟨h, v, d, q, s⟩ := (c.admissibleSquare.and (c.intersects.and
    ((c.avoidsCompact K u k).and (self_mem_nhdsWithin (s:=_) : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t)))).exists
 refine ⟨h, s, d, fun i =>
    ⟨(v i).1, fun _ z => ((v i).2 _ z).1,
     fun x t => Iff.trans ?_ ((v i).2 _ t).2.1,
     fun _ z => ((v i).2 _ z).2.2, b _⟩⟩
 exact ⟨fun y => Or.resolve_right (m y)
      (disjoint_left.mp (q i) <| mem_image_of_mem _ t),
    fun j => e j⟩

variable {J : Type}[Finite I][Finite J]
lemma exists_tori_disjoint_of_compact (o : IsOpen V) (y : InessentialIn V V)
   (e : collarUnion a ⊆ W) (l :∃ K ⊆ V, IsCompact K ∧ W ⊆ collarUnion a ∪ K)
   (r : IsOpen (V\W)) (z : LiftsMeridians (V\W) V)
   (b :∀ i, (a i).interiorSupport ⊆ regularLocus W)
   {L : Set complexTwoSpace} (d : IsCompact L) (g : L ⊆ V)
   (m : J → I) :
    ∃ D : J → twoTorus → complexTwoSpace, TorusFillings V W D ∧
       ∀ j, torusCenter (D j) ∈ (a (m j)).interiorSupport ∧ Disjoint (torusImage (D j)) L := by
 obtain ⟨h, h0, f, s⟩ := c.exists_simultaneous_torusCharts e l b

 choose K a' q t using fun i => transport_on_outer_torus (s i) y z h0
 obtain ⟨u, x, (i : 0<u), j⟩ :=
     ((c.avoidsCompact _ (union_subset ((iUnion_subset a').trans sdiff_subset) g)
        ((isCompact_iUnion q).union d)).and
       ((show ∀ᶠr:ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin).and
       (Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds h0)))).exists
 obtain ⟨δ, n, v⟩ := exists_distinct_representatives finite_univ (s := (univ : Set J))
   (fun _ _ => Ioo_infinite i) finite_empty
 have k j := (v j trivial).1
 have p j := Ioo_subset_Ioo_right (show u ≤ h from by linarith) (k j)
 let D (j : J) := torusMap (χ (m j)) (δ j) (δ j)
 have R (j) : torusImage (D j) ⊆ χ (m j) '' puncturedBidisk h := torusImage_subset_chartImage (p j)
 have eD (j) : Disjoint (torusImage (D j)) ((⋃i, K i) ∪ L) := (x _).mono_left (torusImage_subset_chartImage (k j))
 refine ⟨D, ⟨o, r, y, fun j => puncturedSquareData (s _) (p j),?_,?_⟩,
      fun j => ⟨torusCenter_mem (s _) (p j), (eD j).mono_right subset_union_right⟩⟩

 · intro p' q' w
   by_cases e : m p'= m q'
   · dsimp [onFun, D]
     rw[e]; exact disjoint_tori_of_distinct_radii (s _) (p p') (p q') (mt (n trivial trivial) w)
   exact (f e).mono (R _) (R _)
 intro j i
 refine (t _ _ (p j) i).mono <| subset_sdiff.mpr ⟨union_subset (a' _) (shellImage_subset_complement (s _)),
    disjoint_iUnion₂_right.mpr fun k (w : j ≠ k) => disjoint_union_left.mpr
      ⟨(eD k).symm.mono_left ((subset_iUnion K _).trans subset_union_left), ?_⟩⟩
 by_cases e : m j = m k
 · rw[e]; exact shellImage_disjoint_torus (s _) (p k) (mt (n trivial trivial) w)
 exact (f e).mono shellImage_image (R _)

lemma ambientTowerDomain_of_disjoint_collars
     (o : IsOpen V) (y : InessentialIn V V)
     (a1 : Pairwise (Disjoint on fun i => (a i).support)) : AmbientTowerDomain a :=
 ⟨o, y, a1, fun _ h w r u a _ b t _ _ => c.exists_tori_disjoint_of_compact o y h w r u a b t⟩
end CornerTorusCondition

end DifferentialTopology.Handles

end

end

end OAI
