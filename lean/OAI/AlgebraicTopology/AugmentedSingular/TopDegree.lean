module

public import OAI.AlgebraicTopology.AugmentedSingular.LocalOrientations

namespace OAI

@[expose] public section

/-!
Local orientation classes determine homology in the top two degrees.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.LocalHomology
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension LinearMap
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X]
 {K : Set X} {x y : X} {n m : ℕ} {z : ChainGroup k X n}

abbrev relativeToEmpty (X : Type v) [TopologicalSpace X] : (chain k X).Hom
    (relativeComplex k (Set.univ : Set X)) := (awayFrom k (Set.univ : Set X)).quotientMap
lemma eq_zero_of_empty_support {y : ChainGroup k X n} (h : 0<n)
    (e : y ∈ (awayFrom k Set.univ).S) : y = 0 := by
 cases n with
 | zero => omega
 | succ n => exact (vanish_empty y).mp (by simpa only [awayFrom, compl_univ] using! e)
lemma boundary_of_relative_empty (h : 0<n) (e : (awayFrom k Set.univ).RelativeBoundary z) :
    (chain k X).IsBoundary z := by
 obtain ⟨y, H⟩ := relativeBoundary_iff_exists_primitive.mp e; exact ⟨y, sub_eq_zero.mp (eq_zero_of_empty_support h H)⟩
lemma bijective_relativeToEmpty (h : 1<n) : Bijective
    ((relativeToEmpty (k := k) X).homologyMap n) := by
 refine ⟨(relativeToEmpty X).injective_iff.mpr (fun x _ E => boundary_of_relative_empty (by omega) E), (relativeToEmpty X).surjective_iff.mpr ?_⟩
 intro y hy; obtain ⟨z, rfl⟩ := (awayFrom k (Set.univ : Set X)).exists_lift y; change (awayFrom k Set.univ).RelativeCycle z at hy
 refine ⟨z, ?_, by dsimp only [relativeToEmpty]; rw [sub_self]; exact IsBoundary.zero⟩
 cases n with
 | zero => omega
 | succ n => exact (Cycle.iff_d_eq_zero _).mpr (eq_zero_of_empty_support (by omega) (((awayFrom _ Set.univ).relativeCycle_iff _).mp hy))

variable [T2Space X] (P : EuclideanAtlas X m) [CompactSpace X]
include P
lemma vanishes_above_dimension (e : m+1<n) : (chain k X).Vanishes n := by
 rw [(relativeToEmpty (k := k) X).vanishes_iff (bijective_relativeToEmpty (by omega : 1<n)), relativeClass_vanishes]
 exact fun _ c => LocallyDetectsBoundaries.vanish (Frame.hasLocalOrientationModule P) e c (detects_compact P isCompact_univ)
lemma isBoundary_of_one_stalk {x : X} (hx : (awayFrom k Set.univ).RelativeCycle z) (h : m<n)
    (p : (awayFrom k {x}).RelativeBoundary z) [PreconnectedSpace X] :
    (awayFrom k Set.univ).RelativeBoundary z := by
 let T := {x | (awayFrom k {x}).RelativeBoundary z}
 have W : IsOpen T := by
   apply isOpen_iff_mem_nhds.mpr; intro x e; obtain ⟨V, v, l, w⟩ := relativeBoundary_on_nhds (x := z) e; exact mem_of_superset (v.mem_nhds (l (mem_singleton _))) fun x c => w.mono (complement_inclusion (singleton_subset_iff.mpr c))
 have C : IsClosed T := by
   apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr; intro x e
   refine mem_of_superset ((P.isOpen_patch x).mem_nhds (P.mem_openPatch x)) (fun y s E => e ?_)
   apply RelativeBoundary.mono (?_ : (awayFrom k (P.closedPatch x)).RelativeBoundary z) (complement_inclusion (singleton_subset_iff.mpr (P.patch_subset x (P.mem_openPatch x))))
   let p := P.orientationPatch x (k := k)
   have l := P.patch_subset x s
   have J : (awayFrom k (P.closedPatch x)).RelativeCycle z := RelativeCycle.mono hx (complement_inclusion (subset_univ _))
   apply (relativeClass_zero J).mp; apply (p.stalk_iso y l n).injective; rw [restricts, map_zero]; exact (relativeClass_zero ..).mpr E
 have l := IsClopen.eq_univ (s := T) ⟨C, W⟩ ⟨x, p⟩
 exact detects_compact P isCompact_univ z h fun x _ => (show x ∈ T from l.symm ▸ Set.mem_univ x)

variable [SimplyConnectedSpace X]
lemma vanishes_below_top_degree (e : 0<m) : (chain k X).Vanishes m := by
 intro z h
 let x := Classical.arbitrary X
 let L := (EuclideanAtlas.orientationPatch P x (k := k)).primitiveEquiv h 0
 obtain ⟨a, ha⟩ := extends_stalk P h x (toLocalHomology (P.patch_subset x (P.mem_openPatch x)) L); obtain ⟨b, B, rfl⟩ := exists_primitiveClass a; exact boundary_of_relative_empty e (relativeBoundary_iff_exists_primitive.mpr ⟨b, B⟩)

theorem bijective_top_restriction (x : X) : Bijective
    ((restrictionMap (k := k) (subset_univ {x})).homologyMap (m+1)) := by
 refine ⟨(restrictionMap _).injective_iff.mpr ?_, fun e =>?_⟩
 · intro e E h; obtain ⟨z, rfl⟩ := (awayFrom k Set.univ).exists_lift e; exact isBoundary_of_one_stalk P (x := x) E (by omega) h
 obtain ⟨a, h⟩ := extends_stalk P Cycle.zero x ((zeroTorsorEquiv (k := k) {x}).symm e)
 exact ⟨zeroTorsorEquiv Set.univ a, (zeroTorsorEquiv_restrictClass ..).symm.trans ((congrArg (zeroTorsorEquiv (k := k) {x}) h).trans (Equiv.apply_symm_apply ..))⟩

lemma bijective_orientation_map (e : 0<m) (x : X) : Bijective
    ((awayFrom k {x}).quotientMap.homologyMap (m+1)) := by
 have h : (awayFrom k {x}).quotientMap = (relativeToEmpty (k := k) X).compose (restrictionMap (subset_univ {x})) := Hom.ext _ _ fun _ _ => rfl
 rw [h, Hom.homologyMap_comp]; exact (bijective_top_restriction P x).comp (bijective_relativeToEmpty (by omega))
theorem top_homology_rank_one (e : 0<m) : Nonempty (augmentedHomology k X (m+1) ≃ₗ[k] k) := by
 let x := Classical.arbitrary X; exact ((Frame.hasLocalOrientationModule P (k := k) x).rank_one).map (fun L => (Hom.equiv _ (bijective_orientation_map P e x)).trans L)
end AlgebraicTopology.AugmentedSingular.LocalHomology

end

end

end OAI
