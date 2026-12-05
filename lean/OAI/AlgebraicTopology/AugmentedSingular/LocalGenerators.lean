module

public import OAI.AlgebraicTopology.AugmentedSingular.RadialProjection

/-! A compact convex patch in a Euclidean chart detects local orientation classes. -/

namespace OAI

@[expose] public section

/-!
# Local homology on charts restricted to position of shells

`relativeComplex` standard relative homology complex. Use for bearing of point-lift coherence.
Convention STILL shifted by one: computes ordinary degree `n-1` at slot n if n>0.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.LocalHomology
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension
open scoped unitInterval
universe u v w
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L M : Set X} {a : X} {n m : ℕ} {x : ChainGroup k X n}

abbrev awayFrom (k : Type u) [CommRing k] (K : Set X) := supportedComplex k Kᶜ
abbrev relativeComplex (k : Type u) [CommRing k] (K : Set X) := (awayFrom k K).quotientComplex
abbrev complement_inclusion (h : K ⊆ L) : ContainedIn (awayFrom k L) (awayFrom k K) :=
    contained (compl_subset_compl.mpr h)
abbrev restrictionMap (h : K ⊆ L) : Hom (relativeComplex k L) (relativeComplex k K) :=
    relativeInclusion (complement_inclusion h)
theorem restricts (hx : (awayFrom k L).RelativeCycle x) (p : K ⊆ L) :
    (restrictionMap p (k := k)).homologyMap n (relativeClass x hx) = relativeClass x
    (hx.mono (complement_inclusion p)) := rfl
lemma restrictionMap_congr (p : K ⊆ L) (q : L ⊆ M) : (restrictionMap q (k := k)).compose
    (restrictionMap p) = restrictionMap (p.trans q) := by
 apply Hom.ext; intro n x; obtain ⟨y, rfl⟩ := (awayFrom k M).exists_lift x; rfl
lemma restriction_comp (p : K ⊆ L) (q : L ⊆ M) (x : (relativeComplex k M).H n) :
    (restrictionMap p).homologyMap n ((restrictionMap q).homologyMap n x) =
    (restrictionMap (p.trans q)).homologyMap n x :=
    DFunLike.congr_fun ((Hom.homologyMap_comp (restrictionMap q) (restrictionMap p)).symm.trans (congrArg (fun s => AugmentedComplex.Hom.homologyMap s n) (restrictionMap_congr p q))) x

structure OrientationPatch (k : Type u) [CommRing k] (m : ℕ) (K : Set X) : Prop where
  local_rank_one : RankOneAt (relativeComplex k K) (m+1)
  stalk_iso : ∀ x : X, ∀ h : x ∈ K, (restrictionMap (k := k) (singleton_subset_iff.mpr h)).QuasiIso

-- number of parameters `m`. proof via punct **ambient** model since all of the domain.EuclideanSpaceModel.
lemma orientationPatch_convex (K : Set (EuclideanSpaceModel m)) (H : Convex ℝ K)
    (U : K.Nonempty) (p : IsCompact K) : OrientationPatch k m K := by
 let L (x : EuclideanSpaceModel m) (u : x ∈ K) := quasiIso_complement_inclusion (k := k) u H p.isBounded
 refine ⟨?_, fun x a => ?_⟩
 · obtain ⟨x, hx⟩ := U
   exact shift_rank_one (pair_seq Kᶜ) ((Hom.rank_one_iff (L x hx)).mpr (Suspension.concentrated_puncture _)) fun i => Suspension.contractible_vanishes
 refine ShortExact.quasiIso_of_ladder (q := (Hom.id (chain k _))) (pair_seq (k := k) Kᶜ) (pair_seq (k := k) (punct x)) (p := AugmentedSingular.mapChains (inclusionOfSubset (complement_subset_puncture a))) ?_ ?_ (L x a) ?_
 · rw [map_comp, comp_inclusionOfSubset]; apply Hom.ext; intro _ _; rfl
 · apply Hom.ext; intro n y; rfl
 exact (Hom.id _).quasiIso_of_bijective (fun _ => ⟨fun _ _ e => e, fun x => ⟨x, rfl⟩⟩)

variable {f : C(Y, X)} (h : IsOpenEmbedding f)
-- old notation relativeComplex quotient includes preimage.H
abbrev relativeMap (f : C(Y, X)) (K : Set X) : Hom (relativeComplex k (f ⁻¹' K))
    (relativeComplex k K) := relativePushforward f Kᶜ

lemma compatibility (f : C(Y, X)) (p : K ⊆ L) :
    (restrictionMap (Set.preimage_mono (f := f) p)).compose (relativeMap (k := k) f K) =
    (relativeMap f L).compose (restrictionMap p) := by
 ext n x; obtain ⟨y, rfl⟩ := (awayFrom k (f ⁻¹' L)).exists_lift x; rfl

include h
lemma excision_iso (p : IsClosed K) (w : K ⊆ Set.range f) : (relativeMap f (k := k) K).QuasiIso := by
 apply excision f h.isEmbedding (B := Kᶜ)
 rw [IsOpen.interior_eq p.isOpen_compl, IsOpen.interior_eq h.isOpen_range]; intro x _; by_cases x ∈ K; exacts [Or.inl (w ‹_›), Or.inr ‹_›]

lemma map_orientationPatch [T2Space X] (p : IsCompact K) (w : K ⊆ Set.range f)
    (c : OrientationPatch k m (f ⁻¹' K)) : OrientationPatch k m K := by
 refine ⟨(Hom.rank_one_iff (excision_iso h p.isClosed w)).mp c.local_rank_one, fun x a => ?_⟩
 obtain ⟨y, rfl⟩ := w a; let l := singleton_subset_iff.mpr a
 let d := Set.preimage_mono (f := f) l
 have e : (restrictionMap d (k := k)).QuasiIso := by
   suffices g : ∀ M : Set Y, M = {y} → ∀ z : M ⊆ f ⁻¹' K, (restrictionMap (k := k) z).QuasiIso from g _ (Set.ext fun x => h.injective.eq_iff) d
   rintro _ rfl w; exact c.stalk_iso y a
 have q := Hom.QuasiIso.comp e (excision_iso h (K := {f y}) isClosed_singleton (singleton_subset_iff.mpr (mem_range_self _)))
 rw [compatibility f l] at q
 intro n; have Q := q n; rw [Hom.homologyMap_comp] at Q; let e := excision_iso (k := k) h p.isClosed w n
 exact Function.Bijective.of_comp_iff ((restrictionMap (k := k) l).homologyMap n) e |>.mp Q
end AlgebraicTopology.AugmentedSingular.LocalHomology

end

end

end OAI
