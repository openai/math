module

public import OAI.AlgebraicTopology.AugmentedSingular.CompactPatches
public import Mathlib.Analysis.Normed.Module.Connected

namespace OAI

@[expose] public section

/-!
Extending local orientation results from compact chart patches to finite unions.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.LocalHomology
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X] [T2Space X]
 {K L M : Set X} {n m : ℕ} {x : ChainGroup k X n}

-- chart locales
abbrev EuclideanAtlas (X : Type v) [TopologicalSpace X] (m : ℕ) : Prop :=
    ∀ x : X, ∃ f : C(EuclideanSpaceModel m, X), IsOpenEmbedding f ∧ x ∈ Set.range f

namespace Frame
variable {f : C(EuclideanSpaceModel m, X)} (F : IsOpenEmbedding f)
include F
lemma orientationPatch_image {A : Set (EuclideanSpaceModel m)} (p : Convex ℝ A)
    (e : IsCompact A) (a : A.Nonempty) : OrientationPatch k m (f '' A) := by
 apply map_orientationPatch F (e.image F.continuous) (image_subset_range _ _); rw [Set.preimage_image_eq _ F.injective]; exact orientationPatch_convex A p a e
omit F in
lemma hasLocalOrientationModule (D : EuclideanAtlas X m) : HasLocalOrientationModule k X m := by
 intro x; obtain ⟨f, F, y, rfl⟩ := D x
 have P : OrientationPatch k m (f '' {y}) := orientationPatch_image F (convex_singleton y) (isCompact_singleton) (singleton_nonempty _)
 rw [image_singleton] at P; exact P.local_rank_one

omit [T2Space X] in
lemma exists_patch_subset {x : X} (p : x ∈ Set.range f) {O : Set X} (u : O ∈ 𝓝 x) : ∃
    (y : EuclideanSpaceModel m) (r : ℝ), 0<r ∧ f y = x ∧
    (f '' closedBall y r) ⊆ O := by
 obtain ⟨y, rfl⟩ := p
 obtain ⟨r, E, G⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (F.continuous.continuousAt.preimage_mem_nhds u)
 exact ⟨y, r, E, rfl, image_subset_iff.mpr G⟩
omit [T2Space X] in
lemma center_mem_interior {r : ℝ} {y : EuclideanSpaceModel m} (e : 0<r) : f y ∈ interior
    (f '' closedBall y r) :=
 (interior_maximal (image_mono ball_subset_closedBall) (F.isOpenMap _ isOpen_ball))
      (Set.mem_image_of_mem _ (mem_ball_self e))

-- union induction with arbitrary family closed under intersections
omit F in
theorem finite_union_induction {ι : Type*} {m : ℕ} (D : HasLocalOrientationModule k X m)
    (R : Set X → Prop) (b : ∀ {K L}, R K → R L → R (K ∩ L))
 (o : ∀ {K}, R K → IsCompact K) (r : ∀ {K}, R K → LocallyDetectsBoundaries k m K) (s : Finset ι) : ∀ f : ι → Set X, (∀ i ∈ s, R (f i)) → LocallyDetectsBoundaries k m (⋃ i ∈ s, f i) := by
 classical
 induction s using Finset.induction with
 | empty => simp only [Finset.notMem_empty, IsEmpty.forall_iff, iUnion_of_empty, iUnion_empty]; exact fun _ _ => LocallyDetectsBoundaries.empty
 | insert i s is ih =>
   intro f e; have I := e i (Finset.mem_insert_self ..); have J : ∀ j ∈ s, R (f j) := fun j l => e j (Finset.mem_insert_of_mem l)
   rw [Finset.set_biUnion_insert]
   intro n z W Q; exact LocallyDetectsBoundaries.union D (o I).isClosed (Finset.isCompact_biUnion _ (fun i p => o (J i p))).isClosed (r I) (ih f J) (by
       rw [inter_iUnion₂]; exact ih (fun j => f i ∩ f j) (fun j p => b I (J j p))) z W Q

lemma detects_boundaries (D : HasLocalOrientationModule k X m) (e : IsCompact K)
    (p : K ⊆ Set.range f) : LocallyDetectsBoundaries k m K := by
 intro i z k' h
 have W (x : K) : ∃ V : Set (EuclideanSpaceModel _), x.val ∈ interior (f '' V) ∧ IsCompact V ∧ Convex ℝ V ∧ (awayFrom k (f '' V)).RelativeBoundary z := by
   obtain ⟨U, A, B, C⟩ := relativeBoundary_on_nhds (h x x.2)
   obtain ⟨y, r, hr, yx, b⟩ := exists_patch_subset F (p x.2) (A.mem_nhds (B (mem_singleton _)))
   exact ⟨closedBall y r, yx ▸ center_mem_interior F hr, isCompact_closedBall _ _, convex_closedBall _ _, C.mono (complement_inclusion b)⟩
 choose V H IC UX EX using W
 obtain ⟨S, VV⟩ := e.elim_finite_subcover (fun x => interior (f '' V x)) (fun _ => isOpen_interior) (fun x p => mem_iUnion.mpr ⟨(⟨x, p⟩ : K), H _⟩)
 have U : K ⊆ ⋃ i ∈ S, f '' V i := fun x hx => by
   obtain ⟨i, hi, H⟩ := mem_iUnion₂.mp (VV hx); exact mem_iUnion₂.mpr ⟨i, hi, interior_subset H⟩
 let R (A : Set X) := ∃ V : Set _, A = f '' V ∧ IsCompact V ∧ Convex ℝ V
 refine RelativeBoundary.mono (?_ : (awayFrom k (⋃ i ∈ S, f '' V i)).RelativeBoundary z) (complement_inclusion U)
 refine finite_union_induction D R ?_ ?_ ?_ S (fun i => f '' V i) (fun i _ => ⟨V i, rfl, IC _, UX _⟩) z k' ?_
 · rintro K L ⟨A, rfl, C, x⟩ ⟨B, rfl, d, y⟩; exact ⟨A ∩ B, (image_inter F.injective).symm, C.inter d, x.inter y⟩
 · rintro K ⟨A, rfl, C, p⟩; exact C.image f.continuous
 · rintro K ⟨V, rfl, C, p⟩; rcases V.eq_empty_or_nonempty with rfl|V; exacts [by rw [image_empty]; exact LocallyDetectsBoundaries.empty, (orientationPatch_image F p C V).above]
 intro x u; obtain ⟨i, hi, v⟩ := mem_iUnion₂.mp u; exact (EX i).mono (complement_inclusion (singleton_subset_iff.mpr v))
end Frame
open _root_.OAI.AlgebraicTopology.AugmentedSingular.LocalHomology.Frame
lemma detects_compact (p : EuclideanAtlas X m) (E : IsCompact K) :
    LocallyDetectsBoundaries k m K := by
 have D : HasLocalOrientationModule k X m := hasLocalOrientationModule p
 choose f J H using fun x : K => p x
 let V (x : K) := f x '' closedBall (Classical.choose (H x)) 1
 obtain ⟨S, VV⟩ := E.elim_finite_subcover (fun x => interior (V x)) (fun _ => isOpen_interior) (fun x hx => by
     let w : K := ⟨x, hx⟩; exact mem_iUnion.mpr ⟨w, (show (w : X) ∈ interior (V w) from (H w).choose_spec ▸ center_mem_interior (J w) zero_lt_one)⟩)
 let B (x : K) := K ∩ V x
 have C : K =⋃ x ∈ S, B x := by
   rw [show B = fun x => K ∩ V x from rfl,← inter_iUnion₂]; apply (Set.inter_eq_self_of_subset_left ?_).symm
   intro x h; obtain ⟨i, hi, H⟩ := mem_iUnion₂.mp (VV h); exact mem_iUnion₂.mpr ⟨i, hi, interior_subset H⟩
 let Q (A : Set X) := IsCompact A ∧ ∃ f : C(EuclideanSpaceModel m, X), IsOpenEmbedding f ∧ A ⊆ Set.range f
 suffices H : LocallyDetectsBoundaries k m (⋃ x ∈ S, B x) from congrArg (LocallyDetectsBoundaries k m) C ▸ (@H)
 intro n z N Z; refine finite_union_induction D Q ?_ (fun {_} v => v.1) ?_ S B (fun i p => ?_) z N Z
 · rintro K L ⟨v, f, J, H⟩ ⟨u,-⟩; exact ⟨v.inter u, f, J, inter_subset_left.trans H⟩
 · rintro K ⟨v, f, J, H⟩; exact detects_boundaries J D v H
 exact ⟨E.inter ((isCompact_closedBall ..).image (f i).continuous), f i, J _, inter_subset_right.trans (image_subset_range ..)⟩

end AlgebraicTopology.AugmentedSingular.LocalHomology

end

end

end OAI
