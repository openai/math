module

public import OAI.AlgebraicTopology.HomotopySphere.AcyclicPuncture

/-! Retraction onto the exterior of a coordinate ball and extension of homotopies from that exterior. -/

namespace OAI

@[expose] public section
/-!
# Collapse exterior of a coordinate ball. Part I

Retraction of punctured manifold to outer, use compact-map null to thereby get a contraction.
RadialExpansion provides homotopy of whole X extending motion to the ball.
-/
namespace AlgebraicTopology.HomotopySphere
open Function Set Filter Topology TopologicalSpace Metric
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X]
open LocalHomology SingularChains SingularChains.Chains RelativeChains SimplexHomotopy SimplexHomotopy.SkeletalHomotopy
namespace BallChart
variable (s : BallChart X)

abbrev openUnitBall : Set fourSpace := ball 0 1
abbrev closedUnitBall : Set fourSpace := closedBall 0 1
abbrev closedBallImage := s.f '' closedUnitBall
abbrev interiorImage := s.f '' openUnitBall
abbrev exterior := (s.interiorImage)ᶜ
abbrev closedBallHomeomorph : closedUnitBall≃ₜ (↥s.closedBallImage) :=
    s.openEmbedding.isEmbedding.homeomorphImage closedUnitBall
omit [T2Space X] in
lemma closedBallHomeomorph_apply (y : closedUnitBall) :
    (s.closedBallHomeomorph y).val = s.f y.val := rfl
omit [T2Space X] in
lemma mem_interior_iff {x} :
    s.f x ∈ s.interiorImage ↔ ‖x‖<1 := by rw [interiorImage, s.openEmbedding.injective.mem_set_image]; exact mem_ball_zero_iff
omit [T2Space X] in
lemma mem_exterior_iff {x} : s.f x ∈ s.exterior ↔ 1 ≤ ‖x‖ :=
    (not_congr (mem_interior_iff s)).trans not_lt
omit [T2Space X] in
lemma exterior_subset_puncture :
    s.exterior ⊆ s.puncture := by intro x k v; obtain rfl : x = s.f 0 := v; exact k (mem_image_of_mem _ (mem_ball_self zero_lt_one))
omit [T2Space X] in
lemma interior_subset_closedBall : s.interiorImage ⊆ s.closedBallImage :=
    image_mono ball_subset_closedBall
omit [T2Space X] in
lemma closedBall_union_exterior : s.closedBallImage ∪ s.exterior = univ :=
    eq_univ_of_forall (fun x => by by_cases t : x ∈ s.interiorImage; exact Or.inl (s.interior_subset_closedBall t); exact Or.inr t)
lemma isClosed_image : IsClosed s.closedBallImage :=
    (isCompact_closedBall (x := 0) (r := 1) |>.image s.openEmbedding.continuous).isClosed
omit [T2Space X] in
lemma isOpen_interior : IsOpen s.interiorImage := s.openEmbedding.isOpenMap openUnitBall isOpen_ball
omit [T2Space X] in
lemma isClosed_exterior : IsClosed s.exterior := s.isOpen_interior.isClosed_compl
omit [T2Space X] in
lemma exterior_nonempty (s : BallChart X) :
    s.exterior.Nonempty := by obtain ⟨x, h⟩ := (NormedSpace.sphere_nonempty.mpr  (zero_le_one (α := ℝ)) : (sphere (0 : fourSpace) 1).Nonempty); exact ⟨s.f x, (mem_exterior_iff ..).2 (by rw [mem_sphere_zero_iff_norm] at h; rw [h])⟩
-- retraction itself. two pieces in puncture covered by sets s.exterior, s.closedBallImage.Trav.Top. No homotopy required here.
lemma exists_retraction : ∃ f : C(s.puncture, s.exterior), ∀ x :
    s.exterior, f ⟨x.val, s.exterior_subset_puncture x.prop⟩ = x := by
 let U : Set s.puncture := subtypePreimage s.exterior s.puncture; let V : Set s.puncture := subtypePreimage s.closedBallImage s.puncture; have p : V ∪ U = univ := eq_univ_of_forall (fun x => show x.val ∈ s.closedBallImage ∪ s.exterior from s.closedBall_union_exterior ▸ mem_univ _); let T : C(U, s.exterior) := ⟨nestedSubtypeHomeomorph s.exterior_subset_puncture, (nestedSubtypeHomeomorph ..).continuous⟩
 let k (x : V) : fourSpace := (s.closedBallHomeomorph.symm (⟨x.val.val, x.prop⟩ : s.closedBallImage)).val
 have H (x : V) : s.f (k x) = x.val.val := (s.closedBallHomeomorph_apply _).symm.trans (congrArg Subtype.val (s.closedBallHomeomorph.apply_symm_apply ..))
 have i (x : V) : ‖k x‖ ≠ 0 := fun y => x.val.prop (show x.val.val = s.f 0 from H x ▸ (congrArg s.f (norm_eq_zero.mp y)))
 have L : Continuous k := by unfold k; fun_prop
 let y : C(V, s.exterior) := ⟨fun x => ⟨s.f (‖k x‖⁻¹ • k x), (s.mem_exterior_iff).2 (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (i x)])⟩, Continuous.subtype_mk (s.openEmbedding.continuous.comp (((L.norm).inv₀ i).smul L)) _⟩
 have W (x : s.puncture) (v : x ∈ V) (t : x ∈ U) : y ⟨x, v⟩ = T ⟨x, t⟩ := by
   let X' : V:=⟨x,v⟩; have a : 1≤ ‖k X'‖:= s.mem_exterior_iff |>.1 ((show s.f (k X')=x.val from H _ ) ▸ t) -- t is coer?
   have b : ‖k X'‖ ≤ 1 := (mem_closedBall_zero_iff).mp (s.closedBallHomeomorph.symm (⟨x.val, v⟩ : s.closedBallImage)).prop; apply Subtype.ext; change s.f (‖_‖⁻¹ • k X') = x.val; rw [le_antisymm b a, inv_one, one_smul]; exact H _
 obtain ⟨F, v, t⟩ := paste_closed (U := V) (s.isClosed_image.preimage continuous_subtype_val) (s.isClosed_exterior.preimage continuous_subtype_val) p y T W; exact ⟨F, fun x => t (⟨⟨x, s.exterior_subset_puncture x.prop⟩, x.prop⟩ : U)⟩
-- later moving in X.Once contraction.
namespace Round
local notation "S" => (SingularChains.Chains.incl closedUnitBall) ⁻¹' sphere 0 1
lemma mem_sphere_iff (x : ↥closedUnitBall) : x ∈ S ↔ ‖x.val‖= 1 := mem_sphere_zero_iff_norm
def radius : C(closedUnitBall, ℝ) := ⟨fun x => ‖x.val‖, by fun_prop⟩
def sphereExpansion : RadialExpansion S := by
 have h (x : expansionDomain radius) :‖x.val.2 • x.val.1.val‖= x.val.2*radius x.val.1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]; rfl; exact zero_le_one.trans x.prop.1
 refine ⟨radius,fun x=> mem_closedBall_zero_iff.mp x.prop, fun x=> norm_nonneg x.val, Set.ext mem_sphere_iff, ⟨fun x=> ⟨_, mem_closedBall_zero_iff.mpr ((h x).trans_le x.prop.2)⟩, by fun_prop⟩, fun x=> Subtype.ext (one_smul ℝ _),h⟩ -- implicit incomplete type norm infer?
open RadialExpansion
omit [T2Space X] in
lemma exterior_iff_boundary (x : s.closedBallImage) :
    x.val ∈ s.exterior ↔ s.closedBallHomeomorph.symm x ∈ S := by
 obtain ⟨x, rfl⟩ := s.closedBallHomeomorph.surjective x; rw [Homeomorph.symm_apply_apply, s.closedBallHomeomorph_apply, s.mem_exterior_iff, mem_sphere_iff]; exact ⟨fun t => le_antisymm (mem_closedBall_zero_iff.mp x.prop) t, fun t => t.ge⟩
def chartExpansion : RadialExpansion (subtypePreimage s.exterior s.closedBallImage) :=
    RadialExpansion.pull s.closedBallHomeomorph.symm sphereExpansion (Set.ext fun x => exterior_iff_boundary s x)
end Round
-- HEP used only for shell in ball. outside already fixed. No big classification assumption.
variable {Z : Type*} [TopologicalSpace Z]
lemma homotopy_extension (T : C(X, Z)) (F : C(I×s.exterior, Z))
    (p : ∀ x : s.exterior, F (0, x) = T x.val) : ∃ H : C(I × X, Z),
    (∀ x : X, H (0, x) = T x) ∧ ∀ i : I,∀ x : s.exterior, H (i, x.val) = F (i, x) := by
 let A := subtypePreimage s.exterior s.closedBallImage; let f (x : I× A) := F (x.1, ⟨x.2.val.val, x.2.prop⟩); obtain ⟨g, b, k⟩ := (Round.chartExpansion s).extend_homotopy (T.comp (incl s.closedBallImage)) ⟨f, by unfold f; fun_prop⟩ (fun x => (p ⟨x.val.val, x.prop⟩).symm)
 let U : Set (I × X) := Prod.snd ⁻¹' s.closedBallImage; let V:Set (I ×X):= Prod.snd ⁻¹' s.exterior; let a (x:U) := g (x.val.1,⟨x.val.2,x.prop⟩); let u (x:V) := F (x.val.1,⟨x.val.2,x.prop⟩); have j : U∪V=Set.univ:= by rw [← preimage_union]; simp [s.closedBall_union_exterior] -- `unfold` needed
 obtain ⟨H, c, v⟩ := paste_closed (s.isClosed_image.preimage continuous_snd) (s.isClosed_exterior.preimage continuous_snd) j ⟨a, by unfold a; fun_prop⟩ ⟨u, by unfold u; fun_prop⟩ (fun x y h => k (show I × A from (x.1, ⟨⟨x.2, y⟩, h⟩))); refine ⟨H,?_, fun i x => v (⟨(i, x.val), x.prop⟩ : V)⟩; intro x; rcases (show x ∈ s.closedBallImage ∪ s.exterior from s.closedBall_union_exterior ▸ mem_univ _) with l|l; exact (c (⟨(0, x), l⟩ : U)).trans (b _); exact (v (⟨(0, x), l⟩ : V)).trans (p _)
-- actual contraction exterior; sufficient for factoring close.SmoothSectionAt.
variable (h : LocalHomology.HasEuclideanAtlas X (3+1))
variable [CompactSpace X] [SecondCountableTopology X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable (t : ∀ i, i+1 ≠ 4 → Subsingleton (Homology ℤ X (i+1)))
include h t
theorem exterior_contracts (p : s.exterior) : Nonempty (Chains.ContractionTo p) := by
 have : CompactSpace (↥s.exterior) := isCompact_iff_compactSpace.mp s.isClosed_exterior.isCompact; obtain ⟨F, v⟩ := s.exists_retraction; let y := ContinuousMap.inclusion s.exterior_subset_puncture; have H (x : s.exterior) : F (y x) = x := v x; have k := (ContinuousMap.Homotopic.refl F).comp (s.maps_to_puncture_nullHomotopic h t (y p) y); change ContinuousMap.Homotopic _ _; rwa [show F.comp y = .id _ from ContinuousMap.ext H, show F.comp (.const _ (y p)) = (.const _ p : C(s.exterior, s.exterior)) from ContinuousMap.ext (fun _ => H _)] at k
end BallChart
end
end AlgebraicTopology.HomotopySphere

end

end OAI
