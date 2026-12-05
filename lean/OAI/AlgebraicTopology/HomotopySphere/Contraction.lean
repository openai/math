module

public import OAI.AlgebraicTopology.HomotopySphere.PolyhedralExtension
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Kuratowski
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Metrizable.Urysohn

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
A finite nerve approximates a compact subspace of a normed space. Neighborhood extension
transfers a contraction from the finite complex to the original map.
-/
namespace AlgebraicTopology.HomotopySphere
open Set Function Filter Topology TopologicalSpace Metric
open SingularChains SingularChains.Chains SimplexHomotopy SkeletalHomotopy FaceEmbedding
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X]
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {n : ℕ} (p : Fin (n+1) → V) (K : Set V) (r : ℝ)
abbrev SupportsNear (H : DomainSimplex n) (x : V) := ∀ i : Fin (n+1), H i ≠ 0 → p i ∈ ball x r
def nerve := {x : DomainSimplex n| ∃ y ∈ K, SupportsNear p r x y }
omit [NormedSpace ℝ V] in
lemma nerve_coveredByFaces : FaceEmbedding.CoveredByFaces (nerve p K r) := by
 rintro x ⟨y, v, h⟩; obtain ⟨k, f, a, H, b⟩ := FaceEmbedding.exists_relative_interior_face x; refine ⟨k, f, ⟨a, H.symm⟩,?_⟩; rintro _ ⟨c, rfl⟩; refine ⟨y, v, fun i t =>?_⟩; by_cases v : i ∈ range f; obtain ⟨j, rfl⟩ := v; exact h _ (by rw [H, faceMap_coord]; exact fun t => b ⟨_, t⟩); exact (t (coord_zero_of_notMem f c v)).elim
def barycentricMap (x : DomainSimplex n) := ∑ i, x i • p i
lemma continuous_barycentricMap : Continuous
    (barycentricMap p) := by apply continuous_finsetSum; intro i _; exact (((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
lemma barycentricMap_mem_ball (x : DomainSimplex n) (v : V) (t : SupportsNear p r x v) :
    barycentricMap p x ∈ ball v r := by
 unfold barycentricMap; rw [← finsum_eq_sum_of_fintype]; exact (convex_ball v r).finsum_mem (fun i => simplexSet.zero_le x i) (by rw [finsum_eq_sum_of_fintype]; exact simplexSet.sum_eq_one x) t

-- finite carrier choose
namespace Approximation
variable {K r} {p}
omit [NormedSpace ℝ V] in
lemma exists_finite_ball_cover (t : IsCompact K) (v : K.Nonempty) (r : ℝ) (h : 0<r) : ∃ n :
    ℕ,∃ p : Fin (n+1) → V, ∀ y ∈ K,∃ i, y ∈ ball (p i) r := by
 classical
 obtain ⟨x, l⟩ := v; obtain ⟨W, k⟩ := t.elim_finite_subcover (fun y : K => ball y.val r) (fun _ => isOpen_ball) (fun y p => mem_iUnion.mpr ⟨⟨y, p⟩, mem_ball_self h⟩)
 obtain ⟨p,w,e⟩:= mem_iUnion₂.mp (k l); have t : Fintype.card W ≠ 0 := (Fintype.card_pos_iff.mpr ⟨⟨p,w⟩⟩).ne'; obtain ⟨n,t⟩:= Nat.exists_eq_succ_of_ne_zero t; let F:= Fintype.equivFinOfCardEq t; refine ⟨n,fun i=> (F.symm i).val.val,fun y t=>?_⟩; obtain ⟨p,w,l⟩:= mem_iUnion₂.mp (k t); refine ⟨F ⟨p,w⟩,?_⟩; dsimp only; rw [Equiv.symm_apply_apply]; exact l -- beta
omit [NormedSpace ℝ V] in
lemma exists_nerve_map (t : IsCompact K) (h : ∀ y ∈ K,∃ i, y ∈ ball (p i) r) : ∃ f : C(K, DomainSimplex n), ∀ x : K, SupportsNear (n := n) p r (f x) x.val := by
 let : CompactSpace (↥K) := isCompact_iff_compactSpace.mp t; let U (i : Fin (n+1)) := {x : K| x.val ∈ ball (p i) r}; obtain ⟨f, u⟩ := PartitionOfUnity.exists_isSubordinate (X :=↥K) isClosed_univ U (fun i => isOpen_ball.preimage continuous_subtype_val) (fun x _ => mem_iUnion.mpr (h x.val x.prop));
 let g(x:K): DomainSimplex n:= ⟨fun i=> f i x,fun i=> f.nonneg _ _,by rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one (mem_univ x)⟩; refine ⟨⟨g,Continuous.subtype_mk (continuous_pi fun i=> (f i).continuous) _⟩,fun x i t=> Metric.mem_ball_comm.mpr ?_⟩; exact u i (subset_closure t) -- t $≠0 → support

-- approximate inclusion of K into U, returning homotopy to a map through finite-homot card
lemma approximate_by_nerve {U : Set V} (e : IsOpen U) (a : IsCompact K) (c : K.Nonempty)
    (h : K ⊆ U) : ∃ k : ℕ,∃ B : Set (DomainSimplex k), FaceEmbedding.CoveredByFaces B ∧ ∃
    (f : C(K, B)) (g : C(B, U)), Nonempty ((ContinuousMap.inclusion h).Homotopy (g.comp f)) := by
 obtain ⟨r, w, t⟩ := a.exists_thickening_subset_open e h; obtain ⟨n, p, l⟩ := exists_finite_ball_cover a c _ w; obtain ⟨f, u⟩ := exists_nerve_map a l; let y (x : DomainSimplex n) := barycentricMap p x; let B := nerve p K r; have H (v : K) : ball v.val r ⊆ U := fun x a => t (mem_thickening_iff.mpr ⟨v.val, v.prop, a⟩); let g : C(B, U) := ⟨fun x => ⟨y x.val, by have w : ∃ y ∈ K, SupportsNear p r x.val y := x.prop; obtain ⟨Z, W, k⟩ := w; exact H ⟨Z, W⟩ (barycentricMap_mem_ball p r _ _ k)⟩, by apply Continuous.subtype_mk; exact (continuous_barycentricMap p).comp continuous_subtype_val⟩; let L : C(K, B) := ⟨fun x => ⟨f x, x.val, x.prop, u x⟩, f.continuous.subtype_mk _⟩; have M (v : K) : (g (L v)).val ∈ ball v.val r := barycentricMap_mem_ball p r _ _ (u v)
 let Q (x : I× K) : U := ⟨(1-x.1.val) • x.2.val+x.1.val • (g (L x.2)).val, H x.2 (convex_ball x.2.val r (mem_ball_self w) (M x.2) (unitInterval.one_minus_nonneg _) x.1.prop.1 (by simp))⟩
 refine ⟨n, B, nerve_coveredByFaces p K r, L, g, ?_⟩
 exact ⟨{ toContinuousMap := ⟨Q, by unfold Q; fun_prop⟩
          map_zero_left x := Subtype.ext (by change (1-(0 : ℝ)) • _+(0 : ℝ) • _ = _; simp)
          map_one_left x := Subtype.ext (by change (1-(1 : ℝ)) • _+(1 : ℝ) • _ = _; simp) }⟩

-- using Sweep family; nonemptyness.Covers representative
variable (x : X)
omit [NormedSpace ℝ V] in
lemma homotopy_of_empty (f : C(K,X)) (h: K=∅) : Nonempty (f.Homotopy (ContinuousMap.const _ x)):= by subst K; have r:f=ContinuousMap.const _ x:= ContinuousMap.ext (fun v=>False.elim v.prop); exact ⟨(ContinuousMap.Homotopy.refl f).cast rfl r⟩ -- cast name
lemma exists_nullHomotopy (f : C(K, X)) (k : IsCompact K) (v : LocallyEuclidean X)
    (t : ∀ n, Nonempty (ContractionSystem x (fun _ => True) n)) : Nonempty
    (f.Homotopy (ContinuousMap.const _ x)) := by
 cases K.eq_empty_or_nonempty with
 | inl h => exact homotopy_of_empty x f h
 | inr p=> have : Nonempty X:=⟨x⟩; obtain ⟨U,w,k',F,e⟩:= LocallyEuclidean.agrees_on_domain f v k; obtain ⟨n,B,g,D,H,w⟩:= approximate_by_nerve k' k p w; -- avoid shadow w
           let Q : C(B, X) := F.comp H; let P := FaceEmbedding.exists_contraction (t n).some Q (fun _ _ => trivial) g
           have L : f.Homotopic (Q.comp D) := by have eq : f = F.comp (ContinuousMap.inclusion ‹K ⊆ U›) := ContinuousMap.ext e; rw [eq]; exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl F) w
           exact ContinuousMap.Homotopic.trans L (ContinuousMap.Homotopic.comp P (ContinuousMap.Homotopic.refl D))
end Approximation
end
-- general compact domain metrized
variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
namespace LocallyEuclidean
variable (p : LocallyEuclidean X) (x : X)
include p
theorem nullHomotopic_of_contractions
    (t : ∀ n, Nonempty (ContractionSystem x (fun _ => True) n)) (f : C(Z, X)) : Nonempty
    (f.Homotopy (ContinuousMap.const _ x)) := by
 let:= TopologicalSpace.metrizableSpaceMetric Z; let g:= kuratowskiEmbedding Z; let S:=range g; have angularLength:IsEmbedding g:= (kuratowskiEmbedding.isometry Z).isEmbedding; let h : Z ≃ₜ S := angularLength.toHomeomorph; let F:C(S,X):= f.comp ⟨h.symm,h.symm.continuous⟩; let w: C(Z,S):= ⟨h,h.continuous⟩
 have A : f = F.comp w := by apply ContinuousMap.ext; intro x; change _ = f (h.symm (h x)); rw [Homeomorph.symm_apply_apply]
 exact (A ▸ ContinuousMap.Homotopic.comp (Approximation.exists_nullHomotopy x F (isCompact_range angularLength.continuous) p t) (ContinuousMap.Homotopic.refl w)) -- equality substitution issue f replaced recursively
variable [SimplyConnectedSpace X]
lemma nullHomotopic_of_acyclic (puncture : ∀ i, Subsingleton (Homology ℤ X (i+1)))
    (f : C(Z, X)) : Nonempty (f.Homotopy (ContinuousMap.const _ x)) :=
    p.nullHomotopic_of_contractions x (SkeletalHomotopy.exists_contractionSystem x puncture) f
end LocallyEuclidean
end
end AlgebraicTopology.HomotopySphere

end

end OAI
