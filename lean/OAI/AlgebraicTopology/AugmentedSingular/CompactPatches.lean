module

public import OAI.AlgebraicTopology.AugmentedSingular.PrimitiveTorsor

namespace OAI

@[expose] public section

/-!
Neighborhoods of compact sets and gluing of relative primitive classes.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.LocalHomology
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X]
 {K L M : Set X} {n m : ℕ} {x : ChainGroup k X n} {a b c : ChainGroup k X (n+1)}

lemma supported_compl_of_singletons (h : ∀ x' ∈ K, SupportedIn ({x'}ᶜ) x) : SupportedIn Kᶜ x :=
 (supportedComplex_eval ..).2 (fun z hz t hu => (((supportedComplex_eval ..).1 (h ((show Simplex X n from z) t) hu)) z hz t) (mem_singleton _))
lemma isPrimitive_of_singletons (h : ∀ x' ∈ K, IsPrimitive {x'} x a) : IsPrimitive K x a :=
    supported_compl_of_singletons h
lemma avoid_neighborhood [T2Space X] (h : SupportedIn Kᶜ x) : ∃ V :
    Set X, IsOpen V ∧ K ⊆ V ∧ SupportedIn Vᶜ x := by
 let S : Finset (Simplex X n) := (x : (singular X).Chains k n).support
 let V := ⋃ z ∈ S, Set.range (z : Simplex X n)
 have A : IsClosed V := (S.isCompact_biUnion (fun z _ => isCompact_range (show Simplex X n from z).continuous)).isClosed
 refine ⟨Vᶜ, A.isOpen_compl, fun t ht hQ => ?_, (supportedComplex_eval ..).2 (fun z u v e => e (show (show Simplex X n from z) v ∈ V from mem_iUnion₂.mpr ⟨z, u, mem_range_self _⟩))⟩
 obtain ⟨z, hz, w, e⟩ := mem_iUnion₂.mp hQ
 exact ((supportedComplex_eval ..).1 h z hz w) (e.symm ▸ ht)
lemma relativeBoundary_on_nhds [T2Space X] (h : (awayFrom k K).RelativeBoundary x) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ (awayFrom k V).RelativeBoundary x := by
 obtain ⟨a, p⟩ := relativeBoundary_iff_exists_primitive.mp h; obtain ⟨V, H, W, M⟩ := avoid_neighborhood p; exact ⟨V, H, W, relativeBoundary_iff_exists_primitive.mpr ⟨a, M⟩⟩
lemma relativeCycle_of_singletons (h : ∀ x' ∈ K, (awayFrom k {x'}).RelativeCycle x) :
    (awayFrom k K).RelativeCycle x := by
 cases n with
 | zero => exact Cycle.degree_zero _
 | succ n => exact ((awayFrom k K).relativeCycle_iff x).mpr (supported_compl_of_singletons (fun y hy => ((awayFrom k {y}).relativeCycle_iff _).mp (h y hy)))

lemma primitive_union (h : IsPrimitive K x a) (p : IsPrimitive L x a) : IsPrimitive
    (K ∪ L) x a := isPrimitive_of_singletons fun _ hy => (hy : _ ∨ _).elim
  (fun m => IsPrimitive.trim h (singleton_subset_iff.mpr m)) (fun m => IsPrimitive.trim p (singleton_subset_iff.mpr m))
lemma relative_cycle_of_primitives (h : IsPrimitive K x a) (p : IsPrimitive L x b) :
    (awayFrom k (K ∩ L)).RelativeCycle (a-b) :=
    IsPrimitive.diff (h.trim inter_subset_left) (p.trim inter_subset_right)

lemma glue_primitives (P : IsClosed K) (Q : IsClosed L) (h : IsPrimitive K x a)
    (p : IsPrimitive L x b)
 (w : (awayFrom k (K ∩ L)).RelativeBoundary (a-b)) : ∃ c, IsPrimitive (K ∪ L) x c ∧ (awayFrom k K).RelativeBoundary (c-a) ∧ (awayFrom k L).RelativeBoundary (c-b) := by
 let T := cellUnion k Kᶜ Lᶜ; obtain ⟨d, H⟩ := relativeBoundary_iff_exists_primitive.mp w; let y := (chain k X).d d-(a-b); change SupportedIn (K ∩ L)ᶜ y at H
 have l := smallChain_approximation (k:=k) (A:=Kᶜ) (B:=Lᶜ) (by rw [P.isOpen_compl.interior_eq,Q.isOpen_compl.interior_eq])
 have V : T.RelativeCycle y := (T.relativeCycle_iff y).mpr (by
   rw [show (chain k X).d y = -((chain k X).d a-x)+((chain k X).d b-x) by dsimp only [y]; rw [map_sub, (chain k X).sq, map_sub]; abel]
   exact (mem_sum_iff ..).mpr ⟨_, (supportedComplex k Kᶜ).S.neg_mem h, _, p, rfl⟩)
 rw [compl_inter] at H; obtain ⟨z, E, r⟩ := l.reduce_cycle H V; obtain ⟨i, hi, j, hj, bm⟩ := (mem_sum_iff ..).mp r
 let c := b-j
 have J : c-b = -j := by dsimp only [c]; abel
 have E : c-a = (chain k X).d (z-d)+i := by dsimp only [y] at bm; rw [eq_sub_of_add_eq bm, map_sub]; dsimp only [c]; abel
 have u : (awayFrom k K).RelativeBoundary (c-a) := by rw [E]; exact RelativeBoundary.add (RelativeBoundary.of (IsBoundary.d _)) (RelativeBoundary.away hi)
 have v : (awayFrom k L).RelativeBoundary (c-b) := by rw [J]; exact RelativeBoundary.away ((awayFrom k L).S.neg_mem hj)
 exact ⟨c, primitive_union (h.change u) (p.change v), u, v⟩

abbrev HasLocalOrientationModule (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X]
    (m : ℕ) := ∀ x : X, RankOneAt (relativeComplex k {x}) (m+1)
def LocallyDetectsBoundaries (k : Type u) [CommRing k] (m : ℕ) (K : Set X) : Prop :=
    ∀ {n} (z : ChainGroup k X n), m<n → (∀ x ∈ K, (awayFrom k {x}).RelativeBoundary z) → (awayFrom k K).RelativeBoundary z
lemma LocallyDetectsBoundaries.empty : LocallyDetectsBoundaries k m (∅ : Set X) := fun x _ _ => RelativeBoundary.away (show SupportedIn (∅ᶜ) x by rw [compl_empty]; exact supportedIn_all _)
lemma OrientationPatch.above (w : OrientationPatch k m K) : LocallyDetectsBoundaries k m K := by
 classical
 rcases K.eq_empty_or_nonempty with rfl|b; exact LocallyDetectsBoundaries.empty
 obtain ⟨x, hx⟩ := b; intro n z _ q
 have e := relativeCycle_of_singletons (fun x hx => show (awayFrom k {x}).RelativeCycle z from IsBoundary.cycle (q x hx))
 apply (relativeClass_zero e).mp; apply (w.stalk_iso x hx n).1; rw [restricts, map_zero]; exact (relativeClass_zero ..).2 (q x hx)
lemma LocallyDetectsBoundaries.vanish (D : HasLocalOrientationModule k X m) (h : m+1<n)
    (p : (awayFrom k K).RelativeCycle x) (q : LocallyDetectsBoundaries k m K) :
    (awayFrom k K).RelativeBoundary x :=
    q x (by omega) fun x' hx => (D x').vanishes_elsewhere n (by omega) _
 (show (awayFrom k {x'}).RelativeCycle x from p.mono (complement_inclusion (singleton_subset_iff.mpr hx)))
lemma LocallyDetectsBoundaries.union (d : HasLocalOrientationModule k X m) (P : IsClosed K)
    (Q : IsClosed L)
 (h : LocallyDetectsBoundaries k m K) (p : LocallyDetectsBoundaries k m L) (w : LocallyDetectsBoundaries k m (K ∩ L)) : LocallyDetectsBoundaries k m (K ∪ L) := by
 intro n z H hq; obtain ⟨a, ha⟩ := relativeBoundary_iff_exists_primitive.mp (h z H (fun x hx => hq x (Or.inl hx))); obtain ⟨b, hb⟩ := relativeBoundary_iff_exists_primitive.mp (p z H (fun x hx => hq x (Or.inr hx)))
 obtain ⟨c, hc, _⟩ := glue_primitives P Q ha hb (w.vanish d (by omega) (relative_cycle_of_primitives ha hb)); exact relativeBoundary_iff_exists_primitive.mpr ⟨c, hc⟩
end AlgebraicTopology.AugmentedSingular.LocalHomology

end

end

end OAI
