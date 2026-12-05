module

public import OAI.AlgebraicTopology.LocalHomology.EuclideanCharts

namespace OAI

@[expose] public section
/-!
Gluing relative primitives along unions of closed sets using excision on their intersection.
-/
namespace AlgebraicTopology.LocalHomology.RelativeChains
open Set Function Topology Filter SingularChains Chains Rel
noncomputable section
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] (U V : Set X) {n : ℕ}
-- n-simplex chains continuous
abbrev complementChains (n) := supportedIn R Uᶜ n
abbrev complementComplex := subcomplexOf R Uᶜ
abbrev quotientMap (n) : Chains R X n →ₗ[R] (complementComplex R U).quotientComplex.M n :=
    (complementComplex R U).quotientMap.f n
lemma complementChains_antitone {U V : Set X} (h : U ⊆ V) (n) :
    complementChains R V n ≤ complementChains R U n := subcomplex_mono (compl_subset_compl.mpr h) n
lemma complementChains_union (n) : complementChains R
    (U ∪ V) n = complementChains R U n ⊓ complementChains R V n := by rw [complementChains, compl_union]; exact congrArg (fun p => Subcomplex.scope p n) subcomplex_inter

def cycles (n) := ((complementComplex R U).quotientComplex.Z n).comap (quotientMap R U n)
def boundaries (n) := ((complementComplex R U).quotientComplex.boundarySubmodule n).comap (quotientMap R U n)
lemma m_le (n) : boundaries R U n ≤ cycles R U n :=
    Submodule.comap_mono ((complementComplex R U).quotientComplex.boundaries_le_cycles n)
variable {R}
lemma mem_boundaries_iff {x : Chains R X n} :
    x ∈ boundaries R U n ↔ ∃ y, x-boundary R n y ∈ complementChains R U n :=
    (complementComplex R U).relative_boundary_iff
lemma relative_boundary_of_disjoint_support (U) {x : Chains R X n}
    (h : x ∈ complementChains R U n) : x ∈ boundaries R U n := (mem_boundaries_iff U).2 ⟨0, by simp [h]⟩
lemma mem_boundaries {y : Chains R X (n+1)} : boundary R n y ∈ boundaries R U n :=
    (mem_boundaries_iff U).2 ⟨y, by simp⟩
def IsPrimitive (z : Chains R X n) (x : Chains R X (n+1)) : Prop :=
    boundary R n x-z ∈ complementChains R U n
lemma cycle_iff_relative_boundary_zero (x) : x ∈ cycles R U (n+1) ↔ IsPrimitive U
    (0 : Chains R X n) x := by rw [IsPrimitive, sub_zero]; exact (complementComplex R U).relative_cycle_iff
lemma difference_mem_cycles {z : Chains R X n} {x y} (t : IsPrimitive U z x)
    (v : IsPrimitive U z y) : x-y ∈ cycles R U (n+1) := by
 rw [cycle_iff_relative_boundary_zero, IsPrimitive, map_sub, sub_zero]; exact Eq.mp (by unfold IsPrimitive at t v; congr 1; abel) (Submodule.sub_mem _ t v)
lemma relative_boundary_congr {z : Chains R X n} {x y} (t : x-y ∈ cycles R U (n+1))
    (v : IsPrimitive U z y) : IsPrimitive U z x := by
 rw [cycle_iff_relative_boundary_zero, IsPrimitive, map_sub, sub_zero] at t; unfold IsPrimitive at v ⊢; exact Eq.mp (by congr 1; abel) (Submodule.add_mem _ t v)
lemma restrict_primitive {K L : Set X} {z : Chains R X n} {x} (u : L ⊆ K)
    (t : IsPrimitive K z x) : IsPrimitive L z x := complementChains_antitone R u n t
lemma boundaries_antitone {U V : Set X} (u : U ⊆ V) : boundaries R V n ≤ boundaries R U n := by
 intro x h; obtain ⟨y, v⟩ := (mem_boundaries_iff V).1 h; exact (mem_boundaries_iff U).2 ⟨y, complementChains_antitone R u n v⟩
lemma cycles_antitone {U V : Set X} (u : U ⊆ V) : cycles R V (n+1) ≤ cycles R U (n+1) := fun x h => (cycle_iff_relative_boundary_zero U x).2 (restrict_primitive u ((cycle_iff_relative_boundary_zero V x).1 h))

open Excision
-- additionally assume discrepancy is relatively exact over the intersection, to get both files in agreement.
theorem glue_primitives (p : IsClosed U) (q : IsClosed V) {z : Chains R X n} {x y : Chains R X (n+1)}
    (bx : IsPrimitive U z x) (cy : IsPrimitive V z y) (e : x-y ∈ boundaries R (U ∩ V) (n+1)) :
   ∃ t : Chains R X (n+1), IsPrimitive (U ∪ V) z t ∧ t-x ∈ boundaries R U (n+1) ∧ t-y ∈ boundaries R V (n+1) := by
 obtain ⟨w, t⟩ := (mem_boundaries_iff _).1 e; rw [complementChains, compl_inter] at t
 obtain ⟨r, _, h⟩ := Excision.homologous_small p.isOpen_compl q.isOpen_compl _ t (show (coverComplex R Uᶜ Vᶜ).quotientMap.f _ _ ∈ (coverComplex R Uᶜ Vᶜ).quotientComplex.Z (n+1) from (coverComplex R Uᶜ Vᶜ).relative_cycle_iff.mpr (by
   change boundary R n _ ∈ smallChains R Uᶜ Vᶜ n; rw [map_sub, map_sub, show boundary R n (boundary R _ w) = 0 from (singularComplex R X).sq n w, sub_zero, smallChains_eq_sup]; refine Submodule.mem_sup.mpr ⟨_, bx,-(boundary R n y-z), Submodule.neg_mem _ cy,?_⟩; abel))
 rw [smallChains_eq_sup] at h; obtain ⟨u, i, v, j, h⟩ := Submodule.mem_sup.mp h
 let l := x-u; have a : l-x ∈ boundaries R U (n+1) := relative_boundary_of_disjoint_support U (show l-x ∈ complementChains R U (n+1) by dsimp [l]; rw [show x-u-x = -u by abel]; exact Submodule.neg_mem _ i)
 have b : l-y ∈ boundaries R V (n+1) := (mem_boundaries_iff V).2 ⟨w+r, by rw [map_add]; refine (Eq.mp ?_ (show v ∈ complementChains R V (n+1) from j)); dsimp [l]; congr 1; rw [show x-u-y-(boundary R (n+1) w+boundary R (n+1) r) = x-y-boundary R (n+1) w-boundary R (n+1) r-u by abel,← h, add_sub_cancel_left]⟩
 exact ⟨l, show IsPrimitive _ _ _ by rw [IsPrimitive, complementChains_union]; exact ⟨relative_boundary_congr U (m_le _ _ _ a) bx, relative_boundary_congr V (m_le _ _ _ b) cy⟩, a, b⟩
-- void_iff etc in mesh phrasing
variable (R)
lemma void_iff (n) : Subsingleton (relativeHomology R Uᶜ n) ↔ cycles R U n ≤ boundaries R U n := by
 rw [relativeHomology, ChainComplex.void_iff]; constructor; exact fun k => Submodule.comap_mono k; intro k x h; obtain ⟨c, rfl⟩ := (complementComplex R U).shortExact.sur n x; exact k h
-- uniqueness is one degree up
variable {R}
theorem inter_le_boundaries_union (p : IsClosed U) (q : IsClosed V)
    (z : cycles R (U ∩ V) (n+1) ≤ boundaries R (U ∩ V) (n+1)) :
    boundaries R U n ⊓ boundaries R V n ≤ boundaries R (U ∪ V) n := by
 intro x h; obtain ⟨y, u⟩ := (mem_boundaries_iff U).1 h.1; obtain ⟨t, v⟩ := (mem_boundaries_iff V).1 h.2; have a : IsPrimitive U x y := (complementChains R _ n).neg_mem_iff.mp (by rw [neg_sub]; exact u); have b : IsPrimitive V x t := (complementChains R _ n).neg_mem_iff.mp (by rw [neg_sub]; exact v)
 obtain ⟨l,p,_,_⟩:= glue_primitives U V p q a b (z (difference_mem_cycles _ (restrict_primitive inter_subset_left a) (restrict_primitive inter_subset_right b))); exact (mem_boundaries_iff _).2 ⟨l,(complementChains R (U∪V) n).neg_mem_iff.mp (by rw [neg_sub]; exact p)⟩ -- method
-- ext criterion rest.
variable (p : X)
lemma localize_at_point (K : Set X) (w : p ∈ K)
    (m : (Subcomplex.extend (subcomplex_mono (R := R) (compl_subset_compl.mpr (singleton_subset_iff.mpr w)))).IsQuasiIso) (x)
    (h : x ∈ cycles R K n) (t : x ∈ boundaries R {p} n) : x ∈ boundaries R K n := by
 apply (ChainMap.inj_H _ _).1 (m n).1 _ h; exact t -- elaborator?
end
end AlgebraicTopology.LocalHomology.RelativeChains

end

end OAI
