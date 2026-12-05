module

public import OAI.AlgebraicTopology.SingularChains.Subdivision

namespace OAI

@[expose] public section
/-!
# Excision locally and quasi-iso for the overlap complex
The chain form (`replace`) also used to glue relative classes.
-/
namespace AlgebraicTopology.SingularChains
open Function Set Topology Filter Chains
noncomputable section
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] {n m : ℕ}
namespace Excision
open Subdivision
open Diameter
variable (U V : Set X)
def coverComplex : Subcomplex (singularComplex R X) := subcomplexOf R U ⊔ subcomplexOf R V
abbrev smallChains (n) : Submodule R (Chains R X n) := (coverComplex R U V).scope n
abbrev chainsInUnion (n) := supportedIn R (U ∪ V) n
lemma le_deck : coverComplex R U V ≤ subcomplexOf R (U ∪ V) :=
    sup_le (subcomplex_mono subset_union_left) (subcomplex_mono subset_union_right)
lemma smallChains_eq_sup (n) : smallChains R U V n = supportedIn R U n⊔supportedIn R V n := rfl
lemma smallChains_eq_carrier (n) : smallChains R U V n = carrier R
    (simplicesIn U n ∪ simplicesIn V n) := carrier_union.symm
lemma preserves_subordinateChains (x : Chains R X n) (h : x∈smallChains R U V n)
    (f : Chains R X n→ₗ[R] Chains R X m)
     (l : supportedIn R U n ≤ (supportedIn R U m).comap f) (r : supportedIn R V n ≤ (supportedIn R V m).comap f) : f x ∈ smallChains R U V m := by
 rw [smallChains_eq_sup] at h ⊢; obtain ⟨y, a, z, b, rfl⟩ := Submodule.mem_sup.mp h; exact Submodule.mem_sup.mpr ⟨f y, l a, f z, r b, (map_add ..).symm⟩
def eventuallySmall (n) : Submodule R (Chains R X n) where
 carrier := {x| ∀ᶠ k in atTop, iterate R k n x∈smallChains R U V n}
 zero_mem' := by simp
 add_mem' {_ _} a b := by filter_upwards [a, b] with k u v; rw [map_add]; exact Submodule.add_mem _ u v
 smul_mem' c _ a := by filter_upwards [a] with k u; rw [map_smul]; exact Submodule.smul_mem _ _ u
variable {U V}
lemma eventually_small (p : IsOpen U) (q : IsOpen V) (x) (h : x∈ chainsInUnion R U V n) :
    ∀ᶠ k in atTop, iterate R k n x∈ smallChains R U V n := by
 refine carrier_le (M := eventuallySmall R U V n) ?_ h; intro t w
 let u (i : Bool) := t ⁻¹' cond i U V
 obtain ⟨δ, d, a⟩ := lebesgue_number_lemma_of_metric (c := u) isCompact_univ (fun i => by cases i; exact q.preimage t.continuous; exact p.preimage t.continuous) (fun z _ => by
    rcases w z with h|h; exact mem_iUnion.mpr ⟨true, h⟩; exact mem_iUnion.mpr ⟨false, h⟩)
 change ∀ᶠ k in atTop, _∈_  -- change problem
 filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (meshRatio_bounds n).1 (meshRatio_bounds n).2).eventually (gt_mem_nhds d))] with k (h : meshRatio n ^ k < δ)
 rw [smallChains_eq_carrier, show iterate R k n (generator t) = pushforward R t n (iterate R k n (generator (ContinuousMap.id (DomainSimplex n)))) from by rw [← iterate_pushforward, pushforward_generator, ContinuousMap.comp_id]]
 refine carrier_le (M := (carrier R _).comap (pushforward R t n)) ?_ (iterate_diameter_bound R k); rintro f ⟨_, v⟩; obtain ⟨i, b⟩ := a (f (vertex 0)) (mem_univ _); change pushforward R t n (generator f) ∈ carrier R _; rw [pushforward_generator]; apply of_generator; cases i; exact Or.inr (fun s => b ((v s (vertex 0)).trans_lt h)); exact Or.inl (fun s => b ((v s (vertex 0)).trans_lt h))

-- x modulo the overlap is represented by each subdivision. Keep corrections in U∪V.
variable {R}
lemma iterate_mem_union (k) (x) (h : x ∈ chainsInUnion R U V n) :
    iterate R k n x ∈ chainsInUnion R U V n := by
 induction k with
 | zero => exact h
 | succ k ih => rw [Subdivision.iterate_succ]; exact subdivide_support R (U ∪ V) n ih
lemma relative_cycle_iterate (k) (x : Chains R X n)
    (h : (coverComplex R U V).quotientMap.f n x ∈ (coverComplex R U V).quotientComplex.Z n) :
    (coverComplex R U V).quotientMap.f n (iterate R k n x) ∈
    (coverComplex R U V).quotientComplex.Z n := by
 induction k with
 | zero => exact h
 | succ k ih => cases n with
    | zero => simp
    | succ n => erw [Subcomplex.relative_cycle_iff] at ih ⊢; change boundary R n _ ∈ smallChains R _ _ n; rw [Subdivision.iterate_succ, show boundary R n (subdivide R (n+1) _) = subdivide R n (boundary R n (iterate R k (n+1) x)) from ((subdivision R).comm n _).symm]; exact preserves_subordinateChains R U V _ ih _ (subdivide_support R U n) (subdivide_support R V n)
lemma subdivision_homologous (x : Chains R X n)
    (h : (coverComplex R U V).quotientMap.f n x ∈ (coverComplex R U V).quotientComplex.Z n) :
    x-subdivide R n x-boundary R n (homotopyMap R n x) ∈ smallChains R U V n := by
 cases n with
 | zero => rw [homotopy_zero, sub_self]; exact Submodule.zero_mem _
 | succ n => rw [homotopy_succ, add_sub_cancel_left]; exact preserves_subordinateChains R U V _ ((Subcomplex.relative_cycle_iff _).1 h) _ (homotopy_support R U n) (homotopy_support R V n)
lemma iterate_homologous (k : ℕ) (x) (t : x ∈ chainsInUnion R U V n)
    (h : (coverComplex R U V).quotientMap.f n x ∈ (coverComplex R U V).quotientComplex.Z n) :
    ∃ y ∈ chainsInUnion R U V (n+1), x-iterate R k n x-boundary R n y ∈ smallChains R U V n := by
 induction k with
 | zero => refine ⟨0, Submodule.zero_mem _, by rw [Subdivision.iterate_zero, sub_self, map_zero, sub_zero]; exact Submodule.zero_mem _⟩
 | succ k ih =>
   obtain ⟨y, v, w⟩ := ih; have a := subdivision_homologous _ (relative_cycle_iterate k x h); refine ⟨y+homotopyMap R n (iterate R k n x), Submodule.add_mem _ v (homotopy_support R _ n (iterate_mem_union k x t)),?_⟩; rw [Subdivision.iterate_succ, map_add]; refine (Eq.mp ?_ (Submodule.add_mem _ w a)); congr 1; abel

theorem homologous_small (p : IsOpen U) (q : IsOpen V) (x) (t : x ∈ chainsInUnion R U V n)
    (h : (coverComplex R U V).quotientMap.f n x ∈ (coverComplex R U V).quotientComplex.Z n) :
    ∃ y ∈ chainsInUnion R U V (n+1), x-boundary R n y ∈ smallChains R U V n := by
 obtain ⟨k, a⟩ := (eventually_small R p q x t).exists; obtain ⟨y, v, w⟩ := iterate_homologous k x t h; refine ⟨y, v, Eq.mp ?_ (Submodule.add_mem _ w a)⟩; congr 1; abel
end Excision
-- abstract criterion from this exactness
namespace Subcomplex
variable {R} {A : ChainComplex R}
lemma cycle_inclusion_iff (B : Subcomplex A) (x) :
    x ∈ B.complex.Z n ↔ B.inclusion.f n x ∈ A.Z n :=
    ⟨B.inclusion.cycles, B.shortExact.cycle_of_image_cycle⟩
lemma quasi_inc {B C : Subcomplex A} (k : B ≤ C)
    (q : ∀ n x, x ∈ C.scope n → B.quotientMap.f n x ∈ B.quotientComplex.Z n → ∃ y ∈ C.scope (n+1), x-A.d n y ∈ B.scope n) : (inclusionOfLE k).IsQuasiIso := by
 intro n; constructor
 · apply ((inclusionOfLE k).inj_H n).2; rintro ⟨x,a⟩ _ ⟨⟨y,t⟩,w⟩; replace w : A.d n y=x := congrArg Subtype.val w -- w subtype val?
   obtain ⟨z, l, h⟩ := q (n+1) y t ((B.relative_cycle_iff).2 (w.symm ▸ a)); refine ⟨⟨_, h⟩, Subtype.ext ?_⟩; change A.d n (_-_) = _; rw [map_sub, A.sq, sub_zero, w]
 apply ((inclusionOfLE k).sur_H n).2; rintro ⟨x, a⟩ t; obtain ⟨y, h, l⟩ := q n x a (B.quotientMap.cycles ((C.cycle_inclusion_iff _).1 t)); refine ⟨⟨_, l⟩, (B.cycle_inclusion_iff _).2 (Submodule.sub_mem _ ((C.cycle_inclusion_iff _).1 t) (A.bound_cycle n y)), ⟨-(⟨y, h⟩ : (C.scope (n+1))), Subtype.ext ?_⟩⟩; change A.d n (-y) = x-A.d n y-x; rw [map_neg]; abel
end Subcomplex

namespace Excision
variable {U V : Set X}
theorem quasi_all (p : IsOpen U) (q : IsOpen V) :
    (Subcomplex.inclusionOfLE (le_deck R U V)).IsQuasiIso :=
    Subcomplex.quasi_inc _ (fun _ x => homologous_small p q x)
theorem quasi_un (p : IsOpen U) (q : IsOpen V) (a : U ∪ V = univ) :
    (coverComplex R U V).inclusion.IsQuasiIso := by
 let Z := subcomplexOf R (U ∪ V); have h : Z.inclusion.IsQuasiIso := Z.inclusion.quasi_of_bij (fun n => ⟨Z.shortExact.inj n, fun x => ⟨⟨x, by change x ∈ (subcomplexOf R (U ∪ V)).scope n; rw [a]; exact mem_supportedIn_univ x⟩, rfl⟩⟩); rw [show (coverComplex R U V).inclusion = Z.inclusion.comp (Subcomplex.inclusionOfLE (le_deck R U V)) from rfl]; exact ChainMap.comp_quasi _ _ (quasi_all R p q) h
end Excision
end
end AlgebraicTopology.SingularChains

end

end OAI
