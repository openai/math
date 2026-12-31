module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Avoid
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Compact

/-! # Cube covers -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Deck Filter
variable {K : Type} [Field K] {R : Subring K} {A : Deck K} {T : Type}

def Based (A : Deck K) (R : Subring K) (x : T → K) :=
  ∀ i, ∃ s, s ⊆ Set.range x ∧ adj R s = A i

lemma Based.patch {x : T → K} (a : Based A R x) {D : Subring K}
    (r : R ≤ D) (h : ∀ t, x t ∈ D) (i) : A i ≤ D := by
  obtain ⟨_,k,e⟩ := a i
  rw [← e]
  exact adj_le r (Set.Subset.trans k (Set.range_subset_iff.mpr h))

lemma basis (h : A.Covers R) : ∃ (T : Type) (_ : Fintype T) (x : T → K), Based A R x := by
  choose s f e using h.fg
  exact ⟨↥(⋃ i, s i),(Set.finite_iUnion f).fintype, Subtype.val,
    fun i => ⟨s i,fun y m => ⟨⟨y,Set.mem_iUnion.mpr ⟨_,m⟩⟩,rfl⟩,e i⟩⟩

variable (P : Pool R) (x : T → K) (N : ℕ)

def pole (i : ℕ) (t : T) := (x t - P i)⁻¹

abbrev cube (m : ℕ) : Deck K :=
  ⟨Fin m, fun j => adj R (Set.range (pole P x (N+j)))⟩

lemma cubes [Finite T] : ∀ᶠ m in atTop, (cube P x N m).Covers R := by
  let D (j : ℕ) := adj R (Set.range (pole P x (N+j)))
  have f j : FG R (D j) := ⟨_,Set.finite_range _,rfl⟩
  obtain ⟨s,k⟩ := finite_patches D f (fun v h => by
    obtain ⟨i,l,g⟩ := ((eventually_ge_atTop N).and
      (eventually_all.mpr (fun t => P.avoid h (x t)))).exists
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    exact ⟨j,adj_le h (Set.range_subset_iff.mpr (fun t => (g t).2))⟩)
  filter_upwards [eventually_gt_atTop (s.sup id)] with m g
  refine ⟨fun i => f i, fun v h => ?_⟩
  obtain ⟨j,w,e⟩ := k v h
  exact ⟨⟨j,lt_of_le_of_lt (Finset.le_sup (f := id) w) g⟩,e⟩

lemma cube_dom (m) (h : A.Covers R) (a : Based A R x) :
    (cube P x N m).Dominates A := by
  intro j v k
  obtain ⟨i,g⟩ := h.hit v (adj_base.trans k)
  obtain ⟨s,b,e⟩ := a i
  refine ⟨i,?_⟩
  rw [← e] at g ⊢
  refine adj_le (adj_base.trans le_localize) (fun y hy => ?_)
  obtain ⟨t,rfl⟩ := b hy
  exact control k (adj_base (P.mem _)) (adj_gens ⟨t,rfl⟩) (g (adj_gens hy))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

