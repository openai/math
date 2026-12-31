module

public import OAI.NumberTheory.Langlands.ED.Code.Phases

/-!
# Linear algebra for theta codes
-/

@[expose] public section

noncomputable section

/-!
## Independence by separating eigenvalues
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

variable {K V ι J : Type} [Field K] [AddCommGroup V] [Module K V]

lemma eigen_independent (A : J → Module.End K V) (w : ι → J → K) (hw : Function.Injective w)
    {s : Finset ι} {v : ι → V} (hv : ∀ i ∈ s, ∀ j, A j (v i) = w i j • v i)
    (h : ∑ i ∈ s, v i = 0) :
    ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert a s ha ih =>
    have hm (j) : ∀ i ∈ s, (w i j - w a j) • v i = 0 := by
      apply ih
      · intro i hi k
        rw [map_smul,hv i (by simp [hi]),smul_comm]
      · have e : ∑ i ∈ insert a s, (w i j - w a j) • v i = 0 := by
          calc
            _ = ∑ i ∈ insert a s, (A j (v i) - w a j • v i) := Finset.sum_congr rfl
              (fun i hi => by rw [sub_smul,hv i hi])
            _ = 0 := by rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum,h,
              map_zero,smul_zero,sub_self]
        rwa [Finset.sum_insert ha,sub_self,zero_smul,zero_add] at e
    have hz (i) (hi : i ∈ s) : v i = 0 := by
      by_contra hn
      have e : i = a := hw (funext fun j =>
        sub_eq_zero.mp ((smul_eq_zero.mp (hm j i hi)).resolve_right hn))
      exact ha (e ▸ hi)
    rw [Finset.sum_insert ha, Finset.sum_eq_zero hz, add_zero] at h
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact h
    · exact hz i hi

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Slices of finite-dimensional function spaces and separating eigenfamilies
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

section

variable {K X Y : Type} [Field K]

/-- If a family of functions belongs pointwise (in the second
variable) to a finite-dimensional subspace in the first variable, then
applying a linear functional in the second variable keeps us in that
subspace. -/
lemma slice_mem {S : Submodule K (X → K)} [FiniteDimensional K S]
    {F : X → Y → K} (h : ∀ y, (fun x => F x y) ∈ S)
    (L : (Y → K) →ₗ[K] K) :
    (fun x => L (F x)) ∈ S := by
  let b := Module.finBasis K S
  let f (y) : S := ⟨_, h y⟩
  let a i (y) := b.repr (f y) i
  have he (x) : F x = ∑ i, (b i).val x • a i := by
    funext y
    have e := congrFun (congrArg Subtype.val (b.sum_repr (f y))) x
    rw [Finset.sum_apply]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul] at e
    exact e.symm.trans (Finset.sum_congr rfl (fun i _ => mul_comm ..))
  have e : (fun x => L (F x)) = ∑ i, L (a i) • (b i).val := by
    funext x
    rw [he,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,Pi.smul_apply]; exact mul_comm ..)
  rw [e]
  exact S.sum_mem (fun i _ => S.smul_mem _ (b i).property)

end

variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V]

/-- If vectors can be separated by functionals within each
eigenspace, they are independent. -/
lemma eigen_separate {J : Type} {v : ι → V}
    (A : J → Module.End K V) (w : ι → J → K)
    (ha : ∀ j i, A j (v i) = w i j • v i)
    (h : ∀ i, ∃ L : V →ₗ[K] K, L (v i) ≠ 0 ∧ ∀ k ≠ i, w k = w i → L (v k) = 0) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s c e i hi
  have sep (t : Finset ι) : ∃ L : V →ₗ[K] K, L (v i) ≠ 0 ∧
      ∀ k ≠ i, k ∈ t ∨ w k = w i → L (v k) = 0 := by
    induction t using Finset.induction_on with
    | empty => simpa using h i
    | @insert m t _ ih =>
      obtain ⟨L,g,hL⟩ := ih
      by_cases hm : w m = w i
      · refine ⟨L,g,fun k hk h' => hL k hk ?_⟩
        rcases h' with h' | h'
        · rcases Finset.mem_insert.mp h' with rfl|h'; exact Or.inr hm; exact Or.inl h'
        · exact Or.inr h'
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hm
      let M := L.comp (A j) - w m j • L
      have hM (k) : M (v k) = (w k j - w m j) * L (v k) := by
        simp [M,ha,sub_mul]
      refine ⟨M,by rw [hM]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hj)) g,
        fun k hk h' => ?_⟩
      rw [hM]
      by_cases e : k = m
      · rw [e, sub_self, zero_mul]
      rw [Finset.mem_insert, or_iff_right e] at h'
      rw [hL k hk h',mul_zero]
  obtain ⟨L,g,hL⟩ := sep s
  have e' := congrArg L e
  rw [map_sum,map_zero, Finset.sum_eq_single i] at e'
  · rw [map_smul,smul_eq_mul] at e'
    exact (mul_eq_zero.mp e').resolve_right g
  · intro k hk hki
    rw [map_smul, hL k hki (Or.inl hk),smul_zero]
  · simp [hi]

lemma extend_independent [AddCommGroup W] [Module K W]
    {v : ι → V} (hv : LinearIndependent K v) (f : ι → W) :
    ∃ L : V →ₗ[K] W, ∀ i, L (v i) = f i := by
  obtain ⟨L,e⟩ := ((Finsupp.linearCombination K f).comp hv.repr).exists_extend
  refine ⟨L, fun i => ?_⟩
  have h := LinearMap.congr_fun e ⟨v i, Submodule.subset_span (Set.mem_range_self _)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv.repr_eq_single i _ rfl,
    Finsupp.linearCombination_single,one_smul] at h
  exact h

end OAI.NumberTheory.Langlands.ED.Code
