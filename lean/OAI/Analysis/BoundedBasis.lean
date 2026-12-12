module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import OAI.NumberTheory.Transcendence.Arith.Gauge.Det

/-!
# Bases in bounded subsets of normed spaces

Over a complete normed field, choosing a basis whose determinant is
within a factor of two of its supremum gives uniformly bounded coordinate
functions on the set. No compactness or attainment of the supremum is required.
-/

namespace OAI.Analysis

open Bornology Module

section

variable {I K E : Type*} [Fintype I] [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E]

/-- A bounded set containing a basis also contains a basis for which the
coordinates of every element of the set have norm at most two. -/
public theorem exists_basis_norm_repr_le_two {s : Set E} (hs : IsBounded s)
    (b : Basis I K E) (hb : ∀ i, b i ∈ s) :
    ∃ a : Basis I K E, (∀ i, a i ∈ s) ∧ ∀ x ∈ s, ∀ i, ‖a.repr x i‖ ≤ 2 := by
  classical
  let D (v) := ‖b.det v‖
  let t := Set.univ.pi (fun _ : I => s)
  have ht : BddAbove (D '' t) := by
    let M : ContinuousMultilinearMap K (fun _ : I => E) K :=
      ⟨b.det.toMultilinearMap, b.continuous_toMatrix.matrix_det⟩
    obtain ⟨C,hC⟩ := hs.exists_norm_le
    refine ⟨‖M‖ * ∏ _ : I, C, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact M.le_opNorm_mul_prod_of_le fun i => hC _ (hv i trivial)
  have h1 : 1 ∈ D '' t := ⟨b, fun i _ => hb i, by simp [D,Basis.det_self]⟩
  have hp : 0 < sSup (D '' t) := zero_lt_one.trans_le (le_csSup ht h1)
  obtain ⟨_, ⟨v,hv,rfl⟩, hd⟩ := exists_lt_of_lt_csSup ⟨_, h1⟩ (half_lt_self hp)
  have pos := (half_pos hp).trans hd
  obtain ⟨a,rfl⟩ := OAI.NumberTheory.Transcendence.Arith.Gauge.exists_basis_det b (norm_pos_iff.mp pos)
  refine ⟨a, fun i => hv i trivial, fun x hx i => ?_⟩
  have h : Function.update (⇑a) i x ∈ t := by
    intro j _
    by_cases h : j = i
    · simpa [h]
    simpa [h] using hv j trivial
  refine le_of_mul_le_mul_left ?_ pos
  refine le_trans ?_ ((le_csSup ht ⟨_,h,rfl⟩).trans (by linarith only [hd]))
  unfold D
  conv_rhs => rw [b.det.eq_smul_basis_det a]
  simp [OAI.NumberTheory.Transcendence.Arith.Gauge.det_update]

end

universe u v

/-- A bounded set of vectors has a spanning subfamily with dual rows and
representations by coefficients of norm at most two. -/
public theorem exists_spanning_family_norm_coeff_le_two {I : Type u} [Fintype I]
    {K : Type v} [NontriviallyNormedField K] [CompleteSpace K] {s : Set (I → K)}
    (hs : IsBounded s) :
    ∃ (J : Type (max u v)) (_ : DecidableEq J) (_ : Fintype J), Fintype.card J ≤ finrank K (I → K) ∧
    ∃ x : J → (I → K), (∀ j, x j ∈ s) ∧
      (∀ j : J, ∃ r, ∀ k, r ⬝ᵥ x k = if j = k then 1 else 0) ∧
      ∀ y ∈ s, ∃ c : J → K, (∀ j, ‖c j‖ ≤ 2) ∧ ∑ j, c j • x j = y := by
  classical
  obtain ⟨u, hu, eq, hi⟩ := exists_linearIndependent K s
  have := hi.finite
  let := Fintype.ofFinite u
  let V := Submodule.span K (Set.range (Subtype.val : u → (I → K)))
  have hb : IsBounded ((Subtype.val : V → (I → K)) ⁻¹' s) := by
    rw [Metric.isBounded_iff] at *
    exact hs.imp fun _ h => fun _ hx _ hy => h hx hy
  obtain ⟨a,ha,bd⟩ := exists_basis_norm_repr_le_two hb (Basis.span hi)
    (fun i => by rw [Basis.span_apply]; exact hu i.property)
  refine ⟨_, inferInstance, _, hi.fintype_card_le_finrank, fun j => a j, ha, ?_, fun y hy => ?_⟩
  · intro j
    obtain ⟨g,hg⟩ := (a.coord j).exists_extend
    refine ⟨fun i => g (fun j => if i = j then 1 else 0), fun k => ?_⟩
    rw [dotProduct_comm]
    refine (g.pi_apply_eq_sum_univ (a k)).symm.trans ?_
    change (g ∘ₗ V.subtype) (a k) = _
    rw [hg]
    simp [Finsupp.single_apply, eq_comm]
  let z : V := ⟨y, by simpa [V, eq] using Submodule.subset_span (R := K) hy⟩
  refine ⟨_, bd z hy, ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (a.sum_repr z)

end OAI.Analysis
