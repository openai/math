module


public import OAI.AlgebraicTopology.Cohomology.Rational.CupProduct
public import OAI.AlgebraicTopology.Winding.Cohomology
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cup product injection

Corollary 17.4: see `cupExterior` and `Complete.injective`.
We introduce the natural algebra map and an injectivity criterion,
then give the torus calculation and finally apply the criterion
by testing on tori.
-/

open OAI.AlgebraicTopology.Homotopy

noncomputable section

/-!
## The exterior algebra injects

As in Corollary 17.4, we use tori to test finite lists of independent
functionals. We build a torus directly from a dual list of locally constant
functions (after clearing denominators), thus implicitly using the finite
partition by their joint values. Equivalently we use a torus of dimension the
list length mapping into the partition torus, with integer weights on each piece.
-/

namespace OAI.AlgebraicTopology.Winding

open Module Cohomology.Rational _root_.HomotopyGroup
open scoped Topology
local notation "𝕋" => UnitAddCircle

variable {K X : Type*} [TopologicalSpace K] [TopologicalSpace X] {n : ℕ}

lemma probe [CompactSpace K] (a : Fin n → Dual ℚ (VSpace K))
    (h : LinearIndependent ℚ a) (j : Fin n) :
    ∃ (z : LocallyConstant K ℤ) (r : ℚ), r ≠ 0 ∧
      ∀ i, a i (ints z) = if i = j then r else 0 := by
  have hinj : Function.Injective (Finsupp.linearCombination ℚ a) := h
  obtain ⟨v, hv⟩ := (LinearMap.flip_surjective_iff₁.mpr hinj) (Finsupp.lapply j)
  obtain ⟨m, z, hm, hz⟩ := clearDenom v
  refine ⟨z, m, by exact_mod_cast hm, fun i ↦ ?_⟩
  have : a i v = if i = j then 1 else 0 := by
    simpa [Finsupp.single_apply] using DFunLike.congr_fun hv (Finsupp.single i 1)
  rw [hz, map_zsmul, this]; split <;> simp

/-- Wind according to locally constant integer weights. -/
def test (z : Fin n → LocallyConstant K ℤ) : C(Fin n → 𝕋, C(K, 𝕋)) :=
  ContinuousMap.curry ⟨fun t ↦ ∑ i, z i t.2 • t.1 i,
    by
      apply continuous_finsetSum
      intro i _
      have h := (z i).continuous
      fun_prop⟩

lemma test_apply (z : Fin n → LocallyConstant K ℤ) (t) (k) :
    test z t k = ∑ i, z i k • t i := rfl

lemma test_axis (z : Fin n → LocallyConstant K ℤ) (k : K) (j : Fin n) :
    number ((ContinuousMap.evalPoint k).comp (test z)) (HomotopyGroup.loop (axis (turns 1) j)) =
      .ofAdd (z j k) := by
  rw [number_based _ (by simp [test_apply]), HomotopyGroup.map_loop, ← wind_turns]
  congr 2
  ext t
  change test z (axis (turns 1) j t) k = _
  rw [test_apply, Finset.sum_eq_single j]
  · rw [axis_apply, ite_eq_left rfl, turns_one]; rfl
  · intro i _ hij; rw [axis_apply, ite_eq_right hij, smul_zero]
  · simp

namespace Complete

variable {f : K → C(X, 𝕋)} (h : Complete f)
include h

/-- Torus probe with prescribed winding data along coordinate circles. -/
public lemma torus (z : Fin n → LocallyConstant K ℤ) :
    ∃ u : C(Fin n → 𝕋, X), ∀ j : Fin n,
      h.numbers (.ofMul (HomotopyGroup.map u rfl (HomotopyGroup.loop (axis (turns 1) j)))) = z j := by
  obtain ⟨s, hs⟩ := h.realize
  refine ⟨s.comp (test z), fun j ↦ LocallyConstant.ext fun k ↦ ?_⟩
  rw [h.numbers_apply, number_map, ← ContinuousMap.comp_assoc,
    number_homotopic ((hs k).comp (.refl (test z))), test_axis]
  rfl

variable [CompactSpace K]

/-- Evaluation formula for cup products on these tori. -/
public lemma torus_cup (z : Fin n → LocallyConstant K ℤ) :
    ∃ u : C(Fin n → 𝕋, X), ∀ a : Fin n → H X 1,
      torusPair (turns 1) (pullback u (cupList a)) =
        (Matrix.of fun i j ↦ h.dual (a i) (ints (z j))).det := by
  obtain ⟨u, hu⟩ := h.torus z
  refine ⟨u, fun a ↦ ?_⟩
  rw [pullback_cupList, torusPair_cup]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [← hu j, dual_apply, ← pair_loop, pair_pullback _ rfl]

/-- Cup product induces an injection of the exterior algebra. -/
public theorem injective : Function.Injective (cupExterior X) := by
  apply cupExterior_injective_of_test
  intro n a ha he
  have ha' : LinearIndependent ℚ (h.dual ∘ a) :=
    ha.map' h.dual.toLinearMap (by simp)
  choose z r hr hz using probe _ ha'
  have hm : (Matrix.of fun i j ↦ h.dual (a i) (ints (z j))) = Matrix.diagonal r := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    refine (hz j i).trans ?_
    split
    · rename_i e; rw [e]
    · rfl
  obtain ⟨u, hu⟩ := h.torus_cup z
  specialize hu a
  rw [he, map_zero, map_zero, hm, Matrix.det_diagonal] at hu
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hr i)) hu.symm

end Complete
end OAI.AlgebraicTopology.Winding
