module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Basic
public import OAI.RingTheory.LogValuation.Abhyankar
public import OAI.RingTheory.ValueField.Scale
import OAI.AlgebraicGeometry.Resolution.Approximation.FiniteMotion
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.FiniteTests
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Contraction

/-!
# Abhyankar equality from contraction at the first scale of defect

Let `v` contract every capped motion for a finite set of marked elements.
If a p-basis is orthogonal for a coarsening of `v`, each coordinate shift
admits a cap at full cost for the coarsening. For `v` itself the loss is
bounded in terms of the coarsening scale. This bounds the loss in Cartier
expansions in the basis.

If Abhyankar equality fails before coarsening, `Approximation.exists_motion_of_not_isAbhyankar`
supplies a noncontracting motion passing any prescribed finite tests. Applying the
finite-test criterion to this motion contradicts contraction at every cap.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

universe u

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion

open FormalMotion CartierFrame

open ValueField

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
local notation "p" => ringChar k
variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
variable {M : Set K} {ι : Type} [Fintype ι] {x : ι → K}

/-- Full-cost cap for a shift when there is no loss. -/
public theorem exists_shift_of_orthogonal (hM : M.Finite) (v : LogValuation K ValueField) [v.Trivial k]
    (hx : IsPBasis p x) (hv : v.OrthogonalPMonomials p x) (i : ι) :
    ∃ (c : CappedMotion A M) (d : K), d ≠ 0 ∧ c.letter.IsShift x i d ∧
      v.value (x i) - v.value d ≤ c.cost v := by
  obtain ⟨σ, d, hd, shift⟩ := FormalMotion.exists_shift A hx i
  have nz : σ.taylor 1 (x i) ≠ 0 := shift.taylor_one_move ▸ hd
  have nz' : x i ≠ 0 := fun h => nz (by rw [h, map_zero])
  have con : σ.Contracts v (v.value (x i) - v.value d) := by
    apply contracts_shift_of_orthogonalPMonomials hx hv shift
    rw [v.eq_value hd, v.eq_value nz', ← WithBot.coe_add, add_sub_cancel]
  have cut a j (hj : 1 < j) : σ.taylor j (x a) = 0 := by
    by_cases he : a = i
    · rw [he, shift.taylor_move (zero_lt_one.trans hj), ite_eq_right hj.ne']
    · exact shift.taylor_fix he (zero_lt_one.trans hj)
  obtain ⟨_, _, _, build⟩ := exists_of_finite_tests A hx M hM v 0 le_rfl (by simpa using hv.coeff hx)
  obtain ⟨c, rfl, high⟩ :=
    build σ ⟨1, one_pos, x i, nz⟩ 1 (v.value (x i) - v.value d) cut
      (fun f _ j _ => ⟨con j f, fun _ => by rw [WithBot.coe_zero, add_zero]; exact con j f⟩)
  exact ⟨c, d, hd, shift, high⟩

private theorem bounded_loss (hM : M.Finite) (v : LogValuation K ValueField) [v.Trivial k]
    (hall : ∀ c : CappedMotion A M, c.letter.Contracts v (c.cost v))
    {R : ValueField} (hp : 0 < R)
    (hx : IsPBasis p x) (h : (v.map (aboveScale R)).OrthogonalPMonomials p x) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f e, v (hx.coeff f e ^ p * pMonomial x e) ≤ v f + ↑(C • R) := by
  classical
  choose c d hd shift high using exists_shift_of_orthogonal A hM _ hx h
  -- Pull the price bound back to v.
  simp only [LogValuation.map_value, ← map_sub, CappedMotion.cost_map, aboveScale_le_iff hp.le] at high
  choose n bound using high
  let N := Finset.univ.sup n
  have near i : v (x i) ≤ v (d i) + ↑((c i).cost v + N • R) := by
    apply (v.le_value (x i)).trans
    rw [v.eq_value (hd i), ← WithBot.coe_add, WithBot.coe_le_coe, ← sub_le_iff_le_add']
    exact (bound i).trans (add_le_add le_rfl
      (nsmul_le_nsmul_left hp.le (Finset.le_sup (Finset.mem_univ i))))
  have dis := logVolumeBound_of_shift hx shift (fun i => hall (c i)) near
  let C := (Fintype.card ι * (p - 1)) * (Fintype.card ι * N)
  refine ⟨(C : ℝ), Nat.cast_nonneg C, ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul, C, mul_smul] using dis.cartierTerm_le

/-- If every capped motion contracts, Abhyankar equality for the coarsening
at scale `R` implies Abhyankar equality for the original valuation. -/
public theorem isAbhyankar_of_coarsening
    (hM : M.Finite)
    (v : LogValuation K ValueField) [v.Trivial k]
    (hall : ∀ c : CappedMotion A M, c.letter.Contracts v (c.cost v))
    (R : ValueField) (hp : 0 < R) (fixed : ∀ f, atScale R (v.value f) = v.value f)
    (hbig : (v.map (aboveScale R)).IsAbhyankar k) :
    v.IsAbhyankar k := by
  by_contra bad
  have : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A K
  obtain ⟨ι, _, x, hx, orth, movement⟩ :=
    Approximation.exists_motion_of_not_isAbhyankar k K v R hp fixed bad hbig
  obtain ⟨C, hC, loss⟩ := bounded_loss A hM v hall hp hx orth
  obtain ⟨H, J, hH, build⟩ := exists_of_finite_tests A hx M hM v _ (smul_nonneg hC hp.le) loss
  obtain ⟨σ, c, d, cut, no, pass⟩ := movement C loss H hH C J
  -- Rescale to a letter preserving A without changing weights.
  obtain ⟨q, τ, hq, scale⟩ := FormalMotion.exists_rescaling A hx σ cut
  let a := c - v.value q
  have weight j f : τ.weight v a j f = σ.weight v c j f := by
    rw [FormalMotion.weight, FormalMotion.weight, scale, v.map_mul, v.map_pow, v.eq_value hq,
      ← WithBot.coe_nsmul, add_assoc, ← WithBot.coe_add, ← smul_add, add_sub_cancel]
  -- Derive contractivity; when there is an actual movement use the cap construction.
  apply no
  intro j f
  change σ.weight v c j f ≤ _
  rw [← weight]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hz : τ.taylor j f = 0
  · simp [FormalMotion.weight, hz]
  obtain ⟨cap, rfl, high⟩ := build τ ⟨j, hj, f, hz⟩ d a
    (fun i j hj => by rw [scale, cut i j hj, zero_mul])
    (by simpa only [weight] using pass)
  exact (hall cap).mono high j f

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion
