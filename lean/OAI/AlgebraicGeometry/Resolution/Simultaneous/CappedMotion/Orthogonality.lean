module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Abhyankar
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Contraction
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Denominators
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FieldValues
public import OAI.RingTheory.LogValuation.OrthogonalPBasis
import OAI.RingTheory.LogValuation.FiniteRankInduction

/-!
# Finite detection of orthogonal frames

An induction on rational rank reduces a single valuation to the approximation
theorem at one Archimedean scale. Passing to an ultralimit then gives the finite
families in `exists_finite_orthogonality_test`.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

public section

open Set Filter
universe u

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion

open FormalMotion CartierFrame
open ValueField

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (A : Subalgebra k K)
  [Fact (ringChar k).Prime] [PerfectField k]
  [Algebra.FiniteType k A] [IsFractionRing A K]

omit [Fact (ringChar k).Prime] [PerfectField k]
  [Algebra.FiniteType k A] [IsFractionRing A K] in
private lemma contract_caps_map {M : Set K} {v : LogValuation K ValueField}
    (h : ∀ c : CappedMotion A M, c.letter.Contracts v (c.cost v)) (g : ValueField →+o ValueField)
    (c : CappedMotion A M) : c.letter.Contracts (v.map g) (c.cost (v.map g)) := by
  rw [c.cost_map]
  exact (h c).map g

section
variable [CharP K (ringChar k)] [Algebra.EssFiniteType k K]

/-- Contraction of all capped motions forces Abhyankar equality by induction on rational rank. -/
private theorem abhyankar_of_contract_caps
    {M : Set K} (hM : M.Finite) (v : LogValuation K ValueField) :
    ∀ [v.Trivial k], (∀ c : CappedMotion A M, c.letter.Contracts v (c.cost v)) →
    v.IsAbhyankar k := by
  refine LogValuation.isAbhyankar_last_induction
    (fun w => ∀ c : CappedMotion A M, c.letter.Contracts w (c.cost w))
    (enatTrdeg_lt_top k K) (fun _ h g => contract_caps_map A h g) ?_ v
  intro w _ hw R hR hfix hab
  exact isAbhyankar_of_coarsening A hM w hw R hR hfix hab

private lemma exists_eventually_orthogonal_frame
    {M : Set K} (hM : M.Finite) {I : Type u} (v : I → LogValuation K ValueField)
    (ht : ∀ i, (v i).Trivial k) (l : Ultrafilter I)
    (hc : ∀ c : CappedMotion A M, ∀ᶠ i in (l : Filter I), c.letter.Contracts (v i) (c.cost (v i))) :
    ∃ F : CartierFrame A, ∀ᶠ i in (l : Filter I), F.Orthogonal (v i) := by
  obtain ⟨w, hwt, hw⟩ := exists_ultralimit v ht l
  -- All caps contract at the ultralimit, giving Abhyankar.
  have ha : w.IsAbhyankar k := by
    apply abhyankar_of_contract_caps A hM w
    intro c j f
    by_cases hj : c.letter.taylor j f = 0
    · simp [hj]
    have hf : f ≠ 0 := mt (by rintro rfl; exact map_zero _) hj
    rw [w.eq_value hj, w.eq_value hf, ← WithBot.coe_add, WithBot.coe_le_coe]
    exact (hw _ _ ((piecewiseLinear_value _).add (c.piecewiseLinear.nsmul j)) (piecewiseLinear_value f)).mpr
      ((hc c).mono fun _ h => h.value_le hj)
  obtain ⟨x, hx, horth, hxA⟩ := ha.exists_orthogonal_pBasis (ringChar k) A
  obtain ⟨g, hg, hg0, hg'⟩ := exists_denominator A hx
  refine ⟨⟨x, g, hxA, hg, hg0, hx, hg'⟩, ?_⟩
  -- Get shift caps priced at least at full cost. These inequalities,
  -- and these contractions, hold a.e., yielding orthogonality a.e.
  choose c d hd hs hprice using exists_shift_of_orthogonal A hM w hx horth
  have prices : ∀ᶠ i in (l : Filter I), ∀ j,
      (v i).value (x j) - (v i).value (d j) ≤ (c j).cost (v i) :=
    eventually_all.mpr fun j =>
      (hw _ _ ((piecewiseLinear_value _).sub (piecewiseLinear_value _)) (c j).piecewiseLinear).mp (hprice j)
  filter_upwards [prices, eventually_all.mpr (fun j => hc (c j))] with i hi hi'
  apply (logVolumeBound_zero_iff hx).mp
  rw [← smul_zero (Fintype.card (Fin (enatTrdeg k K).toNat))]
  apply logVolumeBound_of_shift hx hs hi'
  intro j
  rw [add_zero, (v i).eq_value (hd j), ← WithBot.coe_add]
  exact ((v i).le_value _).trans (WithBot.coe_le_coe.mpr (sub_le_iff_le_add'.mp (hi j)))

end

/-- Given finite marks, one can select finite sets of capped motions and Cartier frames
uniformly in the valuation. If every selected motion contracts at its cap, a selected
frame is orthogonal. -/
theorem exists_finite_orthogonality_test (M : Set K) (hM : M.Finite) :
    ∃ S : Set (CappedMotion A M), ∃ Z : Set (CartierFrame A),
      S.Finite ∧ Z.Finite ∧ ∀ v : LogValuation K ValueField, v.Trivial k →
        (∀ c ∈ S, c.letter.Contracts v (c.cost v)) →
        ∃ F ∈ Z, F.Orthogonal v := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A K
  classical
  by_contra! bad
  let I := Finset (CappedMotion A M) × Finset (CartierFrame A)
  choose v ht hc hfail using fun i : I => bad i.1 i.2 i.1.finite_toSet i.2.finite_toSet
  let l := Ultrafilter.of (atTop (α := I))
  have tails (i : I) : ∀ᶠ j in (l : Filter I), i ≤ j :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨F, orthogonal⟩ := exists_eventually_orthogonal_frame A hM v ht l
    (fun c => (tails ({c}, ∅)).mono fun i hi => hc i c (hi.1 (Finset.mem_singleton_self _)))
  obtain ⟨i, hg, hi⟩ := (orthogonal.and (tails (∅, {F}))).exists
  exact hfail i F (hi.2 (Finset.mem_singleton_self _)) hg

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion
