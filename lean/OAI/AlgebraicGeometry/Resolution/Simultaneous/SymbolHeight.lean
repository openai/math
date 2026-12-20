module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Basic
public import OAI.RingTheory.Dimension.TranscendenceDegree
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import OAI.RingTheory.LogValuation.Abhyankar

/-!
# Height by graded independence

For a set of marks and a valuation, consider the transcendence degree contributed
by symbols of marks in the associated graded ring. This height is bounded
by the transcendence degree of the whole extension.

If a motion contracts strictly on the old marks and equality holds at positive
order on a new mark, then the symbol height increases by at least one. The
induced motion on the graded ring fixes the old symbols. A symbol moved by
it is transcendental over the fixed algebra.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

open PowerSeries

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : LogValuation K Γ} {σ : FormalMotion A} {c : Γ}

namespace FormalMotion

/-! ## Induced motion on the associated graded -/

private lemma shift_lt {x : WithBot Γ} {d a : Γ} : x < ↑(d - a) ↔ x + ↑a < ↑d := by
  rw [← WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := a)), ← WithBot.coe_add,
    sub_add_cancel]

namespace Contracts

variable (h : σ.Contracts v c)

include h in
private lemma bound {d : Γ} {x : K} (hx : v x ≤ d) (j : ℕ) :
    v (σ.taylor j x) ≤ ↑(d - j • c) := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := j • c)), ← WithBot.coe_add,
    sub_add_cancel]
  exact (h j x).trans hx

/-- The motion induced on the graded ring by taking initial forms coefficientwise
(with parameter of degree the letter cost). -/
def gradedSeries : v.AssociatedGraded →+* v.AssociatedGraded⟦X⟧ :=
  v.gradedLift (fun d x => PowerSeries.mk fun j => v.initialForm (d - j • c) (σ.taylor j x))
    (by
      intro d x hx
      refine PowerSeries.ext fun j => ?_
      rw [coeff_mk, map_zero]
      exact v.initialForm_eq_zero_of_lt (shift_lt.mpr ((h j x).trans_lt hx)))
    (by
      intro d x y hx hy
      refine PowerSeries.ext fun j => ?_
      rw [map_add, coeff_mk, coeff_mk, coeff_mk, map_add]
      exact v.initialForm_add (h.bound hx j) (h.bound hy j))
    (by
      refine PowerSeries.ext fun j => ?_
      rw [coeff_one, coeff_mk, taylor_one]
      split
      · subst j; simp
      · exact v.initialForm_zero _)
    (by
      intro d e x y hx hy
      refine PowerSeries.ext fun j => ?_
      rw [coeff_mul, coeff_mk, taylor_mul, v.initialForm_sum]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [coeff_mk, coeff_mk, ← Finset.mem_antidiagonal.mp hp, add_nsmul, add_sub_add_comm]
        exact v.initialForm_mul (h.bound hx _) (h.bound hy _)
      · intro p hp
        rw [v.map_mul, ← Finset.mem_antidiagonal.mp hp, add_nsmul, add_sub_add_comm,
          WithBot.coe_add]
        exact add_le_add (h.bound hx _) (h.bound hy _))

lemma coeff_gradedSeries_initialForm {d : Γ} {x : K} (hx : v x ≤ d) (j : ℕ) :
    coeff j (h.gradedSeries (v.initialForm d x)) = v.initialForm (d - j • c) (σ.taylor j x) := by
  rw [gradedSeries, v.gradedLift_initialForm _ _ _ _ _ hx, coeff_mk]

lemma constantCoeff_gradedSeries (z : v.AssociatedGraded) :
    constantCoeff (h.gradedSeries z) = z := by
  induction z using v.graded_induction with
  | initialForm d x hx =>
    rw [← coeff_zero_eq_constantCoeff, h.coeff_gradedSeries_initialForm hx]
    simp
  | add _ _ hz ht => rw [map_add, map_add, hz, ht]

lemma gradedSeries_algebraMap [v.Trivial k] (a : k) :
    h.gradedSeries (algebraMap k v.AssociatedGraded a) = C (algebraMap k v.AssociatedGraded a) := by
  refine PowerSeries.ext fun j => ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simp [h.constantCoeff_gradedSeries]
  · rw [← v.initialForm_algebraMap, h.coeff_gradedSeries_initialForm (v.trivial_le a),
      coeff_C, taylor_algebraMap,
      ite_eq_right hj, ite_eq_right hj, v.initialForm_zero]

/-- StrictlyContracts contraction on one element says the induced motion fixes its symbol. -/
lemma fixed_principalSymbol (x : K) :
    h.gradedSeries (v.principalSymbol x) = C (v.principalSymbol x) ↔
      (x ≠ 0 → ∀ j, 0 < j → v (σ.taylor j x) + ↑(j • c) < v x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← v.initialForm_value, v.eq_value hx]
  constructor
  · intro hfix _ j hj
    rw [← shift_lt]
    refine lt_of_le_of_ne (h.bound (v.le_value x) j) (v.initialForm_eq_zero.mp ?_)
    rw [← h.coeff_gradedSeries_initialForm (v.le_value x), hfix, coeff_C, ite_eq_right hj.ne']
  · intro hl
    refine PowerSeries.ext fun j => ?_
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [h.constantCoeff_gradedSeries]
    · rw [coeff_C, ite_eq_right hj.ne', h.coeff_gradedSeries_initialForm (v.le_value x)]
      exact v.initialForm_eq_zero_of_lt (shift_lt.mpr (hl hx j hj))

end Contracts
end FormalMotion

/-! ## Algebraic elements cannot move -/

/-- A motion witnessing a jump in transcendence degree. -/
private lemma enatTrdeg_add_one_le_of_motion {R : Type*} [CommRing R] [Algebra k R] [IsDomain R]
    {B D : Subalgebra k R} (hBD : B ≤ D) (f : R →+* R⟦X⟧)
    (hf : ∀ z, constantCoeff (f z) = z)
    (fixed : ∀ z ∈ B, f z = C z)
    (moves : ∃ z ∈ D, f z ≠ C z) :
    enatTrdeg k B + 1 ≤ enatTrdeg k D := by
  let : Algebra B D := (Subalgebra.inclusion hBD).toAlgebra
  have : FaithfulSMul B D :=
    (faithfulSMul_iff_algebraMap_injective B D).mpr (Subalgebra.inclusion_injective hBD)
  have : IsScalarTower k B D :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine le_trans (add_le_add le_rfl ?_) (enatTrdeg_add_le k B D)
  rw [Order.one_le_iff_ne_zero]
  intro halg
  obtain ⟨z, hzD, hne⟩ := moves
  have hz : IsAlgebraic B z := by
    let ι : D →ₐ[B] R :=
      { D.val with
        commutes' _ := rfl }
    exact ((enatTrdeg_eq_zero_iff.mp halg).1 ⟨z, hzD⟩).algHom ι
  have hz' : IsAlgebraic B (f z - C z) := by
    let f' : R →ₐ[B] R⟦X⟧ :=
      { f with
        commutes' b := fixed b b.property }
    let c' : R →ₐ[B] R⟦X⟧ :=
      { C with
        commutes' _ := rfl }
    exact (hz.algHom f').sub (hz.algHom c')
  -- A nonzero algebraic series must divide a nonzero element of the base,
  -- impossible here since its constant term vanishes.
  obtain ⟨b, hb, s, he⟩ := hz'.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne))
  apply hb
  refine Subtype.ext ?_
  change C (b : R) = _ at he
  change (b : R) = 0
  simpa only [constantCoeff_C, map_mul, map_sub, hf, sub_self, zero_mul] using
    congrArg constantCoeff he

/-! ## Height -/

public section

variable (k v) in
/-- Transcendence degree of the symbols of marks. -/
def symbolHeight (h : v.Trivial k) (M : Set K) : ℕ∞ :=
  enatTrdeg k (Algebra.adjoin k (v.principalSymbol '' M))

variable (k v) in
lemma symbolHeight_le (h : v.Trivial k) (M : Set K) :
    symbolHeight k v h M ≤ enatTrdeg k K :=
  (enatTrdeg_subalgebra_le _).trans (v.enatTrdeg_graded_le k)

lemma symbolHeight_mono (h : v.Trivial k) {M N : Set K} (hs : M ⊆ N) :
    symbolHeight k v h M ≤ symbolHeight k v h N :=
  enatTrdeg_subalgebra_mono (Algebra.adjoin_mono (Set.image_mono hs))

/-- If a motion contracts at cost `c` and at a strictly larger cost on the old marks,
equality at positive order on a new mark increases the symbol height by at least one. -/
lemma symbolHeight_add_one_le {M N : Set K} {C : Γ}
    (h : v.Trivial k) (hs : M ⊆ N) (con : σ.Contracts v c) (lt : c < C)
    (fix : ∀ f ∈ M, ∀ j, v (σ.taylor j f) + ↑(j • C) ≤ v f)
    (moves : ∃ f ∈ N, f ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧ v f ≤ v (σ.taylor j f) + ↑(j • c)) :
    symbolHeight k v h M + 1 ≤ symbolHeight k v h N := by
  unfold symbolHeight
  refine enatTrdeg_add_one_le_of_motion (Algebra.adjoin_mono (Set.image_mono hs))
    con.gradedSeries con.constantCoeff_gradedSeries ?_ ?_
  · intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem _ hz =>
      obtain ⟨f, hf, rfl⟩ := hz
      refine (con.fixed_principalSymbol f).mpr fun h0 j hj => ?_
      by_cases hbot : v (σ.taylor j f) = ⊥
      · rw [hbot, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr (v.ne_bot h0)
      · exact lt_of_lt_of_le (WithBot.add_lt_add_left hbot
          (WithBot.coe_lt_coe.mpr (nsmul_lt_nsmul_right hj.ne' lt))) (fix f hf j)
    | algebraMap a => exact con.gradedSeries_algebraMap a
    | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul _ _ _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  · obtain ⟨f, hf, h0, j, hj, hmove⟩ := moves
    exact ⟨v.principalSymbol f, Algebra.subset_adjoin ⟨f, hf, rfl⟩,
      fun he => hmove.not_gt ((con.fixed_principalSymbol f).mp he h0 j hj)⟩

end
end OAI.AlgebraicGeometry.Resolution.Simultaneous
