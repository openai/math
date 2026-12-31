module

public import OAI.NumberTheory.Langlands.Bose.Columns.Book
import OAI.NumberTheory.Langlands.Bose.Columns.Book.Sweep
import OAI.NumberTheory.Langlands.Bose.Single.Row
import OAI.NumberTheory.Langlands.Bose.Single.Reroot
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product

/-!
# Three lists

Start with roots; aim for all coordinate taps at incident endpoints.
The sweep bound on cost gain, by comparison to row prices, must be
sharp in total; hence also for each intermediate list.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Columns.Book

open _root_.MeasureTheory Tensor

variable {E K I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] [Fintype I] [DecidableEq I] [Fintype J] (B : Book E K I J)

open Roots MvPolynomial

private def rows := ∏ i, (B.row i).sheet B.σ.b (X i : MvPolynomial I K)

private theorem extract_rows (m : I → ℕ) (n : ∀ i, (B.row i).I → ℕ) :
    extract B.R.q m (∏ i, ∏ k, X i ^ n i k) =
      ∏ i, (Single.entry B.R.q (m i, n i) : K) := by
  let s := fun i => ∑ k, n i k
  have eq : (∏ i, ∏ k, X i ^ n i k) = (mon X s : MvPolynomial I K) := by
    simp [mon, s, Finset.prod_pow_eq_pow_sum]
  rw [eq, mon_X, extract_apply, coeff_monomial]
  simp only [Single.entry, Finset.prod_boole, Finset.mem_univ, forall_const, forall_and]
  simp only [forall_comm (α := I) (β := B.R.q ≠ 0)]
  simp [fin.injective.eq_iff, eq_comm, s, allowed, funext_iff, ite_and]

private theorem factor :
    B.back.applyTo B.rows =
      ∏ i, Single.row B.R.q B.σ.b (B.R.o i) (B.row i).e := by
  simp only [rows, Fan.sheet, tap, Sheet.prod_mk, back, base_apply, lower,
    Sheet.zipWith_mk, Single.row]
  refine Sheet.reindex (Equiv.arrowProdEquivProdArrow ..).symm ?_ ?_ ?_
  · simp [fmt, Single.format, forall_and]
  · simp [fmt, Single.format, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  · exact fun _ => (B.extract_rows _ _).symm

variable (complete : ∀ j i, B.L j i ≠ 0 → ∃ k, B.a k = B.a j ∧ B.L k = coord i)

include complete in
private theorem finish_le : bill B.σ.p B.back B.rows ≤ B.cost Finset.univ := by
  have del : Under B.σ.p B.back 1 (B.probe Finset.univ) :=
    .del_finset_prod fun _ _ => B.σ.tap_del _ _ _
  refine (Free.under (Free.finset_prod fun i _ => Free.finset_prod fun k _ => ?_) del).le
  cases k with
  | none => exact B.R.base_taps B.σ _ i
  | some j =>
    obtain ⟨k,e,f⟩ := complete _ _ j.property
    have h : Taps _ _ _ (form (B.L k)) (B.a k) :=
      B.taps _ (c := .inr k) (Finset.mem_univ k)
    rw [e,f, form_coord] at h
    exact h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private theorem total :
    bill B.σ.p B.back B.rows = ↑(∫ z, B.ceiling z ∂B.μ) := by
  unfold ceiling
  rw [bill, factor, B.σ.sheet.finset_prod,
    integral_finsetSum _ (fun i _ => B.int_row i)]
  let g : ℝ →+ EReal := ⟨⟨_, EReal.coe_zero⟩, EReal.coe_add⟩
  refine Eq.trans ?_ (map_sum g _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Single.readout_row]
  exact (Single.price_eq _ _ _ (B.row i)).symm.trans
    (Single.full B.σ B.cut B.euc (B.member i) (B.peak i))

include complete in
public theorem tight (s : Finset J) : B.cost s = ↑(B.value s) := by
  have start : B.cost ∅ ≤ ↑(B.value ∅) := by
    rw [cost, probe, Finset.prod_empty, back, B.R.bill_base_one B.σ, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    exact integral_nonneg (B.nonneg ∅)
  have finish : ↑(B.value Finset.univ) ≤ B.cost Finset.univ := by
    refine le_trans ?_ (B.finish_le complete)
    rw [B.total, EReal.coe_le_coe_iff]
    exact integral_mono (B.integrable _) B.int_ceiling (B.le_ceiling _)
  have cancel (v : ℝ) : (v : EReal) + ↑(-v) = 0 := by
    rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  have e : B.cost s + ↑(-B.value s) = 0 :=
    le_antisymm
      ((B.sweep (Finset.empty_subset s)).trans ((add_le_add start le_rfl).trans (cancel _).le))
      (((cancel _).ge.trans (add_le_add finish le_rfl)).trans (B.sweep (Finset.subset_univ s)))
  rw [← zero_add (B.cost s), ← cancel (B.value s), add_assoc, add_comm _ (B.cost s), e, add_zero]

end OAI.NumberTheory.Langlands.Bose.Columns.Book
