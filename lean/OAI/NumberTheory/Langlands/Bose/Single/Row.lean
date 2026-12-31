module

public import OAI.NumberTheory.Langlands.Bose.Single
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product
import Mathlib.Data.Fintype.BigOperators

/-! # One-row arrays realized by polynomial readout -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


namespace Single
open MvPolynomial _root_.MeasureTheory Roots

variable {E K ι : Type} [Field K] [Fintype ι]

def format (b : ℝ) (o : AffineEnd E) (a : ι → AffineEnd E) :
    SFormat E (ℕ × (ι → ℕ)) :=
  (SFormat.single o.1 (fun n : ℕ => -(n*(o.2/b)))).prod
    (SFormat.pi fun i => .single (a i).1 (fun n : ℕ => n*((a i).2/b)))

def entry (q : ℕ) (j : ℕ × (ι → ℕ)) : K :=
  if (q ≠ 0 → j.1 < q) ∧ j.1 = ∑ i, j.2 i then 1 else 0

def row (q : ℕ) (b : ℝ) (o : AffineEnd E) (a : ι → AffineEnd E) : Sheet E K :=
  .mk (format b o a) (entry q)

def plus (o : AffineEnd E) (a : ι → AffineEnd E) : Fan E :=
  ⟨Option ι, fun i => i.elim o a⟩

theorem plus_sheet (b) (o : AffineEnd E) (a : ι → AffineEnd E) {A} [CommRing A] (y : A) :
    (plus o a).sheet b y = tap b o y * ∏ i, tap b (a i) y :=
  Fintype.prod_option _


variable (q : ℕ) (b : ℝ) (o : AffineEnd E) (a : ι → AffineEnd E)

private theorem extract_prod (m : ℕ) (n : ι → ℕ) :
    extract q (fun _ : Unit => m) (∏ i, X () ^ n i) = (entry q (m, n) : K) := by
  have eq : (∏ i, (X () : MvPolynomial Unit K) ^ n i) =
      mon X (fun _ => ∑ i, n i) := by
    rw [Finset.prod_pow_eq_pow_sum]
    simp [mon]
  rw [eq, extract_apply, mon_X, coeff_monomial]
  simp [entry, allowed, funext_iff, eq_comm, ite_and]

theorem readout_row :
    ((root q o).base K b).applyTo (∏ i, tap b (a i) (X ())) = row q b o a := by
  simp only [tap, Sheet.prod_mk, base_apply, lower, Sheet.zipWith_mk, row]
  symm
  refine Sheet.reindex (.prodCongr (Equiv.funUnique Unit ℕ).symm (.refl _)) ?_ ?_ ?_
  · simp [fmt, root, format]
  · simp [fmt, root, format, finsum_eq_sum_of_fintype]
  · exact fun j => extract_prod q _ _

theorem peak_plus (h : ∀ i, (a i).2 < o.2) : (plus o a).Peak o := by
  refine ⟨⟨none, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  cases i with
  | none => exact .inl rfl
  | some i => exact .inr (h i)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : Stage E K)

theorem cost_row :
    σ.p.cost (row q σ.b o a) = price σ q o (plus o a) := by
  rw [← readout_row, price_eq, plus_sheet]
  refine le_antisymm (((σ.tap_del _ _ _).del_left _).le) ?_
  rw [mul_comm]
  exact Under.le ((root q o).base_taps σ _ ())

theorem row_formula [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hok : CutOK K q) (hd : σ.dist = fun v => ‖v‖) (h : ∀ i, (a i).2 < o.2) :
    σ.p.cost (row q σ.b o a) =
      ↑(∫ z, (plus o a).prof z - aff o z ∂cutNu E σ.b q) := by
  rw [cost_row, formula σ q o hok hd (peak_plus _ _ h)]

end Single
end OAI.NumberTheory.Langlands.Bose
