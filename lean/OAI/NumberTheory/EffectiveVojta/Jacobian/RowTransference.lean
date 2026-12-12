module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Short rows for the base equations

For an integer tuple avoiding small linear relations and any sufficiently
large modulus, we construct a nonsingular matrix of short rows, each congruent
to a multiple of the tuple. The absence of short vectors in the dual lattice
lets us approximate a small multiple of the identity with even smaller error
by inhomogeneous transference.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open Fintype (card)
open OAI.NumberTheory.Transcendence.Arith

variable {I : Type}

private def grid (a : I → ℤ) (t : ℤ) : AddSubgroup (I → ℝ) where
  carrier := {z | ∃ (u : ℤ) (w : I → ℤ), ∀ i, z i = ↑(u * a i + t * w i)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨u, w, hx⟩ ⟨v, b, hy⟩
    exact ⟨u + v, w + b, fun i => by simp [hx, hy]; ring⟩
  neg_mem' := by
    rintro x ⟨u, w, hx⟩
    exact ⟨-u, -w, fun i => by simp [hx]; ring⟩

variable {a : I → ℤ} {t : ℤ} {A E : ℝ}

/-- Use the usual range for the coefficient of `a`. -/
private lemma grid_rep (ht : t ≠ 0) {z : I → ℝ} (hz : z ∈ grid a t) :
    ∃ (u : ℤ) (w : I → ℤ), |(u : ℝ)| ≤ |(t : ℝ)| ∧
      ∀ i, z i = ↑(u * a i + t * w i) := by
  obtain ⟨b, w, hz⟩ := hz
  refine ⟨b % t, fun i => w i + (b / t) * a i, ?_, fun i => ?_⟩
  · norm_cast
    rw [abs_of_nonneg (Int.emod_nonneg b ht)]
    exact (Int.emod_lt_abs b ht).le
  · rw [hz]
    congr 1
    linear_combination - (a i) * Int.emod_add_mul_ediv b t

variable [Fintype I]

private lemma dual_zero (ht : t ≠ 0) (hA : ∀ i, |(a i : ℝ)| ≤ A) (hE : 0 < E)
    (hsize : card I * E * A < |(t : ℝ)|)
    (avoid : ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ E) → b ⬝ᵥ a = 0 → b = 0)
    (y : I → ℝ) (hy : ∀ i, |y i| ≤ E / |(t : ℝ)|)
    (hdual : ∀ z ∈ grid a t, ∃ n : ℤ, y ⬝ᵥ z = n) :
    y = 0 := by
  classical
  have hne : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hp := abs_pos.mpr hne
  -- Pairing with a is integral and too small, so zero.
  let x : I → ℝ := fun i => a i
  obtain ⟨n, hn⟩ := hdual x ⟨1, 0, by simp [x]⟩
  have hn' : |(n : ℝ)| < 1 := calc
    _ = |∑ i, y i * x i| := congrArg _ hn.symm
    _ ≤ ∑ _i : I, E / |(t : ℝ)| * A := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hy i) (hA i) (abs_nonneg _) (by positivity)
    _ < 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_mul_eq_mul_div,
        ← mul_div_assoc, ← mul_assoc, div_lt_one hp]
      exact hsize
  have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hn')
  -- Pairing with axes shows ty is integral, so invoke avoidance.
  have claim (i : I) : ∃ m : ℤ, y i * t = m := by
    rw [← dotProduct_single]
    exact hdual _ ⟨0, Pi.single i 1, fun j => by
      by_cases h : j = i <;> simp [h]⟩
  choose b hb using claim
  have zero : b = 0 := by
    apply avoid
    · intro i
      rw [← hb, abs_mul]
      exact (le_div_iff₀ hp).mp (hy i)
    · apply Int.cast_injective (α := ℝ)
      simp_rw [dotProduct, Int.cast_sum, Int.cast_mul, ← hb,
        mul_right_comm _ (t : ℝ), ← Finset.sum_mul]
      change (y ⬝ᵥ x) * t = _
      rw [hn, hn0, Int.cast_zero, zero_mul]
  ext i
  exact (mul_eq_zero.mp (by rw [hb, zero]; simp)).resolve_right hne

private lemma near_diagonal [DecidableEq I] (M : Matrix I I ℝ) {r S : ℝ} (hr : 0 ≤ r)
    (h : card I * r < S / 2)
    (approx : ∀ i, ‖M i - Pi.single i (S / 2)‖ ≤ r) :
    M.det ≠ 0 ∧ ∀ i j, |M i j| ≤ S := by
  have diff (i j) : |M i j - (Pi.single i (S / 2) : I → ℝ) j| ≤ r :=
    (norm_le_pi_norm (_ - _) j).trans (approx i)
  constructor
  · apply det_ne_zero_of_sum_row_lt_diag
    intro i
    simp only [Real.norm_eq_abs]
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase i, r := Finset.sum_le_sum fun j hj => by
        simpa [(Finset.mem_erase.mp hj).1] using diff i j
      _ < S / 2 - r := by
        rwa [lt_sub_iff_add_lt, Finset.sum_erase_add _ (fun _ => r) (Finset.mem_univ i),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ M i i := sub_le_comm.mp (abs_sub_le_iff.mp (by simpa using diff i i)).2
      _ ≤ _ := le_abs_self _
  · intro i j
    have : Nonempty I := ⟨i⟩
    have h1 : (1 : ℝ) ≤ card I := by exact_mod_cast Fintype.card_pos
    have h2 := (le_mul_of_one_le_left hr h1).trans h.le
    calc
      _ ≤ ‖M i‖ := norm_le_pi_norm _ _
      _ ≤ ‖M i - Pi.single i (S / 2)‖ + S / 2 := by
        simpa only [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg (hr.trans h2)] using
          norm_le_norm_sub_add (M i) (Pi.single i (S / 2))
      _ ≤ S := by rw [← le_sub_iff_add_le, sub_half]; exact (approx i).trans h2

/-- Prepare all short rows. The modulus must be large compared with
`#I` times the size bound `A` times the exclusion radius `E`.
With `E` large this lets us choose a row-entry bound `S` much smaller than
the absolute value of the modulus (the precise condition is `hmargin`). -/
public theorem exists_short_rows [DecidableEq I] (ht : t ≠ 0)
    (hA : ∀ i, |(a i : ℝ)| ≤ A) (hE : 0 < E)
    (hsize : card I * E * A < |(t : ℝ)|)
    (avoid : ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ E) → b ⬝ᵥ a = 0 → b = 0)
    {S : ℝ} (hS : S ≤ |(t : ℝ)|)
    (hmargin : (card I : ℝ) ^ 3 * |(t : ℝ)| / E < S / 2) :
    ∃ (v : Matrix I I ℤ) (u : I → ℤ) (w : I → I → ℤ), v.det ≠ 0 ∧
      (∀ i j, v i j = u i * a j + t * w i j) ∧
      (∀ i j, |(v i j : ℝ)| ≤ S) ∧
      (∀ i, |(u i : ℝ)| ≤ |(t : ℝ)|) ∧
      (∀ i j, |(w i j : ℝ)| ≤ 1 + A) := by
  have hp : 0 < |(t : ℝ)| := abs_pos.mpr (by exact_mod_cast ht)
  have row (i : I) := TransferLaws.assemblyStep.real (grid a t).toIntSubmodule
    (Pi.single i (S / 2)) _ (div_pos hE hp) (fun y hy hd =>
      ⟨0, by rw [dual_zero ht hA hE hsize avoid y hy hd]; norm_num⟩)
  choose z hz approx using row
  choose u w hu hw using fun i => grid_rep ht (hz i)
  let v : Matrix I I ℤ := Matrix.of fun i j => u i * a j + t * w i j
  have cast : v.map (fun x => (x : ℝ)) = Matrix.of z :=
    Matrix.ext fun i j => (hw i j).symm
  have margin : card I * ((card I : ℝ) ^ 2 / (E / |(t : ℝ)|)) < S / 2 := by
    rwa [← mul_div_assoc, ← pow_succ', div_div_eq_mul_div]
  obtain ⟨hdet, small⟩ := near_diagonal (Matrix.of z) (by positivity) margin approx
  refine ⟨v, u, w, ?_, fun _ _ => rfl, ?_, hu, ?_⟩
  · exact_mod_cast (show (v.det : ℝ) ≠ 0 by rwa [Int.cast_det, cast])
  · rw [← cast] at small
    exact small
  intro i j
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_one, ← abs_mul,
    show (t : ℝ) * w i j = z i j - u i * (a j : ℝ) by simp [hw]]
  refine (abs_sub ..).trans (add_le_add ((small i j).trans hS) ?_)
  rw [abs_mul]
  exact mul_le_mul (hu i) (hA j) (abs_nonneg _) hp.le

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
