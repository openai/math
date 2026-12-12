module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Split

/-!
# Translating a block of variables

We derive the coefficient identity for Bose row translation.
Slice a series in variables `X ⊕ Y` by `Y`-degree. Each slice is a
monomial over `K⟦X⟧`. We translate the `Y` variables of each slice and add
back up (requiring coefficientwise convergence). Coefficients use
the polynomial Hasse calculus.

* `HasShift` says that the translated slices of a series sum to another
  series.
* `HasShift.coeff_formula` is the identity with binomial multipliers.
* `HasShift.of_poly` is the case of a `Y`-polynomial with arbitrary shifts.
* `HasShift.of_continuous` works on any series, given a continuous ring
  hom realizing the shift (e.g., formal-series substitution).

In applications `K` will have the discrete topology here, regardless
of any analytic prices; the resulting coefficient sums are finite.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Slices

open MvPowerSeries WithPiTopology
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

variable {K X Y : Type} [CommSemiring K]

/-- Include `Y`-polynomials into series. -/
def embed :
    MvPolynomial Y (MvPowerSeries X K) →+* MvPowerSeries (X ⊕ Y) K :=
  sumEquivRight.symm.toAlgHom.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom

/-- Coefficient series at given `Y` degree. -/
def slice (F : MvPowerSeries (X ⊕ Y) K) (e : Y →₀ ℕ) : MvPowerSeries X K :=
  coeff e (sumEquivRight F)

lemma coeff_flat (F : MvPowerSeries (X ⊕ Y) K) (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    coeff (d.sumElim e) F = coeff d (slice F e) :=
  (coeff_sumEquivRight F d e).symm

lemma sumEquivRight_embed (p : MvPolynomial Y (MvPowerSeries X K)) :
    sumEquivRight (embed p) = ↑p :=
  sumEquivRight.apply_symm_apply _

lemma slice_embed (p : MvPolynomial Y (MvPowerSeries X K)) (e : Y →₀ ℕ) :
    slice (embed p) e = MvPolynomial.coeff e p := by
  rw [slice, sumEquivRight_embed]
  rfl

lemma embed_X (y : Y) :
    embed (X := X) (K := K) (MvPolynomial.X y) = MvPowerSeries.X (.inr y) := by
  apply sumEquivRight.injective
  rw [sumEquivRight_embed, MvPolynomial.coe_X, sumEquivRight_X_inr]

lemma embed_C [Finite X] (p : MvPowerSeries X K) :
    embed (Y := Y) (MvPolynomial.C p) = rename Sum.inl p := by
  apply sumEquivRight.injective
  rw [sumEquivRight_embed, MvPolynomial.coe_C, sumEquivRight_rename_inl]

lemma slice_mul_rename [Finite X]
    (F : MvPowerSeries (X ⊕ Y) K) (p : MvPowerSeries X K) (e : Y →₀ ℕ) :
    slice (F * rename Sum.inl p) e = slice F e * p := by
  rw [slice, map_mul, sumEquivRight_rename_inl, coeff_mul_C, slice]

variable [TopologicalSpace K]

lemma hasSum_slice (F : MvPowerSeries (X ⊕ Y) K) :
    HasSum (fun e => embed (MvPolynomial.monomial e (slice F e))) F := by
  classical
  rw [hasSum_iff_hasSum_coeff]
  intro i
  obtain ⟨⟨d, e⟩, rfl⟩ := sumIndex.surjective i
  rw [show sumIndex (d, e) = d.sumElim e from rfl]
  simp only [coeff_flat, slice_embed, MvPolynomial.coeff_monomial]
  let f n := coeff d (if n = e then slice F n else 0)
  rw [show coeff d (slice F e) = f e by simp [f]]
  exact hasSum_single (f := f) e fun n hn => by simp [f, hn]

/-- Translate slice-by-slice. -/
def HasShift (a : Y → MvPowerSeries X K) (F G : MvPowerSeries (X ⊕ Y) K) : Prop :=
  HasSum (fun e =>
    embed (MvPolynomial.translate a (MvPolynomial.monomial e (slice F e)))) G

namespace HasShift

lemma of_poly (a : Y → MvPowerSeries X K) (p : MvPolynomial Y (MvPowerSeries X K)) :
    HasShift a (embed p) (embed (MvPolynomial.translate a p)) := by
  simp only [HasShift, slice_embed]
  have h := congrArg (fun q => embed (MvPolynomial.translate a q)) (MvPolynomial.as_sum p)
  simp only [map_sum] at h
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun e he => ?_
  simp only [MvPolynomial.mem_support_iff, not_not] at he
  simp [he]

variable [Finite X] {a : Y → MvPowerSeries X K}

lemma of_continuous (f : MvPowerSeries (X ⊕ Y) K →+* MvPowerSeries (X ⊕ Y) K)
    (hf : Continuous f)
    (hc : ∀ p, f (rename Sum.inl p) = rename Sum.inl p)
    (hx : ∀ y, f (MvPowerSeries.X (.inr y)) = MvPowerSeries.X (.inr y) + rename Sum.inl (a y))
    (F : MvPowerSeries (X ⊕ Y) K) : HasShift a F (f F) := by
  have h (p) : embed (MvPolynomial.translate a p) = f (embed p) := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.translate_C, embed_C, hc]
    | add _ _ i j => simp only [map_add, i, j]
    | mul_X _ _ i =>
      simp only [map_mul, i, MvPolynomial.translate_X, map_add, embed_X, embed_C, hx, add_comm]
  exact ((hasSum_slice F).map f hf).congr_fun fun _ => h _

/-- A branch with index `j` requests an extra multiplier and extra row
degrees directly on the *untranslated* series. -/
lemma coeff_formula {F G : MvPowerSeries (X ⊕ Y) K} (h : HasShift a F G)
    (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    HasSum (fun j =>
      coeff (d.sumElim (e + j)) (F * rename Sum.inl (j.prod fun y n => a y ^ n)) *
        ((e + j).choose e : K)) (coeff (d.sumElim e) G) := by
  have hs := hasSum_iff_hasSum_coeff.mp h (d.sumElim e)
  simp only [coeff_flat, slice_embed, MvPolynomial.coeff_translate_monomial] at hs
  simp only [coeff_flat, slice_mul_rename]
  -- discard terms indexed by degrees not dominating e
  refine (((add_right_injective e).hasSum_iff ?_).mpr hs).congr_fun (fun j => ?_)
  · intro i hi
    have hle : ¬ e ≤ i := fun h => hi ⟨i - e, add_tsub_cancel_of_le h⟩
    rw [Finsupp.choose_eq_zero_iff.mpr hle]
    simp
  · rw [Function.comp_apply, add_tsub_cancel_left, mul_assoc, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul, mul_comm]

end HasShift

end OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
