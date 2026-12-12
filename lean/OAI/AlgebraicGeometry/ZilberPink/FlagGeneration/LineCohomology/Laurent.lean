module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Laurent polynomial coefficient bookkeeping

Used for the LineCohomology two-patch argument. We use Mathlib's Laurent polynomials throughout.
Here we set up some convenience lemmas and notation.
-/

open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]

abbrev LP (R : Type) [CommRing R] := LaurentPolynomial R

/-- Coefficient evaluation, as linear map. -/
def cf (k : ℤ) : LP R →ₗ[R] R where
  toFun p := p.coeff k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cf_ext {p q : LP R} (h : ∀ k, cf k p = cf k q) : p = q :=
  LaurentPolynomial.ext h

lemma cf_single (k j : ℤ) (r : R) :
    cf k (.single j r) = if j = k then r else 0 :=
  Finsupp.single_apply

@[simp] lemma cf_T (k j : ℤ) :
    cf k (T j : LP R) = if j = k then 1 else 0 :=
  T_apply ..

@[simp] lemma cf_C (k : ℤ) (r : R) :
    cf k (C r) = if k = 0 then r else 0 :=
  C_apply ..

@[simp] lemma cf_one (k : ℤ) :
    cf k (1 : LP R) = if k = 0 then 1 else 0 :=
  cf_C k (1:R)

lemma cf_C_mul (k : ℤ) (r : R) (p : LP R) :
    cf k (C r * p) = r * cf k p := by
  rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

lemma cf_mul_T (k : ℤ) (p : LP R) (j : ℤ) :
    cf k (p * T j) = cf (k-j) p := by
  simpa only [← sub_eq_add_neg, mul_one] using!
    AddMonoidAlgebra.coeff_mul_single_apply p 1 j k

lemma cf_T_mul (k j : ℤ) (p : LP R) :
    cf k (T j * p) = cf (k-j) p := by rw [mul_comm, cf_mul_T]

lemma cf_mul (k : ℤ) (p q : LP R) :
    cf k (p*q) = ∑ j ∈ p.coeff.support, cf j p * cf (k-j) q := by
  simpa only [sub_eq_neg_add, Finsupp.sum] using!
    AddMonoidAlgebra.coeff_mul_apply_left p q k

lemma mem_sup {p : LP R} {k : ℤ} :
    k ∈ p.coeff.support ↔ cf k p ≠ 0 := Finsupp.mem_support_iff

@[simp] lemma cf_invert (k : ℤ) (p : LP R) :
    cf k (invert p) = cf (-k) p := invert_apply ..

@[simp] lemma cf_toLaurent (k : ℕ) (f : R[X]) :
    cf k f.toLaurent = f.coeff k := by
  change (f.toLaurent).coeff _ = _
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective ..

lemma cf_toLaurent_neg {k : ℤ} (h : k < 0) (f : R[X]) :
    cf k f.toLaurent = 0 := by
  change (f.toLaurent).coeff _ = _
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i,rfl⟩; exact (Int.natCast_nonneg i).not_gt h)

lemma cf_toLaurent' (k : ℤ) (f : R[X]) :
    cf k f.toLaurent = if 0 ≤ k then f.coeff k.toNat else 0 := by
  split
  · rw [← cf_toLaurent, Int.toNat_of_nonneg ‹_›]
  · exact cf_toLaurent_neg (by omega) _

@[simp] lemma coeff_truncLP (p : LP R) (k : ℕ) :
    (LaurentPolynomial.trunc p).coeff k = cf k p := by
  rfl

/-- Apply base change coefficientwise. -/
def lmap (φ : R →+* S) : LP R →+* LP S :=
  AddMonoidAlgebra.mapRingHom ℤ φ

section
variable (φ : R →+* S)

@[simp] lemma cf_lmap (k : ℤ) (p : LP R) :
    cf k (lmap φ p) = φ (cf k p) := rfl
lemma lmap_single (k : ℤ) (r : R) :
    lmap φ (.single k r) = .single k (φ r) := by
  apply cf_ext; intro; simp only [cf_lmap, cf_single, apply_ite φ, map_zero]
@[simp] lemma lmap_T (k : ℤ) : lmap φ (T k) = T k := by simp only [T, lmap_single, map_one]
@[simp] lemma lmap_C (r : R) : lmap φ (C r) = C (φ r) := lmap_single ..
@[simp] lemma lmap_invert (p : LP R) : lmap φ (invert p) = invert (lmap φ p) := by
  apply cf_ext; simp
@[simp] lemma lmap_toLaurent (p : R[X]) :
    lmap φ p.toLaurent = (p.map φ).toLaurent := by
  apply cf_ext; simp [cf_toLaurent', apply_ite φ]
lemma lmap_smul (r : R) (p : LP R) : lmap φ (r • p) = φ r • lmap φ p := by
  apply cf_ext; simp

end

/-- Scale each coefficient. -/
def alter (a : ℤ → R) : LP R →ₗ[R] LP R where
  toFun p := .ofCoeff (Finsupp.onFinset p.coeff.support
    (fun k => a k * p.coeff k) fun k h => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h))
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

@[simp] lemma cf_alter (k : ℤ) (a : ℤ → R) (p : LP R) :
    cf k (alter a p) = a k * cf k p := rfl

/-- Keep only powers in s. -/
def trim (s : Set ℤ) : LP R →ₗ[R] LP R :=
  alter (s.indicator fun _ => 1)

lemma cf_trim (k : ℤ) (s : Set ℤ) [Decidable (k ∈ s)] (p : LP R) :
    cf k (trim s p) = if k ∈ s then cf k p else 0 := by
  simp [trim, Set.indicator_apply]

lemma cf_trim_mem {k : ℤ} {s : Set ℤ} (h : k ∈ s) (p : LP R) :
    cf k (trim s p) = cf k p := by classical rw [cf_trim, ite_eq_left h]

lemma cf_trim_notMem {k : ℤ} {s : Set ℤ} (h : k ∉ s) (p : LP R) :
    cf k (trim s p) = 0 := by classical rw [cf_trim, ite_eq_right h]

@[simp] lemma lmap_trim (φ : R →+* S) (s : Set ℤ) (p : LP R) :
    lmap φ (trim s p) = trim s (lmap φ p) := by
  classical
  exact cf_ext fun k => by rw [cf_lmap, cf_trim, cf_trim, cf_lmap, apply_ite φ, map_zero]

lemma trim_compl (s : Set ℤ) (p : LP R) :
    trim sᶜ p = p - trim s p := by
  classical
  exact cf_ext fun k => by
    rw [cf_trim, map_sub, cf_trim]; by_cases h : k ∈ s <;> simp [h]

/-- z derivative. -/
def dz : LP R →ₗ[R] LP R :=
  (T (-1) : LP R) • alter (fun k => (k : R))

lemma dz_eq (p : LP R) :
    dz p = T (-1) * alter (fun k => (k : R)) p := rfl

lemma cf_dz (k : ℤ) (p : LP R) :
    cf k (dz p) = ((k+1 : ℤ) : R) * cf (k+1) p := by
  rw [dz_eq, cf_T_mul, cf_alter, sub_neg_eq_add]

@[simp] lemma lmap_dz (φ : R →+* S) (p : LP R) :
    lmap φ (dz p) = dz (lmap φ p) :=
  cf_ext fun k => by rw [cf_lmap, cf_dz, cf_dz, cf_lmap, map_mul, map_intCast]

lemma dz_T (k : ℤ) :
    dz (T k : LP R) = (k:R) • T (k-1) :=
  cf_ext fun j => by
    rw [cf_dz, cf_T, map_smul, smul_eq_mul, cf_T]
    simp only [sub_eq_iff_eq_add]
    split <;> simp [*]

@[simp] lemma dz_one : dz (1 : LP R) = 0 := by
  simpa only [T_zero, Int.cast_zero, zero_smul] using (dz_T (R := R) 0)
