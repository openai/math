module

public import OAI.NumberTheory.Langlands.Bose.Stage
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-! # Independent polynomial readout -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

open MvPolynomial

def CutOK (K : Type) [Field K] (q : ℕ) : Prop :=
  q ≠ 0 → ∀ (A : Type) [CommRing A] [Algebra K A] (x y : A), (x+y)^q = x^q + y^q

theorem CutOK.zero (K : Type) [Field K] : CutOK K 0 := fun h => (h rfl).elim

/-- Root specifications. `q = 0` means no truncation. -/
structure Roots (E ι : Type) where
  q : ℕ
  o : ι → AffineEnd E

namespace Roots

variable {E K ι : Type} [Field K] [Fintype ι] {A : Type} [CommRing A] [Algebra K A]

def allowed (q : ℕ) (n : ι → ℕ) : Prop := q ≠ 0 → ∀ i, n i < q


def fin : (ι → ℕ) ≃ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm
@[simp] theorem fin_apply (n : ι → ℕ) (i : ι) : fin n i = n i := by simp [fin]

open Classical in
def extract (q : ℕ) (n : ι → ℕ) : MvPolynomial ι A →ₗ[A] A :=
  if allowed q n then lcoeff A (fin n) else 0

open Classical in
theorem extract_apply (q) (n : ι → ℕ) (f : MvPolynomial ι A) :
    extract q n f = if allowed q n then f.coeff (fin n) else 0 := by
  dsimp only [extract]; split <;> rfl

@[simp] theorem extract_map {B} [CommRing B] (q) (n : ι → ℕ)
    (φ : A →+* B) (f : MvPolynomial ι A) :
    extract q n (map φ f) = φ (extract q n f) := by
  rw [extract_apply, extract_apply]; split <;> simp [coeff_map]

theorem extract_C_mul (q) (n : ι → ℕ) (a : A) (f : MvPolynomial ι A) :
    extract q n (C a * f) = a * extract q n f := by
  simp [extract_apply, coeff_C_mul]

variable (R : Roots E ι)

def fmt (b : ℝ) : SFormat E (ι → ℕ) :=
  .pi fun i => .single (R.o i).1 fun n => -(n*((R.o i).2/b))

def base (K : Type) [Field K] (b : ℝ) : Back E K (MvPolynomial ι K) :=
  Sheet.mk (R.fmt b) (extract R.q)

def extend (b : ℝ) (s : Back E K A) : Back E K (MvPolynomial ι A) :=
  s.zipWith (.mk (R.fmt b) id) fun g n => g.comp ((extract R.q n).restrictScalars K)

def lower (b : ℝ) (x : Sheet E (MvPolynomial ι A)) : Sheet E A :=
  (Sheet.mk (R.fmt b) id).zipWith x fun n f => extract R.q n f

theorem base_apply (b : ℝ) (x : Sheet E (MvPolynomial ι K)) :
    (R.base K b).applyTo x = R.lower b x := by
  induction x using Sheet.inductionOn
  simp [base, Back.applyTo, lower]

theorem apply (b : ℝ) (s : Back E K A) (x : Sheet E (MvPolynomial ι A)) :
    (R.extend b s).applyTo x = s.applyTo (R.lower b x) :=
  Sheet.zipWith_assoc_of _ _ _ (fun _ _ _ => rfl)

theorem bill_extend (p : Price E K) (b : ℝ) (s : Back E K A) (x : Sheet E (MvPolynomial ι A)) :
    Bose.bill p (R.extend b s) x = Bose.bill p s (R.lower b x) := by
  rw [Bose.bill, apply]; rfl

theorem lower_mul (b : ℝ) (x : Sheet E A) (z : Sheet E (MvPolynomial ι A)) :
    R.lower b (x.map C * z) = x * R.lower b z := by
  rw [lower, mul_comm, Sheet.mul_def, Sheet.zipWith_map_right, mul_comm x]
  symm
  apply Sheet.zipWith_assoc_of
  intro n f a
  rw [mul_comm, mul_comm f, extract_C_mul]

theorem lower_map {B} [CommRing B] (b : ℝ) (z : Sheet E (MvPolynomial ι A)) (φ : A →+* B) :
    R.lower b (z.map (map φ)) = (R.lower b z).map φ := by
  rw [lower, Sheet.zipWith_map_right, lower, Sheet.map_zipWith]
  simp only [extract_map]

end Roots

variable {E K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem Back.scalar (s : Back E K A) (x : Sheet E A) (z : Sheet E K) :
    s.applyTo (x * z.map (algebraMap K A)) = s.applyTo x * z := by
  rw [Sheet.mul_def, Sheet.zipWith_map_right]
  symm
  apply Sheet.zipWith_assoc_of
  intro g a c
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem tap_map {B} [CommRing B] {F : Type} [FunLike F A B] [RingHomClass F A B]
    (b : ℝ) (e : AffineEnd E) (y : A) (φ : F) :
    (tap b e y).map φ = tap b e (φ y) := by
  simp [tap, map_pow]

namespace Roots

variable {ι} [Fintype ι] (R : Roots E ι)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : Stage E K)
  (s : Back E K A) (x : Sheet E A)

theorem bill_independent (z : Sheet E (MvPolynomial ι K)) :
    bill σ.p (R.extend σ.b s) (x.map C * z.map (map (algebraMap K A))) =
    bill σ.p s x + bill σ.p (R.base K σ.b) z := by
  rw [bill_extend, lower_mul, lower_map]
  unfold bill
  rw [Back.scalar, σ.sheet.mul, base_apply]

theorem taps_lift {y e} (h : Taps σ s x y e) :
    Taps σ (R.extend σ.b s) (x.map C) (C y) e := by
  intro z
  rw [← tap_map, ← Sheet.map_mul_hom, bill_extend, bill_extend, lower_mul, lower_mul]
  exact h _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem base_eq (K : Type) [Field K] (b) :
    R.base K b = R.extend b (.singleton (LinearMap.id : K →ₗ[K] K)) := by
  rw [base, extend, Sheet.singleton_zipWith, Sheet.map_mk]
  congr 1


omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[simp] theorem fmt_zero (b) : (R.fmt b).score 0 = 0 := by simp [fmt]

theorem bill_base_one : bill σ.p (R.base K σ.b) 1 = 0 := by
  classical
  have h (n : ι → ℕ) : extract R.q n (1 : MvPolynomial ι K) = if n = 0 then 1 else 0 := by
    have f : fin n = 0 ↔ n = 0 := by simp [DFunLike.ext_iff, funext_iff]
    rw [extract_apply, coeff_one]
    by_cases hn : n = 0
    · have : allowed R.q n := fun h _ => by rw [hn]; exact Nat.pos_of_ne_zero h
      rw [ite_eq_left this, ite_eq_left (f.mpr hn).symm, ite_eq_left hn]
    · simp [Ne.symm (f.not.mpr hn), hn]
  rw [bill, base_apply, lower, Sheet.one_def, Sheet.zipWith_singleton, Sheet.map_mk,
    ← σ.sheet.one, Sheet.one_def, Sheet.singleton, σ.sheet.cost_mk, σ.sheet.cost_mk]
  symm
  refine σ.sheet.pad (fun _ => 0) ⟨?_, ?_, ?_⟩ ?_
  all_goals simp [h]

end Roots
end OAI.NumberTheory.Langlands.Bose
