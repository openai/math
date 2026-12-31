module

public import OAI.NumberTheory.Langlands.CompactFourierBasic
import OAI.MeasureTheory.Langlands.IntegralMem

/-!
# Conjugate Fourier coefficients

Two representations with conjugate characters have canonically identified
(conjugate-linearly) matrix spans, preserving the Frobenius norm. Here is
a relation formulation convenient also for the self-dual case.

The proof does not use compactness, irreducibility or a choice of intertwiner.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.URep

open MeasureTheory.Langlands

open _root_.MeasureTheory
open scoped Matrix ComplexConjugate Analysis.Langlands.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Matrices given by linear combinations of representation matrices with
conjugate coefficients. -/
inductive ConjPair (X Y : URep G) : X.Mat → Y.Mat → Prop
  | gen (g : G) (c : ℂ) : ConjPair X Y (c • X.ρ g) (conj c • Y.ρ g)
  | add {A B C D} : ConjPair X Y A B → ConjPair X Y C D → ConjPair X Y (A + C) (B + D)

namespace ConjPair

variable {X Y : URep G} {A C : X.Mat} {B D : Y.Mat}

lemma symm (h : ConjPair X Y A B) : ConjPair Y X B A := by
  induction h with
  | gen g c => simpa using gen (X := Y) (Y := X) g (conj c)
  | add _ _ ih jh => exact ih.add jh

lemma ρ (g : G) : ConjPair X Y (X.ρ g) (Y.ρ g) := by
  simpa using gen (X := X) (Y := Y) g 1

lemma one : ConjPair X Y 1 1 := by simpa using ρ (X := X) (Y := Y) 1

lemma zero : ConjPair X Y 0 0 := by simpa using gen (X := X) (Y := Y) 1 0

lemma smul (h : ConjPair X Y A B) (c : ℂ) : ConjPair X Y (c • A) (conj c • B) := by
  induction h with
  | gen =>
    rw [smul_smul, smul_smul, ← map_mul]
    exact gen ..
  | add _ _ ih jh => rw [smul_add, smul_add]; exact ih.add jh

lemma ofReal_smul (h : ConjPair X Y A B) (r : ℝ) : ConjPair X Y (r • A) (r • B) := by
  simpa using h.smul r

lemma neg (h : ConjPair X Y A B) : ConjPair X Y (-A) (-B) := by simpa using h.smul (-1)

lemma sub (h : ConjPair X Y A B) (h' : ConjPair X Y C D) : ConjPair X Y (A - C) (B - D) :=
  sub_eq_add_neg A C ▸ sub_eq_add_neg B D ▸ h.add h'.neg

lemma mul (h : ConjPair X Y A B) (h' : ConjPair X Y C D) : ConjPair X Y (A * C) (B * D) := by
  induction h with
  | gen =>
    induction h' with
    | gen =>
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul, ← map_mul, ← map_mul, ← map_mul]
      exact gen ..
    | add _ _ ih jh => rw [mul_add, mul_add]; exact ih.add jh
  | add _ _ ih jh => rw [add_mul, add_mul]; exact ih.add jh

lemma star (h : ConjPair X Y A B) : ConjPair X Y (star A) (star B) := by
  induction h with
  | gen =>
    simp only [star_smul, Complex.star_def, Matrix.star_eq_conjTranspose, ← ρ_inv]
    exact gen ..
  | add _ _ ih jh => rw [star_add, star_add]; exact ih.add jh

section
variable (hc : ∀ g, conj (X.char g) = Y.char g)
include hc

lemma trace (h : ConjPair X Y A B) : conj A.trace = B.trace := by
  induction h with
  | gen g =>
    rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, map_mul]
    exact congrArg (_ * ·) (hc g)
  | add _ _ ih jh => rw [Matrix.trace_add, Matrix.trace_add, map_add, ih, jh]

end

lemma _root_.OAI.NumberTheory.Langlands.trace_star_eq_sq {ι : Type*} [Fintype ι] (x : Matrix ι ι ℂ) :
    (x * Star.star x).trace = (‖x‖ : ℂ) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Complex.ofReal_pow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
    rfl
  · positivity

lemma norm (h : ConjPair X Y A B) (hc : ∀ g, conj (X.char g) = Y.char g) :
    ‖A‖ = ‖B‖ := by
  have e := (h.mul h.star).trace hc
  rw [trace_star_eq_sq, trace_star_eq_sq, map_pow, Complex.conj_ofReal] at e
  exact (sq_eq_sq₀ (norm_nonneg A) (norm_nonneg B)).mp (by exact_mod_cast e)

lemma right_unique (hc : ∀ g, conj (X.char g) = Y.char g)
    (h : ConjPair X Y A B) (h' : ConjPair X Y A D) : B = D :=
  sub_eq_zero.mp (norm_eq_zero.mp (by rw [← (h.sub h').norm hc, sub_self, norm_zero]))

end ConjPair

variable [MeasurableSpace G] [OpensMeasurableSpace G] [ContinuousInv G]
  {μ : Measure G} {f : G → ℂ}

lemma conjPair_fourier (X Y : URep G) (hf : Integrable f μ) :
    ConjPair X Y (X.fourier μ f) (Y.fourier μ fun g => conj (f g)) := by
  let S : Submodule ℝ (X.Mat × Y.Mat) :=
    { carrier := {p | ConjPair X Y p.1 p.2}
      zero_mem' := ConjPair.zero
      add_mem' := ConjPair.add
      smul_mem' := fun r _ h => ConjPair.ofReal_smul h r }
  change (X.fourier μ _, Y.fourier μ _) ∈ S
  have hi : Integrable (fun g => conj (f g)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  rw [fourier, fourier, ← integral_pair (X.integrable_fourier hf) (Y.integrable_fourier hi)]
  exact integral_mem_submodule S.closed_of_finiteDimensional (ae_of_all _ fun g => ConjPair.gen ..)

lemma norm_fourier_conj {X Y : URep G} (hc : ∀ g, conj (X.char g) = Y.char g)
    (hf : Integrable f μ) :
    ‖Y.fourier μ (fun g => conj (f g))‖ = ‖X.fourier μ f‖ :=
  ((conjPair_fourier _ _ hf).norm hc).symm

end OAI.NumberTheory.Langlands.URep
