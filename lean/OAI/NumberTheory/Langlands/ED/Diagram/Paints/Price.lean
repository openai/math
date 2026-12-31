module

public import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Degree
public import OAI.NumberTheory.Langlands.ED.Affine

/-!
# Elliptic meter prices: width laws and additivity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open MeasureTheory Arith Filter Topology Set

variable {A : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}
variable [PencilExtension.{0}] [R.Coherent] {s : Scalar R}

namespace Paints

variable (pm : A.Paints m) (ha : s.Family univ A)
include pm ha

theorem degreeForm_null (hE : MeasurableSet E) (z : m.measure.real E = 0) (V) :
    (slice_family ha m E).degreeForm V = 0 := by
  induction V using mat_induction with
  | mat W => rw [Scalar.Family.degreeForm_mat, pm.degree_null ha hE z,
      pm.degree_null ha hE z, sub_self]
  | add X Y h k => rw [map_add, h, k, add_zero]
  | smul a X h => rw [map_smul, h, smul_zero]

theorem price_eq (hE : MeasurableSet E) (x y) :
    A.price m x y E = (slice_family ha m E).degreeForm (dir x y) / brank (A 0) := by
  rw [price, (slice_family ha m E).gram_eq, pm.slice_base hE,
    measure_eq, Complex.ofReal_mul, Complex.real_smul]
  by_cases z : m.law.real E = 0
  · have z' : m.measure.real E = 0 := by rw [measure_eq,z,zero_mul]
    rw [pm.degreeForm_null ha hE z']
    simp
  · have nz : (m.law.real E : ℂ) ≠ 0 := by exact_mod_cast z
    rw [← mul_div_assoc, mul_div_mul_left _ _ nz]

theorem price_rank (hE : MeasurableSet E) (x y) :
    A.price m x y E * brank (A 0) =
      (slice_family ha m E).degreeForm (dir x y) := by
  by_cases z : brank (A 0) = 0
  · rw [pm.degreeForm_null ha hE (by rw [measure_eq,z,mul_zero]), z,
      Complex.ofReal_zero, mul_zero]
  rw [pm.price_eq ha hE, div_mul_cancel₀ _ (by exact_mod_cast z)]

theorem price_step (hE : MeasurableSet E) (x : d → GaussRat) (q : ℚ) (W) :
    (A.price m (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x) E).re *
        q * brank (A 0) =
      bdeg (A.slice m E (W + q • Width.sq x)) - bdeg (A.slice m E W) := by
  have h := (slice_family ha m E).degreeForm_step W x q
  rw [← pm.price_rank ha hE] at h
  rw [mul_comm _ (q : ℝ), mul_assoc]
  simpa using congrArg Complex.re h

theorem price_diag (hE : MeasurableSet E) (x : d → GaussRat) :
    (A.price m (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x) E).re * brank (A 0) =
      bdeg (A.slice m E (Width.sq x)) - bdeg (A.slice m E 0) := by
  simpa using pm.price_step ha hE x 1 0

theorem price_univ (x y) : A.price m x y univ = gram A x y := by
  have eq V : (slice_family ha m univ).degreeForm V = ha.degreeForm V := by
    induction V using mat_induction with
    | mat W => simp only [Scalar.Family.degreeForm_mat, pm.degree_univ ha]
    | add X Y h k => rw [map_add, map_add, h, k]
    | smul a X h => rw [map_smul, map_smul, h]
  rw [pm.price_eq ha .univ, ha.gram_eq, eq]

theorem price_union (hE : MeasurableSet E) (hF : MeasurableSet F)
    (d : Disjoint E F) (x y) :
    A.price m x y (E ∪ F) = A.price m x y E + A.price m x y F := by
  have eq V : (slice_family ha m (E ∪ F)).degreeForm V =
      (slice_family ha m E).degreeForm V + (slice_family ha m F).degreeForm V := by
    induction V using mat_induction with
    | mat W =>
      simp only [Scalar.Family.degreeForm_mat, pm.degree_union ha hE hF d, Complex.ofReal_add]
      abel
    | add X Y h k => rw [map_add, map_add, map_add, h, k]; abel
    | smul a X h => rw [map_smul, map_smul, map_smul, h, smul_add]
  rw [pm.price_eq ha (hE.union hF), pm.price_eq ha hE, pm.price_eq ha hF, eq, add_div]

theorem price_small {ι : Type*} {L : Filter ι} {E : ι → Set S}
    (hE : ∀ᶠ i in L, MeasurableSet (E i))
    (small : Tendsto (fun i => m.law.real (E i)) L (𝓝 0)) (x y) :
    Tendsto (fun i => A.price m x y (E i)) L (𝓝 0) := by
  have k V : Tendsto (fun i => (slice_family ha m (E i)).degreeForm V) L (𝓝 0) := by
    induction V using mat_induction with
    | mat W =>
      have h W := (pm.degree_small ha W hE small).ofReal
      simp only [Scalar.Family.degreeForm_mat]
      simpa only [sub_self] using (h W).sub (h 0)
    | add X Y h k => simp only [map_add]; simpa using h.add k
    | smul a X h => simp only [map_smul]; simpa using h.const_smul a
  rw [← zero_div (brank (A 0) : ℂ)]
  exact ((k (dir x y)).div_const _).congr'
    (hE.mono fun _ e => (pm.price_eq ha e x y).symm)

omit pm

open scoped ComplexOrder in
theorem price_nonneg (_pm : A.Paints m) (x) (E) : 0 ≤ A.price m x x E :=
  smul_nonneg measureReal_nonneg ((slice_family ha m E).gram_nonneg x)

end Paints
end OAI.NumberTheory.Langlands.ED.Diagram
