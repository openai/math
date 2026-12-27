module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames

/-!
Algebra of polarized flags and their adapted frames.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℤ} {B g h : Matrix ι ι ℂ} {F : Fil ι}

lemma mat_adj_unit (hg : IsUnit g) : IsUnit gᴴ := hg.star

lemma mat_mul_cancel (hg : IsUnit g) (h : Matrix ι ι ℂ) : g * (g⁻¹ * h) = h := by
  rw [← mul_assoc, mat_mul_inv hg, one_mul]

lemma mat_inv_mul_cancel (hg : IsUnit g) (h : Matrix ι ι ℂ) : g⁻¹ * (g * h) = h := by
  rw [← mul_assoc, mat_inv_mul hg, one_mul]

lemma mat_pair_eq (hg : IsUnit g) (e : gᴴ * B * g = h) :
    B = g⁻¹ᴴ * h * g⁻¹ := by
  rw [← e, conjTranspose_nonsing_inv, mul_assoc gᴴ, mat_inv_mul_cancel (mat_adj_unit hg),
      mul_assoc B, mat_mul_inv hg, mul_one]

omit [Fintype ι] in
lemma signature_adj (w : ι → ℤ) : (signature w)ᴴ = signature w := by
  ext i j
  by_cases he : i = j
  · simp [he, signature]
  · simp [signature, he, Ne.symm he]

lemma signature_sq (w : ι → ℤ) : signature w * signature w = 1 := by
  rw [signature, diagonal_mul_diagonal]
  simp [← mul_zpow]

lemma signature_unit (w : ι → ℤ) : IsUnit (signature w) :=
  IsUnit.of_mul_eq_one _ (signature_sq w)

lemma Polar.isUnit (hB : Polar w B F) : IsUnit B := by
  obtain ⟨g,hg⟩ := hB
  rw [mat_pair_eq hg.isUnit hg.pairing]
  exact ((mat_adj_unit (mat_inv_unit hg.isUnit)).mul (signature_unit w)).mul
    (mat_inv_unit hg.isUnit)

lemma Polar.hermitian (hB : Polar w B F) : Bᴴ = B := by
  obtain ⟨g,hg⟩ := hB
  rw [mat_pair_eq hg.isUnit hg.pairing]
  simp [signature_adj, mul_assoc]

namespace Ortho
variable (hg : Ortho w B F g) (hh : Ortho w B F h)
include hg hh

lemma transition_pair :
    signature w * (g⁻¹ * h) = (h⁻¹ * g)ᴴ * signature w := by
  calc
    _ = gᴴ * (B * h) := by
      conv_lhs => rw [← hg.pairing]
      simp [mul_assoc, mat_mul_cancel hg.isUnit]
    _ = _ := by
      rw [← hh.pairing, conjTranspose_mul, conjTranspose_nonsing_inv]
      simp [mul_assoc, mat_inv_mul_cancel (mat_adj_unit hh.isUnit)]

/-- Transition between orthonormal frames is block diagonal. -/
lemma transition_zero (i j : ι) (hne : w i ≠ w j) : (g⁻¹ * h) i j = 0 := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact hg.toFrames.transition hh.toFrames _ _ hlt
  · have e := congrArg (fun A => A i j) (hg.transition_pair hh)
    dsimp only [signature] at e
    rw [diagonal_mul, mul_diagonal, conjTranspose_apply,
        hh.toFrames.transition hg.toFrames _ _ hgt, star_zero, zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (zpow_ne_zero _ (by simp))

lemma transition_comm (d : ℤ → ℂ) :
    let D := diagonal (fun i => d (w i))
    D * (g⁻¹ * h) = (g⁻¹ * h) * D := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases e : w i = w j
  · rw [e, mul_comm]
  · rw [hg.transition_zero hh _ _ e, mul_zero, zero_mul]

lemma transition_adj : (g⁻¹ * h)ᴴ = h⁻¹ * g := by
  apply (signature_unit w).mul_right_cancel
  rw [← hh.transition_pair hg]
  exact hh.transition_comm hg (fun p => (-1) ^ p)

/-- Transition is unitary. -/
lemma transition_unitary : (g⁻¹ * h)ᴴ * (g⁻¹ * h) = 1 := by
  rw [hg.transition_adj hh, mul_assoc, mat_mul_cancel hg.isUnit, mat_inv_mul hh.isUnit]

lemma colPure_le (p : ℤ) : colPure w h p ≤ colPure w g p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change w j = p at hj
  subst p
  exact (mem_colPure hg.isUnit _ _).mpr (hg.transition_zero hh · j)

omit hh

lemma polar : Polar w B F := ⟨g,hg⟩

lemma pure_eq : polarPure w B F = colPure w g := by
  funext p
  exact le_antisymm (hg.colPure_le hg.polar.frame p) (hg.polar.frame.colPure_le hg p)

lemma mem_pure {p : ℤ} {x : ι → ℂ} :
    x ∈ polarPure w B F p ↔ ∀ i, w i ≠ p → (g⁻¹ *ᵥ x) i = 0 := by
  rw [hg.pure_eq, mem_colPure hg.isUnit]

lemma col_mem_pure (i : ι) : g.col i ∈ polarPure w B F (w i) := by
  rw [hg.pure_eq]
  exact col_mem_colPure w g i

lemma metric : gᴴ * polarMetric w B F * g = 1 := by
  simpa only [polarMetric, conjTranspose_mul, mul_assoc] using hg.polar.frame.transition_unitary hg

lemma metric_eq : polarMetric w B F = g⁻¹ᴴ * g⁻¹ := by
  simpa only [mul_one] using mat_pair_eq hg.isUnit hg.metric

lemma metric_inv : (polarMetric w B F)⁻¹ = g * gᴴ := by
  rw [hg.metric_eq, Matrix.mul_inv_rev, ← conjTranspose_nonsing_inv,
      nonsing_inv_nonsing_inv g (mat_det_unit hg.isUnit)]

lemma grading :
    polarGrading w B F * g = g * diagonal (fun i => (w i : ℂ)) := by
  let D := diagonal (fun i => (w i : ℂ))
  let h := polarFrame w B F
  have hh : Ortho w B F h := hg.polar.frame
  have ec : D * (h⁻¹ * g) = (h⁻¹ * g) * D := hh.transition_comm hg (fun p => p)
  change h * D * h⁻¹ * g = _
  rw [mul_assoc, mul_assoc, ec, ← mul_assoc h, mat_mul_cancel hh.isUnit]

lemma grading_eq :
    polarGrading w B F = g * diagonal (fun i => (w i : ℂ)) * g⁻¹ := by
  rw [← hg.grading, mul_assoc, mat_mul_inv hg.isUnit, mul_one]

lemma push {A B' : Matrix ι ι ℂ} (hA : IsUnit A) (eqn : Aᴴ * B' * A = B) :
    Ortho w B' (pushFil A F) (A * g) := by
  refine ⟨hg.toFrames.push hA,?_⟩
  simpa only [← eqn, conjTranspose_mul, mul_assoc] using hg.pairing

lemma mul_right {A : Matrix ι ι ℂ} (hA : Aᴴ * A = 1)
    (hz : ∀ i j, w i ≠ w j → A i j = 0) :
    Ortho w B F (g * A) := by
  have hu : IsUnit A := by
    simpa using mat_adj_unit (IsUnit.of_mul_eq_one _ hA)
  have hc : signature w * A = A * signature w := by
    ext i j
    rw [signature, diagonal_mul, mul_diagonal]
    by_cases he : w i = w j
    · rw [he, mul_comm]
    · rw [hz i j he, mul_zero, zero_mul]
  refine ⟨hg.toFrames.mul_right hu (fun i j hij => hz i j hij.ne),?_⟩
  calc
    _ = Aᴴ * (signature w * A) := by rw [← hg.pairing, conjTranspose_mul]; simp [mul_assoc]
    _ = _ := by rw [hc, ← mul_assoc, hA, one_mul]

end Ortho

namespace Polar
variable (hF : Polar w B F)
include hF

lemma pure_le (p : ℤ) : polarPure w B F p ≤ F p :=
  hF.frame.toFrames.pure_le _

lemma push {A B' : Matrix ι ι ℂ} (hA : IsUnit A) (eqn : Aᴴ * B' * A = B) :
    Polar w B' (pushFil A F) :=
  (hF.frame.push hA eqn).polar

lemma pure_push {A B' : Matrix ι ι ℂ} (hA : IsUnit A) (eqn : Aᴴ * B' * A = B) :
    polarPure w B' (pushFil A F) = pushFil A (polarPure w B F) := by
  rw [(hF.frame.push hA eqn).pure_eq, hF.frame.pure_eq, pushFil_colPure]

lemma metric_push {A B' : Matrix ι ι ℂ} (hA : IsUnit A) (eqn : Aᴴ * B' * A = B) :
    polarMetric w B' (pushFil A F) = A⁻¹ᴴ * polarMetric w B F * A⁻¹ := by
  rw [(hF.frame.push hA eqn).metric_eq, hF.frame.metric_eq,
      Matrix.mul_inv_rev, conjTranspose_mul]
  simp only [mul_assoc]

lemma grading_push {A B' : Matrix ι ι ℂ} (hA : IsUnit A) (eqn : Aᴴ * B' * A = B) :
    polarGrading w B' (pushFil A F) = A * polarGrading w B F * A⁻¹ := by
  rw [(hF.frame.push hA eqn).grading_eq, hF.frame.grading_eq, Matrix.mul_inv_rev]
  simp only [mul_assoc]

lemma pure_iff_grading (p : ℤ) (x : ι → ℂ) :
    x ∈ polarPure w B F p ↔ polarGrading w B F *ᵥ x = (p : ℂ) • x := by
  obtain ⟨g,hg⟩ := hF
  let D := diagonal (fun i => (w i : ℂ))
  rw [hg.mem_pure, hg.grading_eq]
  constructor
  · intro hx
    have ed : D *ᵥ g⁻¹ *ᵥ x = (p : ℂ) • (g⁻¹ *ᵥ x) := by
      ext i
      dsimp only [D]
      rw [mulVec_diagonal]
      by_cases he : w i = p
      · simp [he]
      · simp [hx i he]
    rw [← mulVec_mulVec, ← mulVec_mulVec, ed, mulVec_smul, mat_mulVec_inv hg.isUnit]
  · intro hx i hne
    have e := congrArg (fun v => g⁻¹ *ᵥ v) hx
    rw [← mulVec_mulVec, ← mulVec_mulVec, mat_inv_mulVec hg.isUnit, mulVec_smul] at e
    have ec := congrFun e i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at ec
    exact (mul_eq_mul_right_iff.mp ec).resolve_left (by exact_mod_cast hne)

lemma metric_unit : IsUnit (polarMetric w B F) :=
  (mat_adj_unit (mat_inv_unit hF.frame.isUnit)).mul (mat_inv_unit hF.frame.isUnit)

lemma B_on_pure {p : ℤ} {x : ι → ℂ} (hx : x ∈ polarPure w B F p) :
    B *ᵥ x = ((-1 : ℂ) ^ p) • (polarMetric w B F *ᵥ x) := by
  obtain ⟨g,hg⟩ := hF
  have ed : signature w *ᵥ g⁻¹ *ᵥ x = ((-1 : ℂ) ^ p) • (g⁻¹ *ᵥ x) := by
    ext i
    rw [signature, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases he : w i = p
    · rw [he]
    · rw [hg.mem_pure.mp hx i he, mul_zero, mul_zero]
  rw [hg.metric_eq, mat_pair_eq hg.isUnit hg.pairing,
      ← mulVec_mulVec, ← mulVec_mulVec, ed, mulVec_smul, mulVec_mulVec]

end Polar

lemma Ortho.metric_dot (hg : Ortho w B F g) (x y : ι → ℂ) :
    star x ⬝ᵥ polarMetric w B F *ᵥ y =
      star (g⁻¹ *ᵥ x) ⬝ᵥ (g⁻¹ *ᵥ y) := by
  rw [hg.metric_eq, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

lemma Ortho.pair_dot (hg : Ortho w B F g) (x y : ι → ℂ) :
    star x ⬝ᵥ B *ᵥ y =
      star (g⁻¹ *ᵥ x) ⬝ᵥ (signature w *ᵥ g⁻¹ *ᵥ y) := by
  rw [mat_pair_eq hg.isUnit hg.pairing, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← star_mulVec]

lemma Ortho.metric_dot_self (hg : Ortho w B F g) (x : ι → ℂ) :
    star x ⬝ᵥ polarMetric w B F *ᵥ x =
      ((∑ i, ‖(g⁻¹ *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [hg.metric_dot, dotProduct]
  simp [Complex.conj_mul']

lemma Polar.metric_pos (hF : Polar w B F) {x : ι → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ polarMetric w B F *ᵥ x).re := by
  obtain ⟨g,hg⟩ := hF
  rw [hg.metric_dot_self, Complex.ofReal_re]
  have ne : g⁻¹ *ᵥ x ≠ 0 := fun he => hx (by rw [← mat_mulVec_inv hg.isUnit x, he, mulVec_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change _ ≠ 0 at hi
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _, by positivity⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
