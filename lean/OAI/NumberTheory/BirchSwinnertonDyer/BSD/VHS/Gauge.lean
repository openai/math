module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Ortho

/-!
Conjugating operators to an orthonormal frame. Trace size estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {h g A B C D : Matrix ι ι ℂ}
local notation "M" => Matrix ι ι ℂ

def observe (g : M) : M →ₗ[ℂ] M where
  toFun A := g⁻¹ * (A * g)
  map_add' := by intros; rw [add_mul,mul_add]
  map_smul' := by intros; rw [smul_mul_assoc,mul_smul_comm,RingHom.id_apply]

lemma observe_def (g A : M) : observe g A = g⁻¹ * (A * g) := rfl

lemma observe_spec (ug : IsUnit g) (A : M) :
    A * g = g * observe g A := (mat_mul_cancel ug _).symm

lemma observe_inj (ug : IsUnit g) : Function.Injective (observe g) := by
  intro a b e
  apply ug.mul_right_cancel
  rw [observe_spec ug,observe_spec ug b,e]

lemma observe_one (ug : IsUnit g) : observe g 1 = 1 := by
  rw [observe_def,one_mul,mat_inv_mul ug]

lemma observe_mul (ug : IsUnit g) (A B : M) :
    observe g (A * B) = observe g A * observe g B := by
  rw [observe_def,mul_assoc,observe_spec ug B,← mul_assoc A,← mul_assoc]
  rfl

lemma observe_trace (ug : IsUnit g) (A : M) :
    (observe g A).trace = A.trace := by
  rw [observe_def,trace_mul_comm,mul_assoc,mat_mul_inv ug,mul_one]

def mass (A : M) : ℝ := (A * Aᴴ).trace.re

omit [DecidableEq ι] in
lemma mass_eq (A : M) : mass A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp [mass,trace,mul_apply,Complex.mul_conj',pow_two]

omit [DecidableEq ι] in
lemma mass_nonneg (A : M) : 0 ≤ mass A := by
  rw [mass_eq]
  positivity

omit [DecidableEq ι] in
lemma mass_pos (hne : A ≠ 0) : 0 < mass A := by
  have : ∃ i j, A i j ≠ 0 := by
    by_contra! e
    exact hne (ext e)
  obtain ⟨i,j,hij⟩ := this
  rw [mass_eq]
  apply Finset.sum_pos' (fun _ _ => by positivity)
  exact ⟨i,Finset.mem_univ i,
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ j, by positivity⟩⟩

omit [DecidableEq ι] in
lemma mass_smul (r : ℝ) (A : M) : mass (r • A) = r^2 * mass A := by
  rw [mass,mass,conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
      trace_smul,trace_smul]
  simp [pow_two,mul_assoc]

omit [DecidableEq ι] in
lemma mass_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : M →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 < C ∧ ∀ A, ‖L A‖ ^ 2 ≤ C * mass A := by
  have hc : Continuous (mass : M → ℝ) := by
    simp_rw [show mass = fun A : M => ∑ i, ∑ j, ‖A i j‖ ^ 2 from funext mass_eq]
    fun_prop
  have pos (A : M) (h : A ∈ Metric.sphere 0 1) : 0 < mass A :=
    mass_pos fun e => by simp [e] at h
  obtain ⟨C,hC⟩ := (isCompact_sphere 0 1).bddAbove_image
    (show ContinuousOn (fun A => ‖L A‖ ^ 2 / mass A) _ from
      ((L.continuous_of_finiteDimensional.norm.pow 2).continuousOn).div
      hc.continuousOn (fun A h => (pos A h).ne'))
  refine ⟨max C 1,by positivity,fun A => ?_⟩
  by_cases e : A = 0
  · simp [e,mass]
  have hp := norm_pos_iff.mpr e
  have mem : ‖A‖⁻¹ • A ∈ Metric.sphere 0 1 := by
    simp [norm_smul,hp.ne']
  have h : ‖L (‖A‖⁻¹ • A)‖ ^ 2 ≤ max C 1 * mass (‖A‖⁻¹ • A) :=
    (div_le_iff₀ (pos _ mem)).mp ((hC ⟨_,mem,rfl⟩).trans (le_max_left _ _))
  rw [mass_smul,mul_left_comm (max C 1),map_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ‖A‖⁻¹),mul_pow] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- h has orthonormal frame g. -/
structure White (h g : M) : Prop where
  unit : IsUnit g
  eq : gᴴ * h * g = 1

/-- The two operators are h-adjoints. -/
def Pair (h A B : M) : Prop := h * A = Bᴴ * h

lemma Ortho.white {w : ι → ℤ} {B : M} {F : Fil ι} (hg : Ortho w B F g) :
    White (polarMetric w B F) g :=
  ⟨hg.isUnit,hg.metric⟩

namespace White

variable (hg : White h g)
include hg

lemma met : h = g⁻¹ᴴ * g⁻¹ := by
  simpa using mat_pair_eq hg.unit hg.eq

lemma herm : hᴴ = h := by simp [hg.met]

lemma met_unit : IsUnit h := by
  rw [hg.met]
  exact (mat_adj_unit (mat_inv_unit hg.unit)).mul (mat_inv_unit hg.unit)

lemma observe (A : M) : gᴴ * h * A * g = VHS.observe g A := by
  rw [mul_assoc,observe_spec hg.unit A,← mul_assoc,hg.eq,one_mul]

lemma pair_iff : Pair h A B ↔ VHS.observe g B = (VHS.observe g A)ᴴ := by
  have l := mat_adj_unit hg.unit
  rw [Pair,← hg.unit.mul_left_inj,← l.mul_right_inj]
  have e : (VHS.observe g B)ᴴ = gᴴ * Bᴴ * h * g := by
    rw [← hg.observe]
    simp [hg.herm,mul_assoc]
  rw [← mul_assoc,← mul_assoc,hg.observe,← mul_assoc,← mul_assoc,← e]
  constructor
  · intro h; rw [h,conjTranspose_conjTranspose]
  · intro h; rw [h,conjTranspose_conjTranspose]

lemma trace_pair (p : Pair h A B) :
    (A * B).trace.re = mass (VHS.observe g A) := by
  rw [← observe_trace hg.unit,observe_mul hg.unit,hg.pair_iff.mp p,mass]

lemma trace_nonneg (p : Pair h A B) : 0 ≤ (A * B).trace.re :=
  (hg.trace_pair p).symm ▸ mass_nonneg _

lemma trace_zero (p : Pair h A B) (he : (A * B).trace.re = 0) : A = 0 := by
  rw [hg.trace_pair p] at he
  apply observe_inj hg.unit
  rw [map_zero]
  by_contra ne
  exact (mass_pos ne).ne' he

end White

omit [DecidableEq ι] in
lemma Pair.mul (p : Pair h A B) (q : Pair h C D) : Pair h (A * C) (D * B) := by
  rw [Pair,← mul_assoc,p,mul_assoc,q,conjTranspose_mul,mul_assoc]

omit [DecidableEq ι] in
lemma Pair.sub (p : Pair h A B) (q : Pair h C D) : Pair h (A - C) (B - D) := by
  rw [Pair,mul_sub,p,q,conjTranspose_sub,sub_mul]

lemma pair_one (h : M) : Pair h 1 1 := by simp [Pair]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
