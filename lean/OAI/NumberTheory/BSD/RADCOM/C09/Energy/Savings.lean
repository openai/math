module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Input
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense
import Mathlib.MeasureTheory.Integral.Average

/-!
# Overlap and twirled savings

Linearity, almost everywhere invariance, Fubini for Haar averages.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

section Overlap

variable (P P' Q Q' : Profile G) (x : Z G)

lemma overlap_integrable :
    Integrable (fun z => z.R * P z * Q (z*x)) (kappa G) :=
  P.integrable_R.mul_bdd
    (Q.measurable.comp (measurable_id.mul_const x)).aestronglyMeasurable
    (.of_forall fun z => by
      change ‖Q (z*x)‖ ≤ Q.height
      rw [Real.norm_of_nonneg (Q.nonneg _)]
      exact Q.le_height _)

lemma norm_overlap_le : ‖overlap P Q x‖ ≤ P.comass * Q.height := by
  rw [overlap, Profile.comass, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (P.integrable_R.mul_const _)
  refine .of_forall fun z => ?_
  have h := mul_nonneg z.R_pos.le (P.nonneg z)
  rw [Real.norm_of_nonneg (mul_nonneg h (Q.nonneg _))]
  exact mul_le_mul_of_nonneg_left (Q.le_height _) h

lemma overlap_add_left :
    overlap (P+P') Q x = overlap P Q x + overlap P' Q x := by
  simp only [overlap, Profile.add_apply, mul_add, add_mul]
  exact integral_add (overlap_integrable ..) (overlap_integrable ..)

lemma overlap_add_right :
    overlap P (Q+Q') x = overlap P Q x + overlap P Q' x := by
  simp only [overlap, Profile.add_apply, mul_add]
  exact integral_add (overlap_integrable ..) (overlap_integrable ..)


lemma overlap_congr {P P' Q Q' : Profile G} (hP : P =ᵐ[kappa G] P')
    (hQ : Q =ᵐ[kappa G] Q') : overlap P Q x = overlap P' Q' x := by
  have hm := (measurePreserving_mul_right (kappa G) x).quasiMeasurePreserving.ae hQ
  unfold overlap
  apply integral_congr_ae
  filter_upwards [hP, hm] with z hz hz'
  rw [hz, hz']

lemma overlap_rt (y : Z G) :
    overlap (P.rt y) (Q.rt y) x = y.R * overlap P Q (y*x*y⁻¹) := by
  unfold overlap
  rw [← integral_mul_right_eq_self _ y, ← integral_const_mul]
  simp only [Z.R_mul, Profile.rt_apply, mul_inv_cancel_right]
  congr 1
  ext z
  simp only [mul_assoc]
  ring

lemma continuous_overlap : Continuous (overlap P Q) := by
  let D := P.weight Z.R Z.continuous_R (fun z => z.R_pos.le)
  have hi (A : Profile G) : Integrable (fun z => D z * A z) (kappa G) := by
    simpa only [mul_one] using! overlap_integrable P A 1
  let f (A : Profile G) := ∫ z, D z * A z ∂kappa G
  have hl : LipschitzWith ⟨D.height, D.height_nonneg⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    rw [dist_eq_norm, A.dist_eq, ← integral_const_mul]
    unfold f
    rw [← integral_sub (hi A) (hi B)]
    apply norm_integral_le_of_norm_le ((A.integrable.sub B.integrable).abs.const_mul _)
    refine .of_forall fun z => ?_
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (D.nonneg z), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (D.le_height _) (abs_nonneg _)

  have ht : Continuous (fun x => Q.rt x⁻¹) :=
    Profile.continuous_rt continuous_const continuous_inv
  apply (hl.continuous.comp ht).congr
  intro x
  simp only [Function.comp_apply, f, Profile.rt_apply, inv_inv]
  rfl

lemma overlap_integrable_comp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Z G} (hf : Measurable f) :
    Integrable (fun x => overlap P Q (f x)) μ :=
  .of_bound ((continuous_overlap P Q).measurable.comp hf).aestronglyMeasurable _
    (.of_forall fun x => norm_overlap_le P Q (f x))

end Overlap

section Savings

variable (R : Rotation B G) (P Q : Profile G) (p : B.good)

lemma measurable_site (j : ℕ) :
    Measurable (fun ω => (R.α ⟨p,ω⟩)^j) :=
  (Z.measurable_mk (measurable_const (a := logPrime p)) (R.measurable p)).pow_const j

lemma integrable_overlap (j : ℕ) :
    Integrable (fun ω => overlap P Q ((R.α ⟨p,ω⟩)^j)) (B.μ p) :=
  overlap_integrable_comp P Q (measurable_site R p j)

/-- Angular conjugation by x. -/
def twist (x : G) (z : Z G) : Z G := ⟨0,x⟩ * z * (⟨0,x⟩ : Z G)⁻¹

@[simp] lemma t_twist (x : G) (z : Z G) : (twist x z).t = z.t := by simp [twist]

@[simp] lemma g_twist (x : G) (z : Z G) : (twist x z).g = x * z.g * x⁻¹ := rfl

lemma overlap_twist (x : G) (z : Z G) :
    overlap (P.rt ⟨0,x⟩) (Q.rt ⟨0,x⟩) z = overlap P Q (twist x z) := by
  simp [overlap_rt, Z.R, twist]

lemma integrable_twist (j : ℕ) :
    Integrable (fun x => overlap P Q (twist x.1 ((R.α ⟨p,x.2⟩)^j)))
      (G.haar.prod (B.μ p)) := by
  apply overlap_integrable_comp
  exact ((Z.measurable_mk measurable_const measurable_fst).mul
    ((measurable_site R p j).comp measurable_snd)).mul
      (Z.measurable_mk measurable_const measurable_fst).inv

/-- Single-prime savings averaged over simultaneous right rotations. -/
def avgSave (S : Rotation B G) (D E : Profile G) (s : B.good) : ℝ :=
  logPrime s * ∑ j ∈ Finset.Icc 1 2,
    ∫ x, overlap D E (twist x.1 ((S.α ⟨s,x.2⟩)^(j : ℕ))) ∂G.haar.prod (B.μ s)


lemma avgSave_add_left (P' : Profile G) :
    avgSave R (P+P') Q p = avgSave R P Q p + avgSave R P' Q p := by
  simp only [avgSave, overlap_add_left]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    integral_add (integrable_twist ..) (integrable_twist ..)

lemma avgSave_add_right (Q' : Profile G) :
    avgSave R P (Q+Q') p = avgSave R P Q p + avgSave R P Q' p := by
  simp only [avgSave, overlap_add_right]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    integral_add (integrable_twist ..) (integrable_twist ..)

lemma avgSave_congr {P Q P' Q' : Profile G} (hP : P =ᵐ[kappa G] P')
    (hQ : Q =ᵐ[kappa G] Q') : avgSave R P Q p = avgSave R P' Q' p := by
  simp only [avgSave, overlap_congr _ hP hQ]

lemma integrable_savings :
    Integrable (fun x => savings R (P.rt ⟨0,x⟩) (Q.rt ⟨0,x⟩) p) G.haar := by
  simp only [savings, overlap_twist]
  exact (integrable_finsetSum _ fun j _ =>
    (integrable_twist R P Q p j).integral_prod_left).const_mul _

lemma integral_savings :
    ∫ x, savings R (P.rt ⟨0,x⟩) (Q.rt ⟨0,x⟩) p ∂G.haar = avgSave R P Q p := by
  simp only [savings, overlap_twist, integral_const_mul, avgSave]
  rw [integral_finsetSum]
  · congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (integral_prod _ (integrable_twist R P Q p j)).symm
  · exact fun j _ => (integrable_twist R P Q p j).integral_prod_left

/-- Twirled directed correlation. -/
def saved (S : Rotation B G) (T : Finset B.good) (P Q : Profile G) : ℝ :=
  ∑ p ∈ T, avgSave S P Q p

variable (T : Finset B.good)

lemma saved_le_some :
    ∃ x : G, saved R T P Q ≤ ∑ p ∈ T, savings R (P.rt ⟨0,x⟩) (Q.rt ⟨0,x⟩) p := by
  simpa only [integral_finsetSum T (fun p _ => integrable_savings R P Q p), integral_savings]
    using! exists_integral_le (integrable_finsetSum T (fun p _ => integrable_savings R P Q p))

lemma saved_add_left (P' : Profile G) :
    saved R T (P+P') Q = saved R T P Q + saved R T P' Q := by
  simp [saved, avgSave_add_left, Finset.sum_add_distrib]

lemma saved_add_right (Q' : Profile G) :
    saved R T P (Q+Q') = saved R T P Q + saved R T P Q' := by
  simp [saved, avgSave_add_right, Finset.sum_add_distrib]

lemma saved_congr {P Q P' Q' : Profile G} (hP : P =ᵐ[kappa G] P')
    (hQ : Q =ᵐ[kappa G] Q') : saved R T P Q = saved R T P' Q' := by
  simp only [saved, avgSave_congr R _ hP hQ]

lemma t_pow (x : Z G) (j : ℕ) : (x^j).t = j * x.t := by
  induction j <;> simp [pow_succ, *, add_mul]

lemma g_pow (x : Z G) (j : ℕ) : (x^j).g = x.g ^ j := by
  induction j <;> simp [pow_succ, *]

lemma saved_vanish
    (h : ∀ z ∈ P.support, ∀ w ∈ Q.support, w.t < z.t + Real.log 2) :
    saved R T P Q = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => ?_)
  rw [← integral_zero _ ℝ (μ := G.haar.prod (B.μ p))]
  congr 1
  funext x
  rw [overlap, ← integral_zero _ ℝ (μ := kappa G)]
  congr 1
  funext z
  by_cases hz : P z = 0
  · rw [hz, mul_zero, zero_mul]
  refine mul_eq_zero_of_right _ ?_
  by_contra hn
  have hh := h z hz _ hn
  rw [Z.t_mul, t_twist, t_pow, add_lt_add_iff_left] at hh
  have hl : Real.log 2 ≤ logPrime p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast p.val.property.two_le)
  exact hh.not_ge (hl.trans (le_mul_of_one_le_left (logPrime_pos _).le
    (by exact_mod_cast (Finset.mem_Icc.mp hj).1)))

@[simp] lemma saved_zero_left : saved R T 0 Q = 0 := by
  simpa using saved_add_left R 0 Q T 0

@[simp] lemma saved_zero_right : saved R T P 0 = 0 := by
  simpa using saved_add_right R P 0 T 0

end Savings

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
