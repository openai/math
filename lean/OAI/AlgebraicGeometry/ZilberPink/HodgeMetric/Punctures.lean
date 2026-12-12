module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Angles
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Perturbation
import OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Bounds

/-!
# Leg punctures
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace Trail

omit [FiniteDimensional ℚ E]

section
omit [Fintype ι]

open OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc Polynomial

variable (B)

private def tracePoly (x u : ι → ℂ) (w : ℂ) : Polynomial ℂ :=
  ray (algebraMap E ℂ) (splice x w) (splice u 0) B.poly

private lemma trace_eval (x u : ι → ℂ) (w z : ℂ) :
    (tracePoly B x u w).eval z = B.eval (splice (x + z • u) w) := by
  rw [tracePoly,eval_ray,
    show (fun i => splice x w i + splice u 0 i * z) = splice (x + z • u) w from
      funext fun
      | none => by change w + 0*z = w; ring
      | some i => by change x i + u i*z = x i + z*u i; ring]
  rfl

def holes (x u : ι → ℂ) (w : ℂ) : Finset ℂ :=
  (tracePoly B x u w).roots.toFinset

abbrev span : ℕ := B.poly.totalDegree

lemma holes_card (x u : ι → ℂ) (w : ℂ) : (holes B x u w).card ≤ span B :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree_ray_le ..))

variable {B}

lemma good_of_not {x u w} (h : splice x w ∈ B.good) {z}
    (hz : z ∉ holes B x u w) : splice (x + z • u) w ∈ B.good := by
  have ne : tracePoly B x u w ≠ 0 := by
    intro e
    apply h
    simpa [e] using (trace_eval B x u w 0).symm
  change ¬ B.eval _ = 0
  simpa [holes,mem_roots ne, IsRoot, trace_eval] using hz

variable {s c a} (k : Away s c a)
include k

private lemma Away.prod {t : ℝ} (ht : 0 ≤ t) (m : Multiset ℂ) (h : m.toFinset ⊆ s) :
    ‖(m.map (0 - ·)).prod‖ ≤ c ^ m.card * ‖(m.map ((t:ℂ) * a - ·)).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons z m ih =>
    simp only [Multiset.toFinset_cons,Finset.insert_subset_iff] at h
    simpa only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
      pow_succ', mul_mul_mul_comm c (c^_) _, norm_mul,
      show ‖0-z‖ = ‖z‖ by simp] using
      mul_le_mul (k.far h.1 ht) (ih h.2) (norm_nonneg _)
        ((norm_nonneg _).trans (k.far h.1 ht))

lemma Away.ratio {x u w} (h : holes B x u w ⊆ s) {t : ℝ} (ht : 0 ≤ t) :
    ‖B.eval (splice x w)‖ ≤ c ^ span B * ‖B.eval (splice (x + ((t:ℂ)*a) • u) w)‖ := by
  have p := (IsAlgClosed.splits (tracePoly B x u w)).eval_eq_prod_roots
  rw [← trace_eval,
    ← show (tracePoly B x u w).eval 0 = B.eval (splice x w) from by simpa using trace_eval B x u w 0,
    p,p,norm_mul,norm_mul,mul_left_comm (c ^ span B)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (k.prod ht _ h).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ k.one ((card_roots' _).trans (degree_ray_le ..))) (norm_nonneg _)

end

variable {s c a} (k : Away s c a)
include k

lemma Away.stable {x u} (h : holes B x u 0 ⊆ s) (hx : x ∈ B.face.good)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let z := x + ((t:ℂ)*a) • u
    z ∈ B.face.good ∧ size B z ≤ c ^ span B * size B x + ‖u‖ := by
  intro z
  have q := k.ratio h ht.1
  have cp := one_le_pow₀ (n := span B) k.one
  have xn : 0 < ‖B.eval (splice x 0)‖ := norm_pos_iff.mpr ((B.good_face _).mp hx)
  have zn : 0 < ‖B.eval (splice z 0)‖ :=
    pos_of_mul_pos_right (xn.trans_le q) (zero_le_one.trans cp)
  refine ⟨(B.good_face _).mpr (norm_pos_iff.mp zn),?_⟩
  have b : ‖B.eval (splice z 0)‖⁻¹ ≤ c ^ span B * ‖B.eval (splice x 0)‖⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ zn xn, one_mul]
    exact q
  have l : ‖z‖ ≤ ‖x‖+‖u‖ := by
    apply (norm_add_le ..).trans
    rw [add_le_add_iff_left,norm_smul,norm_mul,Complex.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans k.norm)
  simp only [size,mass,norm_splice_zero]
  nlinarith [norm_nonneg x]

end Trail
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
