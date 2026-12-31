module

public import OAI.NumberTheory.Langlands.BetaDefs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Elementary bounds for the archimedean density
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

set_option autoImplicit false


variable {a b x : ℝ}

lemma archDen_pos (hx : 0 < x) : 0 < 1 - Real.exp (-2*x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

lemma archDensity_pos (a : ℝ) (hx : 0 < x) : 0 < archDensity a x :=
  div_pos (Real.exp_pos _) (archDen_pos hx)

@[fun_prop] lemma measurable_archDensity {α : Type*} [MeasurableSpace α] {a x : α → ℝ}
    (ha : Measurable a) (hx : Measurable x) : Measurable (fun t ↦ archDensity (a t) (x t)) := by
  unfold archDensity
  fun_prop

lemma continuousOn_archDensity (a : ℝ) : ContinuousOn (archDensity a) (Ioi 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx ↦ (archDen_pos hx).ne'

lemma archDensity_anti (hx : 0 < x) (h : a ≤ b) : archDensity b x ≤ archDensity a x :=
  div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hx.le)) (archDen_pos hx).le

lemma archDensity_mul_exp (a b x : ℝ) :
    archDensity a x * Real.exp (-b*x) = archDensity (a+b) x := by
  rw [archDensity, archDensity, div_mul_eq_mul_div, ← Real.exp_add,
    show -a*x + -b*x = -(a+b)*x by ring]

lemma archDensity_mul_le (a : ℝ) (hx : 0 < x) :
    archDensity a x * x ≤ Real.exp (-a*x) * (x + 1/2) := by
  rw [archDensity, div_mul_eq_mul_div]
  apply (div_le_iff₀ (archDen_pos hx)).2
  rw [mul_assoc]
  gcongr
  have : (2*x+1)*Real.exp (-2*x) ≤ 1 := by
    calc
      _ ≤ Real.exp (2*x)*Real.exp (-2*x) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linarith

lemma integrable_archDensity_mul (ha : 0 < a) :
    IntegrableOn (fun x ↦ archDensity a x * x) (Ioi 0) := by
  -- trade a linear factor by half-rate
  let C := 2/a + 1/2
  refine ((integrableOn_exp_mul_Ioi (a := -(a/2)) (by linarith) 0).integrable.mul_const C).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (mul_pos (archDensity_pos _ hx) hx).le]
  apply (archDensity_mul_le a hx).trans
  rw [show -(a/2)*x = -a*x+a/2*x by ring, Real.exp_add, mul_assoc]
  gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by unfold C; positivity))
  have e : a/2*x*(2/a) = x := by field_simp
  unfold C
  nlinarith [show 0 < 2/a by positivity]

lemma integrable_archDensity_mul_min (ha : 0 < a) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    IntegrableOn (fun x ↦ archDensity a x * min (C*x) D) (Ioi 0) := by
  refine ((integrable_archDensity_mul ha).integrable.mul_const C).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hd := (archDensity_pos a hx).le
  rw [Real.norm_of_nonneg (by positivity), mul_assoc, mul_comm x]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) hd

lemma integrable_archDensity_Ioi (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (archDensity a) (Ioi b) := by
  refine (((integrable_archDensity_mul ha).mono_set
    (Ioi_subset_Ioi hb.le)).integrable.div_const b).mono' 
    ((measurable_archDensity measurable_const measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : b < x)
  have h := (archDensity_pos a (hb.trans hx)).le
  rw [Real.norm_of_nonneg h, le_div_iff₀ hb]
  gcongr

lemma integrable_archDensity_mul_Ioc (a b : ℝ) :
    IntegrableOn (fun x ↦ archDensity a x * x) (Ioc 0 b) := by
  have H : ContinuousOn (fun x ↦ Real.exp (-a*x) * (x + 1/2)) (Icc 0 b) := by fun_prop
  refine ((H.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).integrable.mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (mul_pos (archDensity_pos _ hx.1) hx.1).le]
  exact archDensity_mul_le a hx.1

end OAI.NumberTheory.Langlands
