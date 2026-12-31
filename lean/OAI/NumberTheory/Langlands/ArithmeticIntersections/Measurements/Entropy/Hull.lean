module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Stocked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab
import OAI.NumberTheory.Langlands.Tensor.Support

/-!
# Apertures (including open-ended)

Widening shield and exact width-slopes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter NumberField MeasureTheory
open Real (log exp)
open scoped Topology RealInnerProductSpace Classical

set_option autoImplicit false

namespace Literal.Hood

open Tensor Set

variable (C : Hood) (o : Pole)

/-- Back and optional walls. -/
def edgeVec : Option C.Edge → Plane
  | none => -o.axis
  | some i => C.wall o i

lemma edgeVec_ne (i) : C.edgeVec o i ≠ 0 := by
  cases i with
  | none => apply norm_ne_zero_iff.mp; simp [edgeVec]
  | some i => exact smul_ne_zero (C.bevel i).pos.ne' ((C.edge i).vec_ne _)

def wings (s : ℝ) : Finset Plane :=
  (Set.finite_range (fun i => s • C.edgeVec o i)).toFinset

lemma mem_wings (s z) :
    z ∈ C.wings o s ↔ ∃ i, s • C.edgeVec o i = z := by simp [wings]

lemma win (s i) : s • C.edgeVec o i ∈ C.wings o s :=
  (C.mem_wings ..).mpr ⟨_,rfl⟩

lemma back (s) : -s • o.axis ∈ C.wings o s := by simpa [edgeVec] using C.win o s none

def vertices (s : ℝ) := insert 0 (C.wings o s)

lemma vertices_zero (s) : 0 ∈ C.vertices o s := Finset.mem_insert_self ..


lemma cut_eq :
    C.cut = {x | ∀ i, ⟪C.edgeVec o i,o.slice x⟫ < 0} := by
  ext x
  simp only [cut,mem_ofPred]
  constructor
  · intro h i
    cases i with
    | none => simp [edgeVec]
    | some i =>
      rw [edgeVec,wall,real_inner_smul_left,Edge.inner_vec,Pole.v_slice,mul_one]
      exact mul_neg_of_pos_of_neg (C.bevel i).pos (h _ _ (Option.some_get _).symm)
  · intro h d k hk
    let i : C.Edge := ⟨d,by simp [hk]⟩
    have fk : C.bevel i = k := Option.some.inj ((Option.some_get i.property).trans hk)
    specialize h (some i)
    rw [edgeVec,wall,real_inner_smul_left,Edge.inner_vec,Pole.v_slice,mul_one,edge,fk] at h
    rw [← mul_zero k.len] at h
    exact (mul_lt_mul_iff_right₀ k.pos).mp h

lemma wedge_eq :
    o.wedge C.cut = {q | ∀ i, ⟪C.edgeVec o i,q⟫ < 0} := by
  ext q
  simp only [C.cut_eq o,Pole.wedge,mem_ofPred]
  constructor
  · rintro ⟨h,k⟩ i
    rw [← o.at_slice h.ne',real_inner_smul_right]
    exact mul_neg_of_pos_of_neg h (k i)
  · intro h
    have k : 0 < o.v q := by simpa only [edgeVec,inner_neg_left,Pole.inner_axis,neg_neg_iff_pos] using h none
    refine ⟨k,fun i => (mul_lt_mul_iff_right₀ k).mp ?_⟩
    rw [mul_zero,← real_inner_smul_right,o.at_slice k.ne']
    exact h i

lemma measurable_cut : MeasurableSet C.cut := by
  rw [C.cut_eq .plus,ofPred_forall]
  exact .iInter (fun _ => measurableSet_lt (by fun_prop) measurable_const)


lemma shield_pick (g : ℝ → ℝ) (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ F, g F.arch ≤ g C.arch + ε ∧ ∀ H, ∀ᶠ R in atTop, Shield o (C.vertices o R) H F := by
  let T (n : ℕ) := {x | ∀ i, ⟪C.edgeVec o i,o.slice x⟫ ≤ 1/(n+1 : ℝ)}
  have tm n : MeasurableSet (T n) := by
    simp only [T,ofPred_forall]
    exact .iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  have ta : Antitone T := by
    intro n m e _ h i
    exact (h i).trans (by gcongr)
  have ae (i) : ∀ᵐ x ∂slopeMeasure, ⟪C.edgeVec o i,o.slice x⟫ ≠ 0 := by
    cases i with
    | none => simp [edgeVec]
    | some i =>
      have h : ∀ᵐ x ∂slopeMeasure, x ≠ (C.edge i).slope := by simp [ae_iff]
      filter_upwards [h] with x hx
      rw [edgeVec,wall,real_inner_smul_left,Edge.inner_vec,Pole.v_slice,mul_one]
      exact mul_ne_zero (C.bevel i).pos.ne' (mul_ne_zero (Pole.sign_ne _) (sub_ne_zero.mpr hx))
  have eq : (⋂ n, T n) =ᵐ[slopeMeasure] C.cut := by
    rw [C.cut_eq o]
    filter_upwards [ae_all_iff.mpr ae] with x hx
    apply propext
    constructor
    · intro h i
      refine lt_of_le_of_ne ?_ (hx i)
      exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat (fun n => mem_iInter.mp h n i)
    · exact fun h => mem_iInter.mpr fun _ i => (h i).le.trans (by positivity)


  have k := tendsto_measure_iInter_atTop (μ := slopeMeasure) (fun n => (tm n).nullMeasurableSet)
    ta ⟨0,measure_ne_top _ _⟩
  rw [measure_congr eq] at k
  have l := (hg.tendsto _).comp ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp k)
  obtain ⟨n,h⟩ := (l.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).exists
  refine ⟨⟨_,_,tm n,ENNReal.toReal_nonneg,
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm⟩,h.le,?_⟩
  intro H
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (H/(1/(n+1 : ℝ)))] with R r u q p w
  refine ⟨p,fun i => ?_⟩
  have h := (w _ (Finset.mem_insert_of_mem (C.win o R i))).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp u) p.le)
  rw [real_inner_smul_left,mul_assoc,mul_le_mul_iff_right₀ r] at h
  rw [← mul_le_mul_iff_right₀ p,← real_inner_smul_right,o.at_slice p.ne',mul_comm]
  exact h


lemma wing_nonempty s : (C.wings o s).Nonempty := ⟨_,C.back o s⟩

private def diff (d s : ℝ) (q : Plane) :=
  suppFun (insert (d • o.axis) (C.wings o s)) q - suppFun (C.vertices o s) q

private lemma diff_eq d s q :
    C.diff o d s q = max (d * o.v q) (suppFun (C.wings o s) q) -
      max 0 (suppFun (C.wings o s) q) := by
  rw [diff,vertices,suppFun_insert (C.wing_nonempty ..),suppFun_insert (C.wing_nonempty ..),
    real_inner_comm,real_inner_smul_left,Pole.inner_axis,inner_zero_right]

private lemma at_diff d :
    ∀ᵐ q ∂Λ Plane, ∀ᶠ s in atTop, C.diff o d s q =
      d * (o.wedge C.cut).indicator o.v q := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_abs_inner_ne (C.edgeVec_ne o i) 0)] with q h
  rw [C.wedge_eq]
  let lo := min (d * o.v q) 0
  let hi := max (d * o.v q) 0
  by_cases k : ∀ i, ⟪C.edgeVec o i,q⟫ < 0
  · filter_upwards [eventually_all.mpr (fun i =>
      eventually_ge_atTop (lo / ⟪C.edgeVec o i,q⟫))] with s hs
    have y : suppFun (C.wings o s) q ≤ lo := by
      apply suppFun_le (C.wing_nonempty ..)
      intro z hz
      obtain ⟨i,rfl⟩ := (C.mem_wings ..).mp hz
      rw [real_inner_comm,real_inner_smul_left]
      exact (div_le_iff_of_neg (k i)).mp (hs i)

    rw [diff_eq, max_eq_left (le_min_iff.mp y).1,max_eq_left (le_min_iff.mp y).2,
      sub_zero,indicator_of_mem (mem_ofPred.mpr k)]
  · rw [indicator_of_notMem]
    swap; exact k
    push Not at k
    obtain ⟨i,k⟩ := k
    have p := k.lt_of_ne (Ne.symm (abs_ne_zero.mp (h i)))
    filter_upwards [eventually_ge_atTop (hi / ⟪C.edgeVec o i,q⟫)] with s hs
    have y : hi ≤ suppFun (C.wings o s) q := by
      refine le_trans ?_ (le_suppFun (C.win o s i) q)
      rw [real_inner_comm,real_inner_smul_left]
      exact (div_le_iff₀ p).mp hs
    rw [diff_eq,max_eq_right (max_le_iff.mp y).1,max_eq_right (max_le_iff.mp y).2,
      sub_self,mul_zero]

lemma axis_ne : o.axis ≠ 0 := norm_ne_zero_iff.mp (by simp)

private lemma desired :
    ∫ q in slab o.axis 1 (exp 1), (o.wedge C.cut).indicator o.v q ∂Λ Plane = C.arch := by
  have e : 1 ≤ exp 1 := Real.one_le_exp zero_le_one
  rw [integral_indicator (o.measurable_wedge C.measurable_cut),
    Measure.restrict_restrict (o.measurable_wedge C.measurable_cut)]
  have eq : o.wedge C.cut ∩ slab o.axis 1 (exp 1) =
      o.wedge C.cut ∩ o.v ⁻¹' Ioo 1 (exp 1) := by
    ext q
    exact and_congr_right (fun h => by simp [slab,o.inner_axis,abs_of_pos h.1])
  rw [eq, integral_eq_lintegral_of_nonneg_ae _ (by fun_prop)]
  · rw [o.lintegral_axial C.measurable_cut measurableSet_Ioo (fun _ h => zero_lt_one.trans h.1)
      (f := ENNReal.ofReal) (by fun_prop), ENNReal.toReal_mul,
      (cost_axialBand zero_lt_one e).toReal]
    simp [arch]
  · exact (ae_restrict_mem ((o.measurable_wedge C.measurable_cut).inter
      (measurableSet_Ioo.preimage o.continuous_v.measurable))).mono fun _ h => h.1.1.le

lemma slope_width d : Tendsto (fun s =>
    meanWidth (insert (d • o.axis) (C.wings o s)) - meanWidth (C.vertices o s))
    atTop (𝓝 (d * C.arch)) := by
  rw [← C.desired o, ← integral_const_mul]
  have integrable z := integrableOn_supp_slab (axis_ne o) zero_lt_one (b := exp 1) z
  refine (tendsto_integral_filter_of_dominated_convergence (F := C.diff o d)
    (fun q => |d * ⟪o.axis,q⟫|) ?_ ?_ ?_ ?_).congr ?_
  · exact .of_forall fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable
  · refine .of_forall fun _ => .of_forall fun q => ?_
    rw [diff_eq,Real.norm_eq_abs,o.inner_axis]
    exact (abs_max_sub_max_le_abs ..).trans (by rw [sub_zero])
  · exact ((integrableOn_inner_slab (axis_ne o) zero_lt_one _).integrable.const_mul _).abs
  · exact ae_restrict_of_ae ((C.at_diff o d).mono fun _ h =>
      tendsto_const_nhds.congr' (h.mono fun _ => Eq.symm))
  · intro s
    unfold diff
    rw [integral_sub (integrable _) (integrable _)]
    simp [integral_slab_supp (axis_ne o) zero_lt_one (Real.one_le_exp zero_le_one)]


end Literal.Hood

namespace Cone

variable (C : Cone)

variable (r : Lengths)

def index (d : Pole) : (C.hood r).Edge := ⟨d,rfl⟩

lemma wing_mem (o d s) : (s * (r d).val) • (C.edge d).vec o ∈ (C.hood r).wings o s := by
  have k : (C.hood r).edge (C.index r d) = C.edge d := by cases d <;> rfl
  simpa only [Hood.edgeVec,Hood.wall,k,
    show ((C.hood r).bevel (C.index r d)).len = (r d).val from rfl, smul_smul] using (C.hood r).win o s (C.index r d)

lemma hood_cut : (C.hood r).cut = Set.Ioo C.l C.h := by
  ext x
  simp only [Hood.cut,hood,Set.mem_ofPred,Option.some.injEq,forall_eq', Set.mem_Ioo]
  constructor
  · intro h
    have p := h .plus
    have m := h .minus
    simp [edge] at p m
    constructor <;> linarith
  · rintro ⟨p,m⟩ d
    cases d <;> simp [edge] <;> linarith

lemma hood_arch : (C.hood r).arch = C.arch := by rw [Hood.arch,C.hood_cut,C.clears.toReal]

end Cone


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
