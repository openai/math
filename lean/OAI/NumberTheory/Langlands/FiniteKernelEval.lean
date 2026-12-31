module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteMoment
public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.WeilDegree.RegProbability
import OAI.NumberTheory.Langlands.UpperRam.WildMeasure
import OAI.NumberTheory.Langlands.SU2.PoissonTransform
import OAI.NumberTheory.Langlands.AverageParam
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.FRep.NoSmall
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Finite contact integrals and Euler factors
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands Extensions

open _root_.MeasureTheory Set _root_.Filter _root_.Topology WeilDegree UpperRam
open scoped ENNReal

private theorem integral_poissonMeasure_sym {r : ℝ} (hr : r ∈ Icc 0 1) (k : ℕ) :
    ∫ u, (SU2.sym k).char u⁻¹ ∂SU2.poissonMeasure r = (r : ℂ)^k := by
  rw [SU2.poissonMeasure, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (SU2.poisson_nonneg hr.1 _), Complex.real_smul]
    rw [← integral_inv_eq_self]
    have e (u) : SU2.poisson r u⁻¹ = SU2.poisson r u := by simp [SU2.poisson]
    simp only [e, inv_inv, SU2.integral_poisson_char hr]
  · exact (SU2.measurable_poisson _).ennreal_ofReal
  · exact .of_forall fun _ => ENNReal.ofReal_lt_top

variable (W : Type*) [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W]


namespace Param

omit [MeasurableSpace W] [BorelSpace W] in
private theorem angular (x : W) (ht : 0 ≤ HasTime.time x) (l : Multiset (Param W × ℕ)) :
    ∫ u, (l.map (fun b : Param W × ℕ => b.1.sp b.2)).sum.char (x,u)⁻¹
      ∂SU2.poissonMeasure (Real.exp (-HasTime.time x / 2)) =
      (l.map (fun b : Param W × ℕ => b.1.twist ((b.2 : ℂ)/2))).sum.char x⁻¹ := by
  have hr : Real.exp (-HasTime.time x / 2) ∈ Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have := SU2.probability_poissonMeasure hr
  induction l using Multiset.induction with
  | empty => simp
  | cons b l ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, char_add,
        Multiset.map_cons, Multiset.sum_cons, char_add]
    simp only [Pi.add_apply]
    rw [integral_add, ih]
    · congr 1
      simp only [char_sp, Prod.fst_inv, Prod.snd_inv, char_twist, HasTime.time_inv]
      rw [integral_const_mul, integral_poissonMeasure_sym hr,
          Complex.ofReal_exp, ← Complex.exp_nat_mul, mul_comm (b.1.char _)]
      push_cast
      ring_nf
    · exact ((continuous_char _).comp (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end Param

lemma WeilDegree.ae_degHaar (n : ℤ) :
    ∀ᵐ x ∂degHaar W n, deg x = n := by
  unfold degHaar
  rw [subHaar_eq, Measure.map_map (by fun_prop) measurable_subtype_coe,
      ae_map_iff (by fun_prop) (measurableSet_eq_fun continuous_deg.measurable measurable_const)]
  exact .of_forall fun x => by simp [(mem_inertia W).mp x.2]

lemma WeilDegree.ae_regSlice (m : ℕ) :
    ∀ᵐ x ∂regSlice W m, deg x.1 = m := by
  unfold regSlice SU2.poissonMeasure
  exact Measure.quasiMeasurePreserving_fst.ae (ae_degHaar W _)

variable [T2Space W]

lemma WeilDegree.integrable_regSlice (m : ℕ) {f : W × SU2 → ℂ} (hf : Continuous f) :
    Integrable f (regSlice W m) := by
  let t := m * Real.log (q W)
  have h := hf.continuousOn.integrableOn_compact (μ := regSlice W m) (HasTime.compact_time t t)
  unfold IntegrableOn at h
  rw [Measure.restrict_eq_self_of_ae_mem] at h
  · exact h
  · filter_upwards [ae_regSlice W m] with x hx
    change HasTime.time x.1 ∈ Icc t t
    simp [time_eq, hx, t]

variable {W}

theorem Param.integral_regSlice (P : Param (W × SU2))
    (hd : (P.spFactors.map (fun b : Param W × ℕ => b.1.sp b.2)).sum = P)
    (m : ℕ) :
    ∫ x, P.char x⁻¹ ∂regSlice W m = P.eulerRoots.powerSum m := by
  rw [eulerRoots, powerSum_roots, eulerPart, char_fixed_eq_integral]
  have hi := integrable_regSlice W m (P.continuous_char.comp continuous_inv)
  have hr : Real.exp (-(m * Real.log (q W)) / 2) ∈ Icc 0 1 := by
    have : 0 < Real.log (q W) := Real.log_pos (by exact_mod_cast one_lt_q)
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
      rw [neg_div, neg_nonpos]; positivity)⟩
  have := SU2.probability_poissonMeasure hr
  simp only [Function.comp_def] at hi
  rw [regSlice, integral_prod _ hi]
  calc _ = ∫ x, P.kerPart.char x⁻¹ ∂degHaar W m := by
         apply integral_congr_ae
         filter_upwards [ae_degHaar W m] with x hx
         have he : HasTime.time x = m * Real.log (q W) := by simp [time_eq, hx]
         have ht := Param.angular W x (by
           rw [he]
           exact mul_nonneg (by positivity) (Real.log_pos (by exact_mod_cast one_lt_q)).le)
           P.spFactors
         rwa [he, hd] at ht
       _ = _ := ?_
  rw [degHaar, subHaar_eq, Measure.map_map (by fun_prop) measurable_subtype_coe,
      integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [← integral_inv_eq_self]
  simp only [Function.comp_apply, mul_inv_rev, Subgroup.coe_inv, inv_inv, zpow_natCast, inv_pow]
  exact integral_congr_ae (.of_forall fun x => char_mul_comm ..)

variable [UpperRam W] [LocallyCompactSpace W] [SecondCountableTopology W]

lemma UpperRam.ae_wildMeasure : ∀ᵐ x ∂wildMeasure W, deg x = 0 := by
  rw [ae_iff, wildMeasure_apply _ (S := {x : W | ¬ deg x = 0})
    (measurableSet_eq_fun continuous_deg.measurable measurable_const).compl]
  refine Eq.trans ?_ (show (∫⁻ _r in Ioi (0:ℝ), (0:ℝ≥0∞)) = 0 by simp)
  refine lintegral_congr fun r => ?_
  rw [← ae_iff]
  exact (ae_subHaar _).mono fun _ hx => ram_le W r hx

lemma UpperRam.integrable_wildMeasure {f : W → ℂ} (hf : Continuous f)
    (he : ∀ᶠ r in atTop, ∀ x : W, x ∈ ram r → f x = 0) :
    Integrable f (wildMeasure W) := by
  have : IsFiniteMeasure ((wildMeasure W).restrict (Function.support f)) := by
    apply isFiniteMeasure_restrict.mpr
    apply (wildMeasure_lt_top W (measurableSet_support hf.measurable) _).ne
    filter_upwards [he] with r hr
    exact disjoint_left.mpr fun x hx hx' => hx (hr x hx')
  rw [← integrableOn_iff_integrable_of_support_subset Subset.rfl, IntegrableOn]
  have h := hf.continuousOn.integrableOn_compact
    (μ := (wildMeasure W).restrict (Function.support f)) compact_ker
  unfold IntegrableOn at h
  rwa [Measure.restrict_eq_self_of_ae_mem (s := {g | deg g = 0}) (ae_restrict_of_ae ae_wildMeasure)] at h

theorem Param.integrable_char_wildMeasure (P : Param W) :
    Integrable (fun x => P.char x⁻¹ - P.dim) (wildMeasure W) := by
  obtain ⟨U,hU,h⟩ := P.isContinuous_rep.exists_small
  apply integrable_wildMeasure (by fun_prop)
  filter_upwards [eventually_ram_subset W hU] with r hr x hx
  have h' : P.rep.ρ x⁻¹ = P.rep.ρ 1 := by
    rw [map_one]; exact h (ram r) hr ((ram r).inv_mem hx)
  rw [← P.char_one_group, ← P.char_rep]
  simp [FRep.char, h']

open ProbabilityTheory in
theorem Param.integral_wildMeasure (P : Param W) :
    (∫ x, P.char x⁻¹ - P.dim ∂wildMeasure W) = -(P.swan : ℂ) := by
  have hm := P.integrable_char_wildMeasure
  rw [wildMeasure_eq_bind] at hm ⊢
  refine (Kernel.integral_comp (a := ())
    (κ := Kernel.const Unit (volume.restrict (Ioi 0))) (η := ⟨_,measurable_subHaar_ram W⟩)
    hm).trans ?_
  rw [swan, FRep.swan, ← integral_complex_ofReal, ← integral_neg]
  refine integral_congr_ae (.of_forall fun r => ?_)
  change (∫ x, P.char x⁻¹ - P.dim ∂subHaar (ram r)) = _
  have := isCompact_iff_compactSpace.mp (compact_ram W r)
  rw [subHaar_eq, integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [← integral_inv_eq_self]
  simp only [Subgroup.coe_inv, inv_inv, FRep.ramCodim]
  rw [integral_sub _ (integrable_const _)]
  · rw [← P.fixedDim_eq_integral]
    simp
  · exact (P.continuous_char.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma WeilDegree.ae_kernelSlice (m : ℕ) :
    ∀ᵐ x ∂kernelSlice W m, deg x.1 = m := by
  rw [kernelSlice, ae_add_measure_iff]
  refine ⟨ae_regSlice W m, ?_⟩
  split
  · subst m
    rw [ae_map_iff (by fun_prop) _]
    swap; exact measurableSet_eq_fun
      (continuous_deg.comp continuous_fst).measurable measurable_const
    simpa using (ae_wildMeasure (W := W))
  · simp

theorem Param.integrable_wild_component (P : Param (W × SU2)) :
    Integrable (fun x => P.char x⁻¹ - P.dim) ((wildMeasure W).map fun w => (w,1)) := by
  rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (by fun_prop)]
  simpa [Function.comp_def] using
    (P.comp (ContinuousMonoidHom.inl _ _)).integrable_char_wildMeasure

theorem Param.integrable_kernelSlice_zero (P : Param (W × SU2)) :
    Integrable (fun x => P.char x⁻¹ - P.dim) (kernelSlice W 0) := by
  rw [kernelSlice, ite_eq_left rfl]
  exact (integrable_regSlice _ _ (by fun_prop)).add_measure P.integrable_wild_component

omit [MeasurableSpace W] [BorelSpace W] [T2Space W] [UpperRam W]
  [LocallyCompactSpace W] [SecondCountableTopology W] in
private theorem Param.wild_component_char (P : Param (W × SU2))
    (hd : (P.spFactors.map (fun b : Param W × ℕ => b.1.sp b.2)).sum = P)
    {x : W} (hx : deg x = 0) :
    P.char (x,1) = P.weilPart.char x := by
  rw [weilPart]
  conv_lhs => rw [← hd]
  clear hd
  induction P.spFactors using Multiset.induction with
  | empty => simp
  | cons b l ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, char_add, Pi.add_apply, ih]
    congr 1
    simp [Finset.sum_apply, time_eq, hx, mul_comm]

theorem Param.integral_kernelSlice_zero (P : Param (W × SU2))
    (hd : (P.spFactors.map (fun b : Param W × ℕ => b.1.sp b.2)).sum = P) :
    (∫ x, P.char x⁻¹ - P.dim ∂kernelSlice W 0) = -(P.artin : ℂ) := by
  have d : (P.dim : ℂ) = P.weilPart.dim := by
    rw [← char_one_group, ← char_one_group]; exact P.wild_component_char hd (by simp)
  have e : ∀ᵐ w ∂wildMeasure W,
      P.char (w,1)⁻¹ - P.dim = P.weilPart.char w⁻¹ - P.weilPart.dim := by
    filter_upwards [ae_wildMeasure] with w hw
    simp [P.wild_component_char hd (x := w⁻¹) (by simp [hw]), d]
  rw [kernelSlice, ite_eq_left rfl,
      integral_add_measure _ P.integrable_wild_component,
      integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_congr_ae e, P.weilPart.integral_wildMeasure]
  · rw [integral_sub (integrable_regSlice _ _ (by fun_prop)) (integrable_const _),
      P.integral_regSlice hd, artin, eulerRoots, Param.powerSum_roots]
    simp
    ring
  · exact integrable_regSlice _ _ (by fun_prop)

namespace FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [FullLocal K] [FullLocalBasic K] [FullFiniteContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

lemma fieldContact_pos {v : FinPlace F} (P : Prolong K ι v) (m : ℕ+) :
    P.fieldContact.restrict {z | z.1.toAdd = primeTimeK (v,m)} =
      ENNReal.ofReal v.logNorm • (regSlice P.W m).map P.locFin := by
  refine (FullFiniteContact.formula P m).trans ?_
  rw [kernelSlice, ite_eq_right m.pos.ne', add_zero,
    mapOffOne_eq_restrict_map (show AEMeasurable P.locFin _ from by fun_prop),
    Measure.restrict_eq_self_of_ae_mem]
  · rfl
  · refine (ae_map_iff (by fun_prop) (measurableSet_singleton _).compl).mpr ?_
    filter_upwards [ae_regSlice P.W m] with x hx h
    have : P.locFin x = 1 := h
    have h0 := (P.locFin_time_one x).mp (by rw [this]; rfl)
    exact (Int.natCast_pos.mpr m.pos).ne (h0.symm.trans hx)

variable (K)

/-- Contact moments from the `sp` decomposition and the local law. -/
theorem finiteMoment_of_decomp
    (hd : ∀ {G : Type} [Group G] [TopologicalSpace G] (P : Param (G × SU2)),
      (P.spFactors.map (fun b : Param G × ℕ => b.1.sp b.2)).sum = P) :
    FiniteMoment K := by
  constructor
  · intro F _ _ ι v P E m
    rw [fieldContact_pos, integral_smul_measure, ENNReal.toReal_ofReal v.logNorm_pos.le,
        Complex.real_smul, integral_map (by fun_prop)
        (Continuous.aestronglyMeasurable (by fun_prop)),
        ← Param.integral_regSlice _ (hd _)]
    simp only [Param.char_comp, map_inv]
  · intro F _ _ ι v P E
    have he : P.fieldContact.restrict {z | z.1 = 1} =
        ENNReal.ofReal v.logNorm • mapOffOne P.locFin (kernelSlice P.W 0) := by
      simpa only [Nat.cast_zero, zero_mul] using! FullFiniteContact.formula P 0
    rw [he, integral_smul_measure, ENNReal.toReal_ofReal v.logNorm_pos.le,
        Complex.real_smul, integral_mapOffOne (by fun_prop)
          (Continuous.aestronglyMeasurable (by fun_prop)) (by simp),
        neg_mul, ← mul_neg, ← Param.integral_kernelSlice_zero _ (hd _)]
    simp only [Param.dim_comp, Param.char_comp, map_inv]
