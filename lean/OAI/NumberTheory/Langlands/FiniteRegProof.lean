module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteReg
import OAI.NumberTheory.Langlands.RegBasic

/-!
# Regularized finite place from moments and outside term
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup Set
open scoped ENNReal ComplexConjugate

theorem TimeGroup.unlambda_slice {G : Type*} [MeasurableSpace G]
    (μ : Measure (TimeGroup G)) (t : ℝ) :
    (unlambda μ).restrict {z | z.1.toAdd = t} =
      ENNReal.ofReal (Real.exp (-t / 2)) • μ.restrict {z | z.1.toAdd = t} := by
  have hm : MeasurableSet {z : TimeGroup G | z.1.toAdd = t} :=
    measurableSet_eq_fun (show Measurable _ from measurable_fst) measurable_const
  rw [← unlambda_restrict _ hm, unlambda, ← withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [show z.1.toAdd = _ from hz]

namespace FundamentalCurve

open Extensions

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} (P : Prolong K ι v)


private lemma split_integral {f : ZF K ι → ℂ}
    (hf : Integrable f (unlambda P.fieldContact)) :
    let μ := unlambda P.fieldContact
    ∫ z, f z ∂μ = (∫ z in {z | z.1.toAdd = 0}, f z ∂μ) +
      (∑' m : ℕ+, ∫ z in {z | z.1.toAdd = primeTimeK (v,m)}, f z ∂μ) +
      ∑' m : ℕ+, ∫ z in {z | z.1.toAdd = primeTimeK (v,m)}, f z⁻¹ ∂μ := by
  intro μ
  let s (m : ℤ) := {z : ZF K ι | z.1.toAdd = m * v.logNorm}
  have hs m : MeasurableSet (s m) :=
    measurableSet_eq_fun (show Measurable _ from measurable_fst) measurable_const
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro m n hne
    refine Set.disjoint_left.mpr ?_
    rintro z (hm : z.1.toAdd = _) hn
    apply hne
    exact_mod_cast mul_right_cancel₀ v.logNorm_pos.ne' (hm.symm.trans hn)
  have hfull : ∀ᵐ z ∂μ, z ∈ ⋃ m, s m := by
    rw [show μ = unlambda P.fieldContact from rfl, ae_unlambda]
    filter_upwards [P.good_fieldContact.ae_mem] with z hz
    obtain ⟨m,hm⟩ := (P.times _).mpr ⟨z,hz,rfl⟩
    apply mem_iUnion.mpr
    refine ⟨m,?_⟩
    change z.1.toAdd = m * v.logNorm
    rw [← zsmul_eq_mul]
    exact hm.symm
  have hsum := hasSum_integral_iUnion hs hd hf.integrableOn

  change HasSum _ (∫ z in _, _ ∂μ) at hsum
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at hsum
  rw [← hsum.tsum_eq, tsum_int_eq_zero_add_tsum_pnat hsum.summable]
  refine congrArg₂ (· + ·) ?_ (tsum_congr fun m => ?_)
  · simp [s, primeTimeK, μ]
  · have he := P.good_fieldContact.unlambda_inv
    conv_lhs => rw [← he]
    rw [MeasurableEmbedding.setIntegral_map]
    · have : (·⁻¹) ⁻¹' (s (-m)) = {z | z.1.toAdd = primeTimeK (v,m)} := by
        ext z; simp [s,primeTimeK]
      rw [this]
    · exact (Homeomorph.inv _).measurableEmbedding

lemma FiniteOutside.real [FiniteOutside K] :
    (absDegree v.Comp : ℝ) * P.pt.contact.real {z | z.1 = 1 ∧ z.2 ∉ KF K ι} =
      absDiffExp v.Comp * v.logNorm := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal v.logNorm_pos.le] using!
    congrArg ENNReal.toReal (FiniteOutside.formula P)

variable (E : Param (ZF K ι)) (h : ℝ → ℂ)

private def term (z : ZF K ι) : ℂ :=
  let f := fun x : ZF K ι => h x.1.toAdd * E.char x⁻¹
  f z - (if z.1 = 1 then f 1 else 0)

omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
private lemma term_inv (hu : ∀ z, E.char z⁻¹ = conj (E.char z)) (z) :
    term E h z⁻¹ = conj (term E (fun t => conj (h (-t))) z) := by
  simp [term, hu, apply_ite (conj : ℂ →+* ℂ)]

variable [FullLocal K] [FiniteMoment K]

private lemma term_pos (m : ℕ+) :
    (∫ z in {z | z.1.toAdd = primeTimeK (v,m)}, term E h z ∂(unlambda P.fieldContact)) =
      (primeWeightK (v,m) : ℂ) *
            (E.comp P.locFin).eulerRoots.powerSum (m : ℕ) * h (primeTimeK (v,m)) := by
  have hm := measurableSet_eq_fun
    (show Measurable (fun z : ZF K ι => z.1.toAdd) from measurable_fst)
    (measurable_const (a := primeTimeK (v,m)))
  have hp : 0 < primeTimeK (v,m) :=
    mul_pos (by exact_mod_cast m.2) v.logNorm_pos
  rw [unlambda_slice, integral_smul_measure,
      setIntegral_congr_fun hm (g := fun z => h (primeTimeK (v,m)) * E.char z⁻¹) ?_,
      integral_const_mul, FiniteMoment.pos, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Complex.real_smul, primeWeightK, Complex.ofReal_mul]
  · ring
  · rintro z (hz : z.1.toAdd = _)
    have hn : z.1.toAdd ≠ 0 := hz.symm ▸ hp.ne'
    simp [term, hz, show z.1 ≠ 1 from hn]

private lemma term_zero :
    (∫ z in {z | z.1.toAdd = 0}, term E h z ∂(unlambda P.fieldContact)) =
      h 0 * (-(v.logNorm : ℂ) * (E.comp P.locFin).artin) := by
  rw [unlambda_slice]
  simp only [neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, one_smul]
  rw [← FiniteMoment.zero, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_eq_fun
    (show Measurable _ from measurable_fst) measurable_const) ?_
  rintro z (hz : z.1 = 1)
  simp [term,hz,mul_sub]

theorem finiteReg_of_moment [FiniteOutside K] [Reg.Cutoff K] : FiniteReg K where
  formula {F} _ _ {_} {v} P E hu h := by
    intro f hf
    obtain ⟨hi,hr⟩ := Reg.Cutoff.finite v P hf
    have he : f 1 = h 0 * E.dim := by simp [f]
    have hout := congrArg Complex.ofReal (FiniteOutside.real P)
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at hout
    have hint := split_integral P (f := term E h) hi
    dsimp only at hint
    erw [hr, hint, he, hout]
    simp only [term_zero, term_inv _ _ hu, integral_conj, term_pos, Complex.conj_tsum]
    ring
