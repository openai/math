module

public import OAI.NumberTheory.Langlands.ArchGL.Discrete.Gram
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.Analysis.Langlands.InversionAE

/-!
# Mirabolic action for discrete series

Mirabolic action on L²(ℝ) by modulation and dilation.
Irreducible; transforms wave vectors as required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Analysis.Langlands

open Set Complex MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

variable (a : ℝˣ) (b : ℝ)

/-- Multiplier for mirabolic action. -/
def factor (x : ℝ) : ℂ :=
  Real.sqrt |(a : ℝ)| * exp (I * b * x)

lemma factor_sq (x : ℝ) : conj (factor a b x) * factor a b x = |(a : ℝ)| := by
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, factor, norm_mul, norm_exp]
  simp

/-- Dilation-modulation. -/
def act (f : H) (x : ℝ) : ℂ := factor a b x * f ((a : ℝ) * x)

lemma act_inner (f g : H) :
    (∫ x, ⟪act a b f x, act a b g x⟫_ℂ) = ⟪f, g⟫_ℂ := by
  have point (x : ℝ) : ⟪act a b f x, act a b g x⟫_ℂ =
      |(a : ℝ)| • ⟪f ((a : ℝ) * x), g ((a : ℝ) * x)⟫_ℂ := by
    rw [act, act, RCLike.inner_apply', RCLike.inner_apply', map_mul, mul_mul_mul_comm, factor_sq]
    rfl
  simp_rw [point]
  rw [integral_smul, Measure.integral_comp_mul_left (fun x => ⟪f x, g x⟫_ℂ),
    L2.inner_def, smul_smul]
  simp

lemma memLp_act (f : H) : MemLp (act a b f) 2 volume := by
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hm : Measurable (act a b f) := by unfold act factor; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [act, norm_mul, mul_pow, factor, norm_exp]
  have hi : Integrable (fun x => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp (Lp.memLp f)
  simpa using (((integrable_comp_mul_left_iff _ a.ne_zero).mpr hi).const_mul |(a : ℝ)|)

/-- Mirabolic action. -/
@[no_expose] def mir (f : H) : H :=
  (memLp_act a b f).toLp _

lemma coe_mir (f : H) :
    ∀ᵐ x ∂volume, mir a b f x = factor a b x * f ((a : ℝ) * x) :=
  (memLp_act a b f).coeFn_toLp

lemma inner_mir (f g : H) : ⟪mir a b f, mir a b g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, ← act_inner a b f g]
  apply integral_congr_ae
  filter_upwards [coe_mir a b f, coe_mir a b g] with x hf hg
  rw [hf, hg]
  rfl

variable {a} {f g : H}

private lemma zero_ae (h : ∀ b : ℝ, ⟪g, mir a b f⟫_ℂ = 0) :
    ∀ᵐ x ∂volume, g x = 0 ∨ f ((a : ℝ)*x) = 0 := by
  have hF : (fun x => ⟪g x, mir a 0 f x⟫_ℂ) =ᵐ[volume] (fun _ => 0) := by
    apply ae_eq_of_angFT_eq (L2.integrable_inner ..) (integrable_zero ..)
    funext b
    rw [angFT_zero_left, ← h b, L2.inner_def, angFT_eq_integral]
    apply integral_congr_ae
    filter_upwards [coe_mir a b f, coe_mir a 0 f] with x hb h0
    rw [hb, h0, RCLike.inner_apply', RCLike.inner_apply', smul_eq_mul]
    simp [factor]
    ring
  filter_upwards [hF, coe_mir a 0 f] with x he h0
  rw [h0, RCLike.inner_apply'] at he
  simpa [factor, a.ne_zero] using he

/-- Irreducibility: each nonzero f generates. -/
lemma zero_of_orthog (hf : f ≠ 0) (h : ∀ a b, ⟪g, mir a b f⟫_ℂ = 0) :
    g = 0 := by
  have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  have hc : ∀ᵐ x ∂volume, ∀ᵐ a ∂volume, g x = 0 ∨ f (a*x) = 0 := by
    rw [Measure.ae_ae_comm]
    · filter_upwards [hz] with a ha
      exact zero_ae (h (Units.mk0 a ha))
    · have hm : Measurable f := (Lp.stronglyMeasurable f).measurable
      have hn : Measurable g := (Lp.stronglyMeasurable g).measurable
      exact (measurableSet_eq_fun (hn.comp measurable_fst) measurable_const).union
        (measurableSet_eq_fun (hm.comp (measurable_snd.mul measurable_fst)) measurable_const)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm
  filter_upwards [hz, hc] with x hx hcx
  change g x = 0
  by_contra hn
  apply hf
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hx)).ae hcx] with y hy
  simpa [smul_eq_mul, mul_right_comm x⁻¹ y, hx] using hy.resolve_left hn

end OAI.NumberTheory.Langlands.ArchGL.Discrete
