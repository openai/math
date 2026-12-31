module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts -- internal
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Fourier inversion in axes coordinates

Here we use the phase without 2π. We need
vector-valued inversion on arbitrary finite-dimensional spaces,
with finitely many derivatives. Also a real-valued, modulated form
useful for pullback. So we need some of the same theory here in our setting:
we use mathlib's vector-valued inversion on Euclidean space, transporting
coordinates, volume, inner product and frequency scale.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Axes

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology
open scoped Real

variable {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]

variable (E) in
theorem integrable_weight :
    Integrable (fun x : E => ((1 + ‖x‖) ^ (Fintype.card ι + 1))⁻¹) := by
  have := IsAxesVolume.haar E
  have h : (Module.finrank ℝ E : ℝ) < (↑(Fintype.card ι + 1 : ℕ)) := by
    rw [(repr E).toLinearEquiv.finrank_eq]
    simp
  exact (integrable_one_add_norm h).congr (.of_forall fun x => by
    dsimp
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast])

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : E → V}

omit [FiniteDimensional ℝ E] [IsAxesVolume E] in
theorem integrable_wave (hu : Integrable u) (ξ : E) :
    Integrable (fun x => wave ξ x • u x) :=
  hu.bdd_smul 1 ((contDiff_wave 0).continuous.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun x => (norm_wave ξ x).le)

omit [FiniteDimensional ℝ E] [IsAxesVolume E] in
theorem continuous_ft (hu : Integrable u) : Continuous (ft u) := by
  unfold ft
  refine continuous_of_dominated (fun ξ => (integrable_wave hu _).aestronglyMeasurable)
    (fun ξ => .of_forall fun x => by rw [norm_smul, norm_wave, one_mul])
    hu.norm (.of_forall fun x => ?_)
  exact ((contDiff_wave 0).continuous.comp (continuous_neg.prodMk continuous_const)).smul
    continuous_const

theorem ft_pd (h : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : ι) (ξ : E) :
    ft (pd i u) ξ = (Complex.I * coord i ξ) • ft u ξ := /-impl-/ by
  have := IsAxesVolume.haar E
  have c := (contDiff_wave 1).comp ((contDiff_const (c := -ξ)).prodMk contDiff_id)
  refine (by_parts volume (.lsmul ℝ ℂ) i hc Set.inter_subset_right
    (f := wave (-ξ)) (g := u)
    (fun _ _ => c.contDiffAt) (fun _ _ => h.contDiffAt)).trans ?_
  change -(∫ x, pd i (wave (-ξ)) x • u x) = _
  simp_rw [pd_wave, map_neg, Complex.ofReal_neg, mul_neg, ← smul_smul (-(Complex.I * _)),
    integral_smul, neg_smul, neg_neg]
  rfl

theorem norm_mul_ft_le (h : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (ξ : E) :
    ‖ξ‖ * ‖ft u ξ‖ ≤ ∑ i, ‖axis E i‖ * ‖ft (pd i u) ξ‖ := by
  conv_lhs => lhs; rw [← expansion ξ]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ft_pd h hc, norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, mul_comm ‖coord i ξ‖, mul_assoc]

theorem ft_decay {n : ℕ} (h : ContDiff ℝ n u) (hc : HasCompactSupport u) :
    ∃ C, ∀ ξ, (1 + ‖ξ‖) ^ n * ‖ft u ξ‖ ≤ C := by
  have := IsAxesVolume.haar E
  induction n generalizing u with
  | zero =>
    refine ⟨∫ x, ‖u x‖, fun ξ => ?_⟩
    simpa only [ft, norm_smul, norm_wave, pow_zero, one_mul] using
      norm_integral_le_integral_norm (μ := volume) (fun x => wave (-ξ) x • u x)
  | succ n ih =>
    obtain ⟨C, b⟩ := ih (h.of_le (by exact_mod_cast Nat.le_succ n)) hc
    have g (i) : ContDiff ℝ n (pd i u) :=
      (h.fderiv_right (by simp)).clm_apply contDiff_const
    choose B e using fun i => ih (g i) (hc.fderiv_apply ℝ _)
    refine ⟨C + ∑ i, ‖axis E i‖ * B i, fun ξ => ?_⟩
    rw [pow_succ, mul_assoc, add_mul, one_mul, mul_add]
    apply add_le_add (b ξ)
    have h₁ : ContDiff ℝ 1 u := h.of_le (by exact_mod_cast Nat.succ_pos n)
    refine (mul_le_mul_of_nonneg_left (norm_mul_ft_le h₁ hc ξ) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (e i ξ) (norm_nonneg _)

open scoped FourierTransform

variable [CompleteSpace V]

/-- Inversion for continuous, integrable functions with integrable transform. -/
theorem inversion_integrable (hu : Integrable u) (ht : Integrable (ft u)) (hc : Continuous u)
    (x : E) :
    u x = ((2*π)^Fintype.card ι)⁻¹ • ∫ ξ, wave ξ x • ft u ξ := by
  have := IsAxesVolume.haar E
  -- Transport coordinates and volume to identify the transform.
  let L : EuclideanSpace ℝ ι ≃L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ _).trans (repr E).symm
  have mp : MeasurePreserving L :=
    (volume_repr_symm E).comp (PiLp.volume_preserving_ofLp ι)
  have emb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have ce (y) (i : ι) : coord i (L y) = y i :=
    congrFun ((repr E).apply_symm_apply y.ofLp) i
  have d (y z) : dot (L y) (L z) = inner ℝ y z := by
    simp [dot, ce, PiLp.inner_apply, mul_comm]
  have e : 𝓕 (u ∘ L) = fun ξ => ft u ((2*π) • L ξ) := by
    funext ξ
    rw [Real.fourier_eq', ft, ← mp.integral_comp emb]
    simp only [Function.comp_apply, wave, neg_dot, smul_dot, dot_comm (L ξ), d,
      neg_mul, mul_comm Complex.I]
  obtain ⟨z, rfl⟩ := L.surjective x
  have hi : Integrable (u ∘ L) := mp.integrable_comp_of_integrable hu
  have hf : Integrable (𝓕 (u ∘ L)) := by
    rw [e]
    exact mp.integrable_comp_of_integrable (ht.comp_smul (by positivity))
  have n : Module.finrank ℝ E = Fintype.card ι := by
    rw [(repr E).toLinearEquiv.finrank_eq]; simp
  -- Frequency change of variables in mathlib's inversion.
  have b := volume.integral_comp_smul (fun ξ => wave ξ (L z) • ft u ξ) (2*π)
  rw [n, abs_of_pos (by positivity)] at b
  change (u ∘ L) z = _
  rw [← hi.fourierInv_fourier_eq hf (hc.comp L.continuous).continuousAt,
    Real.fourierInv_eq', e, ← b, ← mp.integral_comp emb]
  simp only [wave, smul_dot, d, mul_comm Complex.I]

/-- Inversion for compactly supported `C^{dimension + 1}` functions. -/
theorem inversion (h : ContDiff ℝ (Fintype.card ι + 1 : ℕ) u) (hc : HasCompactSupport u) :
    Continuous (ft u) ∧ Integrable (ft u) ∧
      ∀ x, u x = ((2*π)^Fintype.card ι)⁻¹ • ∫ ξ, wave ξ x • ft u ξ := by
  have := IsAxesVolume.haar E
  have i : Integrable u := h.continuous.integrable_of_hasCompactSupport hc
  have c := continuous_ft i
  obtain ⟨C, b⟩ := ft_decay h hc
  have t : Integrable (ft u) := ((integrable_weight E).const_mul C).mono'
    c.aestronglyMeasurable (.of_forall fun ξ => by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀' (by positivity)).mpr (b ξ))
  exact ⟨c, t, inversion_integrable i t h.continuous⟩

end

/-! ### Real form -/

open Real (cos)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {u : E → V}

/-- Shifted cosine moment. -/
def cft (u : E → V) (t : ℝ) (ξ : E) : V :=
  ∫ y, cos (dot ξ y + t) • u y

omit [FiniteDimensional ℝ E] [IsAxesVolume E] [FiniteDimensional ℝ V] in
theorem integrable_reconstruction {v : E → V} (i : Integrable v)
    (a : ℝ) (x : E) (t : ℝ) :
    Integrable (fun ξ => cos (a + dot ξ x + t) • v ξ) := by
  have d : Continuous (fun ξ => dot ξ x) :=
    (contDiff_dot 0).continuous.comp (continuous_id.prodMk continuous_const)
  exact i.bdd_smul 1 ((Real.continuous_cos.comp
    ((continuous_const.add d).add continuous_const)).aestronglyMeasurable)
    (.of_forall fun _ => Real.abs_cos_le_one _)

private def expi (t : ℝ) := Complex.exp (t * Complex.I)

private theorem expi_add (t s : ℝ) : expi (t+s) = expi t * expi s := by
  simp [expi, add_mul, Complex.exp_add]

private theorem expi_split (t : ℝ) :
    expi t = cos (t+0) • expi (-0) + cos (t+π/2) • expi (-(π/2)) := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, expi,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
    simp [Real.cos_add_pi_div_two]

private theorem complexify (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ (n : ℕ) (j : V →L[ℝ] Fin n → ℂ) (r : (Fin n → ℂ) →L[ℝ] V),
    ∀ (z : ℂ) v, r (z • j v) = z.re • v := by
  let e := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let j := ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  let p : ((Fin _ → ℂ) →L[ℝ] Fin (Module.finrank ℝ V) → ℝ) :=
    ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
  refine ⟨_, j, e.symm.toContinuousLinearMap.comp p, fun z v => ?_⟩
  change e.symm (p (z • j v)) = _
  apply e.injective
  rw [e.apply_symm_apply, map_smul e]
  funext i
  change (z * (e v i : ℂ)).re = z.re * e v i
  simp

/-- Modulated real form of Fourier inversion. We can include an arbitrary cosine on
the left by shifting both cosines on the right. Indeed, in the complex version, modulate
inversion by exp(i a), so the exponential phase on the right is shifted by a, and then
take the real part. Here we write everything in terms of cosine moments, which is how we
measure classical wavefront. -/
theorem inversion_cos (h : ContDiff ℝ (Fintype.card ι + 1 : ℕ) u) (hc : HasCompactSupport u) :
    (∀ t, Continuous (cft u t) ∧ Integrable (cft u t)) ∧
    ∀ (a : ℝ) x, cos a • u x = ((2*π)^Fintype.card ι)⁻¹ •
      ((∫ ξ, cos (a + dot ξ x + 0) • cft u 0 ξ) +
       (∫ ξ, cos (a + dot ξ x + π/2) • cft u (π/2) ξ)) := by
  have := IsAxesVolume.haar E
  obtain ⟨n, j, r, e⟩ := complexify V
  let v := j ∘ u
  have d := j.contDiff.comp h
  have s : HasCompactSupport v := hc.comp_left (map_zero j)
  have i : Integrable v := d.continuous.integrable_of_hasCompactSupport s
  obtain ⟨c, k, inv⟩ := inversion d s
  have b (t) (w) : cos t • w = r (expi t • j w) := by
    rw [e, expi, Complex.exp_ofReal_mul_I_re]
  have key t ξ : cft u t ξ = r (expi (-t) • ft v ξ) := by
    unfold ft
    rw [← integral_smul, ← r.integral_comp_comm]
    swap
    · exact (integrable_wave i (-ξ)).smul (expi (-t))
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [smul_smul, show wave (-ξ) y = expi (-dot ξ y) by rw [wave, neg_dot, expi, mul_comm],
      ← expi_add, ← neg_add_rev]
    simpa only [Real.cos_neg, v, Function.comp_apply] using b (-(dot ξ y + t)) (u y)
  have f (t) : Continuous (cft u t) ∧ Integrable (cft u t) := by
    rw [funext (key t)]
    exact ⟨r.continuous.comp (c.const_smul (expi (-t))), r.integrable_comp (k.smul (expi (-t)))⟩
  refine ⟨f, fun a x => ?_⟩
  rw [← integral_add (integrable_reconstruction (f _).2 ..)
    (integrable_reconstruction (f _).2 ..), b]
  change r (_ • (j ∘ u) x) = _
  rw [inv, smul_comm (expi a), map_smul r]
  refine congrArg (_ • ·) ?_
  rw [← integral_smul, ← r.integral_comp_comm]
  · refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [key, key, ← map_smul r, ← map_smul r, ← map_add,
      smul_smul, show wave ξ x = expi (dot ξ x) by rw [wave, expi, mul_comm],
      ← expi_add, expi_split (a + dot ξ x), add_smul, smul_assoc, smul_assoc]
  · conv => arg 1; ext ξ; rw [wave_comm]
    exact (integrable_wave k x).smul (expi a)

theorem inversion_zero (h : ContDiff ℝ (Fintype.card ι + 1 : ℕ) u) (hc : HasCompactSupport u) :
    u 0 = ((2*π)^Fintype.card ι)⁻¹ • ∫ ξ, cft u 0 ξ := by
  simpa using (inversion_cos h hc).2 0 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Axes
