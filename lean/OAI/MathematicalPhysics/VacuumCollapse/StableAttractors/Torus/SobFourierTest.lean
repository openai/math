module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Fourier series and smoothness

* Coordinate differentiation on coefficients: differentiate the formula
  for a translate.
* Quantitative decay/regularity: Cⁿ implies pointwise decay to order n;
  ℓ¹ after n powers of frequency implies Cⁿ (differentiate the series).
* Smooth periodic test functions: their Fourier coefficients are exactly
  the rapidly decreasing sequences; synthesis gives the inverse.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

variable {d : ℕ} {u : D d} {f g : X d → ℂ}

theorem pds_atom (u : D d) (w : List (Fin d)) (k : Z d) (x : X d) :
    pds w (fun y => wave (lat k) y * u k) x = wave (lat k) x * dps w u k := /-impl-/ by
  rw [pds_wave_mul, pdsSymbol_lat, ← dps_apply]

theorem fc_pds (pf : Per f) (w : List (Fin d)) (hf : ContDiff ℝ w.length f) :
    fc (pds w f) = dps w (fc f) := /-impl-/ by
  funext k
  have h := pds_fc_shift (p := 0) w (fun x => x) contDiff_id (fun _ => hf.contDiffAt) k
  simpa only [fc_translate pf, transD, pds_atom, wave_zero, one_mul, add_zero] using h.symm

theorem fc_pd (pf : Per f) (hf : ContDiff ℝ 1 f) (i : Fin d) :
    fc (pd i f) = dp i (fc f) := /-impl-/
  fc_pds pf [i] (by simpa)

theorem fcr_pd_probe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X d → E} (hp : Per f) (hc : ContDiff ℝ 1 f) (i : Fin d) (L : E →L[ℝ] ℝ) :
    fcr (fun x => L (pd i f x)) = dp i (fcr (fun x => L (f x))) := /-impl-/ by
  let M := Complex.ofRealCLM.comp L
  change fc (fun x => M (pd i f x)) = dp i (fc (fun x => M (f x)))
  rw [← fc_pd (hp.comp M) (M.contDiff.comp hc)]
  exact congrArg fc (funext fun x => (pd_clm i M (hc.differentiable (by simp) x)).symm)

theorem fcr_pd_real {f : X d → ℝ} (hp : Per f) (hc : ContDiff ℝ 1 f) (i : Fin d) :
    fcr (pd i f) = dp i (fcr f) := /-impl-/
  fcr_pd_probe hp hc i (.id ℝ ℝ)

/-- Integration by parts via the zero mode. -/
theorem Per.integral_pd {f : X d → ℝ} (hp : Per f) (hf : ContDiff ℝ 1 f) (i : Fin d) :
    ∫ x, StableAttractors.pd i f x ∂μ d = 0 := /-impl-/ by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_zero, ← fc_apply_zero]
  change fcr (StableAttractors.pd i f) 0 = 0
  rw [fcr_pd_real hp hf]
  simp [dp]

theorem fcr_slice_probe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X (d+1) → E} {t : ℝ} (hp : Per (fun x => f (X.cons t x)))
    (hc : ∀ x, CAt 1 f (X.cons t x)) (i : Fin d) (L : E →L[ℝ] ℝ) :
    fcr (fun x => L (pd i.succ f (X.cons t x))) =
      dp i (fcr (fun x => L (f (X.cons t x)))) := /-impl-/ by
  rw [← fcr_pd_probe hp (contDiff_iff_contDiffAt.mpr fun x => (hc x).slice)]
  exact congrArg fcr (funext fun x => congrArg L (pd_slice i (hc x).diff1).symm)

theorem norm_fc_le_deriv (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X d → ℂ} {r : ℝ}, Per f → ContDiff ℝ n f →
      (∀ w : List (Fin d), w.length ≤ n → ∫ x, ‖pds w f x‖ ∂μ d ≤ r) →
      ∀ k, ‖fc f k‖ ≤ C * r * wt k ^ (-(n : ℝ)) := /-impl-/ by
  refine ⟨(4*(d+1 : ℝ))^n, by positivity, fun {f r} pf hf hb k => ?_⟩
  rw [Real.rpow_neg (wt_nonneg _), Real.rpow_natCast]
  refine decay_of_pdsSymbol (lat k) n (fun w hw => ?_)
  rw [pdsSymbol_lat, ← dps_apply, ← fc_pds pf w (hf.of_le (by exact_mod_cast hw))]
  exact (norm_fc_le ..).trans (hb w hw)

theorem norm_fc_le_cBd (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X d → ℂ} {r : ℝ}, Per f → CBd n f r →
      ∀ k, ‖fc f k‖ ≤ C * r * wt k ^ (-(n : ℝ)) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := norm_fc_le_deriv d n
  refine ⟨C, hC, fun pf hb => h pf hb.reg (fun w hw => ?_)⟩
  exact (mass_μ (CBd.continuous_pds hb.reg hw).aestronglyMeasurable
    (fun x _ => hb.bound w hw x)).bound

-- begin internal

private lemma syn_reg {n : ℕ} {r : ℝ} (hu : SumBd (fun k => wt k ^ n * ‖u k‖) r) :
    CBd n (syn u) r ∧ ∀ w : List (Fin d), w.length ≤ n → pds w (syn u) = syn (dps w u) := by
  have hb (w : List (Fin d)) (hw : w.length ≤ n) (k : Z d) (x : X d) :
      ‖pds w (fun y => wave (lat k) y * u k) x‖ ≤ wt k ^ n * ‖u k‖ := by
    rw [pds_atom, norm_mul, norm_wave, one_mul]
    exact (norm_dps_le ..).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_wt k) hw) (norm_nonneg _))
  have hj (x : X d) : SumJet n (fun y k => wave (lat k) y * u k) x :=
    sumJet_dominated univ_mem (fun _ _ _ => ((contDiff_wave_right _).mul
      contDiff_const).contDiffAt) (fun w hw => ⟨_, hu.summable, fun k y _ =>
        hb w (by exact_mod_cast hw) k y⟩)
  unfold syn
  refine ⟨⟨contDiff_iff_contDiffAt.mpr ?_, ?_⟩, ?_⟩
  · intro x; simpa [CAt] using (hj x).reg
  · intro w hw x
    rw [(hj x).pds w (by exact_mod_cast hw)]
    exact (hu.mono (fun k => (hb w hw k x).trans (le_abs_self _))).le
  · intro w hw; funext x
    rw [(hj x).pds w (by exact_mod_cast hw)]
    simp [pds_atom]

-- end internal

theorem cBd_syn {n : ℕ} {r : ℝ} (hu : SumBd (fun k => wt k ^ n * ‖u k‖) r) :
    CBd n (syn u) r := /-impl-/
  (syn_reg hu).1

theorem pds_syn (w : List (Fin d)) (hu : Summable fun k => wt k ^ w.length * ‖u k‖) :
    pds w (syn u) = syn (dps w u) := /-impl-/
  (syn_reg (.of_abs hu.norm)).2 w le_rfl

theorem pd_syn (hu : Summable fun k => wt k * ‖u k‖) (i : Fin d) :
    pd i (syn u) = syn (dp i u) := /-impl-/
  pds_syn [i] (by simpa)

namespace Test

theorem per (hf : Test f) : Per f := /-impl-/
  hf.1

theorem reg (hf : Test f) : ContDiff ℝ ∞ f := /-impl-/
  hf.2

theorem reg_nat (hf : Test f) (n : ℕ) : ContDiff ℝ n f := /-impl-/
  contDiff_infty.mp hf.reg n

theorem continuous (hf : Test f) : Continuous f := /-impl-/
  hf.reg.continuous

theorem integrable (hf : Test f) : Integrable f (μ d) := /-impl-/
  integrable_μ hf.continuous

theorem const (z : ℂ) : Test (fun _ : X d => z) := /-impl-/
  ⟨fun _ _ => rfl, contDiff_const⟩

theorem zero : Test (0 : X d → ℂ) := /-impl-/
  const _

theorem add (hf : Test f) (hg : Test g) : Test (fun x => f x + g x) := /-impl-/
  ⟨hf.per.add hg.per, hf.reg.add hg.reg⟩

theorem neg (hf : Test f) : Test (fun x => -f x) := /-impl-/
  ⟨hf.per.neg, hf.reg.neg⟩

theorem sub (hf : Test f) (hg : Test g) : Test (fun x => f x - g x) := /-impl-/
  ⟨hf.per.sub hg.per, hf.reg.sub hg.reg⟩

theorem mul (hf : Test f) (hg : Test g) : Test (fun x => f x * g x) := /-impl-/
  ⟨hf.per.mul hg.per, hf.reg.mul hg.reg⟩

theorem conjugate (hf : Test f) : Test (fun x => conj (f x)) := /-impl-/
  ⟨hf.per.comp _, Complex.conjCLE.contDiff.comp hf.reg⟩

theorem sum {ι : Type*} (t : Finset ι) {f : ι → X d → ℂ} (hf : ∀ i ∈ t, Test (f i)) :
    Test (fun x => ∑ i ∈ t, f i x) := /-impl-/ by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction f Test (fun _ _ => add) zero hf

theorem translate (hf : Test f) (a : X d) : Test (fun x => f (x+a)) := /-impl-/
  ⟨hf.per.translate a, hf.reg.comp (contDiff_id.add contDiff_const)⟩

theorem reflect (hf : Test f) : Test (fun x => f (-x)) := /-impl-/
  ⟨hf.per.reflect, hf.reg.comp contDiff_id.neg⟩

theorem ofReal {f : X d → ℝ} (pf : Per f) (hf : ContDiff ℝ ∞ f) :
    Test (fun x => (f x : ℂ)) := /-impl-/
  ⟨pf.comp _, Complex.ofRealCLM.contDiff.comp hf⟩

theorem pds (hf : Test f) (w : List (Fin d)) : Test (pds w f) := /-impl-/ by
  exact ⟨hf.per.pds w, contDiff_iff_contDiffAt.mpr fun _ =>
    CAt.pds (k := ⊤) hf.reg.contDiffAt w le_top⟩

theorem pd (hf : Test f) (i : Fin d) : Test (pd i f) := /-impl-/
  hf.pds [i]

theorem fast (hf : Test f) : Fast (fc f) := /-impl-/ by
  refine Fast.of_nat (fun n => ?_)
  obtain ⟨_, hb⟩ := hf.per.cBd (hf.reg_nat n)
  obtain ⟨_, hc, h⟩ := norm_fc_le_cBd d n
  exact ⟨_, mul_nonneg hc.le hb.nonneg, h hf.per hb⟩

theorem syn_fc (hf : Test f) : syn (fc f) = f := /-impl-/
  Torus.syn_fc hf.per hf.continuous hf.fast.summable

theorem fc_pds (hf : Test f) (w : List (Fin d)) :
    fc (StableAttractors.pds w f) = dps w (fc f) := /-impl-/
  Torus.fc_pds hf.per w (hf.reg_nat _)

theorem fc_pd (hf : Test f) (i : Fin d) : fc (StableAttractors.pd i f) = dp i (fc f) := /-impl-/
  hf.fc_pds [i]

end Test

theorem Fast.test (hu : Fast u) : Test (syn u) := /-impl-/ by
  refine ⟨per_syn u, contDiff_infty.mpr (fun n => ?_)⟩
  have hs : Summable fun k => wt k ^ n * ‖u k‖ := by simpa using hu.summable_wt n
  exact (cBd_syn (.of_abs hs.norm)).reg

theorem Fast.fc_syn (hu : Fast u) : fc (syn u) = u := /-impl-/
  Torus.fc_syn hu.summable

theorem Fast.pds_syn (hu : Fast u) (w : List (Fin d)) :
    pds w (syn u) = syn (dps w u) := /-impl-/
  Torus.pds_syn w (by simpa using hu.summable_wt w.length)

theorem Fast.pd_syn (hu : Fast u) (i : Fin d) : pd i (syn u) = syn (dp i u) := /-impl-/
  hu.pds_syn [i]

theorem pair_fc_test (hf : Integrable f (μ d)) (hg : Test g) :
    pair (fc f) (fc g) = ∫ x, f x * g x ∂μ d := /-impl-/ by
  rw [pair_fc hf hg.fast.summable, hg.syn_fc]

theorem fc_mul_test (hf : Integrable f (μ d)) (hg : Test g) :
    fc (fun x => f x * g x) = mulD (fc f) (fc g) := /-impl-/ by
  rw [← fc_mul_syn hf hg.fast.summable, hg.syn_fc]

theorem pair_mulD_test (hu : Slow u) (hf : Test f) (hg : Test g) :
    pair (mulD u (fc f)) (fc g) = pair u (fc (fun x => f x * g x)) := /-impl-/ by
  rw [fc_mul_test hf.integrable hg, pair_mulD (hu.compat₃ hf.fast hg.fast)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
