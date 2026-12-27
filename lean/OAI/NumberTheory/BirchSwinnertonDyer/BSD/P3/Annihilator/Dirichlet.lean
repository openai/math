module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Gamma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.RecoveryFactor.Special
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Dedekind


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator

open P1 Common Complex Filter NumberField MeasureTheory
open scoped Real ComplexOrder

def coeff (u : ℝ) (z : ℂ) : ℂ :=
  exp (-(z + 1/2) * u)

lemma norm_coeff (u z) : ‖coeff u z‖ = Real.exp (-(z.re + 1/2) * u) := by
  simp [coeff, norm_exp]

variable {ι : Type*}

/-- Right-hand expansion of a transform `D`. -/
def Expansion (u : ι → ℝ) (G D : ℂ → ℂ) : Prop :=
  ∀ (z : ℂ), 1/2 < z.re →
    ∃ v, HasSum (fun n ↦ coeff (u n) z) v ∧ D z = G z * v

variable {u : ι → ℝ} {G D : ℂ → ℂ}
namespace Expansion

variable {m : ℕ} {P : Polynomial ℝ}

lemma rapid (h : Expansion u G D) (hG : HasBrom m G P) (σ : ℝ) (hs : 1 < σ) :
    RapidOn D {z | z.re = σ} := by
  refine (hG.rapid σ (zero_lt_one.trans hs)).mono
    (tsum_nonneg (L := .unconditional _) (fun n ↦ norm_nonneg (coeff (u n) σ))) ?_
  rintro z (rfl : z.re = σ)
  obtain ⟨v,hv,he⟩ := h z (by linarith)
  rw [he, norm_mul, mul_comm]
  gcongr
  rw [← hv.tsum_eq]
  apply le_trans (norm_tsum_le_tsum_norm hv.summable.norm)
  simp [norm_coeff]

lemma invert (h : Expansion u G D)
    (hG : HasBrom m G P) (hD : Rapid D) (t : ℝ) :
    HasSum (fun n ↦ ((Real.exp (-u n/2) * ker m P (t + u n) : ℝ) : ℂ)) (brom D 0 t) := by
  have : Countable ι := by
    obtain ⟨_,hv,_⟩ := h 1 (by norm_num)
    have s := hv.summable.countable_support
    unfold coeff at s
    rw [Function.support_eq_univ (fun _ => exp_ne_zero _), Set.countable_univ_iff] at s
    exact s
  let σ : ℝ := 1
  have hs : 0 < σ := by norm_num [σ]
  let g (t y : ℝ) := exp (-vert σ y * t) * G (vert σ y)
  have ig (t) : Integrable (g t) := integrable_exp (hG.integrable hs) t
  let F (n : ι) y := g t y * coeff (u n) (vert σ y)
  have hF n y : F n y = exp (-(u n:ℂ)/2) * g (t + u n) y := by
    unfold F coeff g
    rw [ofReal_add]
    rw [mul_right_comm, ← exp_add, ← mul_assoc, ← exp_add]
    ring_nf
  have iF (n) : Integrable (F n) := by
    rw [funext (hF n)]
    exact (ig _).const_mul _
  have sF : Summable (fun n ↦ ∫ y, ‖F n y‖) := by
    obtain ⟨_, hv, _⟩ := h σ (by norm_num [σ])
    apply (hv.summable.norm.mul_left (∫ y, ‖g t y‖)).congr
    intro n
    rw [← integral_mul_const]
    simp [F, norm_coeff]
  have val (y) : exp (-vert σ y * t) * D (vert σ y) = ∑' n, F n y := by
    obtain ⟨_, hv, he⟩ := h (vert σ y) (by norm_num [σ])
    rw [he, ← hv.tsum_eq, ← mul_assoc, ← tsum_mul_left]
  rw [hD.shift 0 σ, brom]
  simp_rw [val]
  apply ((hasSum_integral_of_summable_integral_norm iF sF).div_const _).congr_fun
  intro n
  simp_rw [hF]
  rw [integral_const_mul, mul_div_assoc]
  push_cast
  rw [← hG.eqn σ hs]
  rfl

end Expansion

open RecoveryFactor

variable (K : Type) [Field K] [NumberField K]

def signal (t : ℝ) := (brom (transform K) 0 t).re

private def m := halfDegree K - 1

private abbrev Index := {J : Ideal (𝓞 K) // 0 < J.absNorm}

private def step (J : Index K) : ℝ :=
  logPitch K + Real.log J.val.absNorm

private lemma step_lb (J : Index K) : logPitch K ≤ step K J :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast J.prop))

variable [IsTotallyComplex K]

private lemma expansion :
    Expansion (step K) (pulse (m K)) (transform K) := by
  intro z hz
  have hs : 1 < (z+1/2).re := by norm_num; linarith
  rw [right K hz, pulse, show m K + 1 = halfDegree K from Nat.sub_add_cancel (halfDegree_pos K)]
  refine ⟨_, ?_, rfl⟩
  have h : HasSum (fun J : Index K => (J.val.absNorm:ℂ)^(-(z+1/2))) (dedekindZeta K (z+1/2)) := by
    apply (Subtype.val_injective.hasSum_iff _).mpr (dedekind_hasSum K hs)
    intro J hJ
    have hz : J.absNorm = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hJ ⟨⟨_,h⟩,rfl⟩)
    have : z+1/2 ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    rw [hz, Nat.cast_zero, zero_cpow (neg_ne_zero.mpr this)]
  apply (h.mul_left _).congr_fun
  intro J
  rw [coeff, step, ofReal_add, ofReal_log (by positivity), ofReal_natCast,
    mul_add, exp_add, cpow_def_of_ne_zero (by exact_mod_cast J.prop.ne'),
    mul_comm (log _)]

private lemma rapid : Rapid (transform K) :=
  Rapid.of_FE (diff K) (RecoveryFactor.even K) ((expansion K).rapid (pulse_brom _)) (growth' K)

private lemma sum (t : ℝ) :
    HasSum (fun J ↦ Real.exp (-step K J / 2) *
      ker (m K) (echo (m K)) (t + step K J)) (signal K t) ∧
      brom (transform K) 0 t = signal K t := by
  have h := (expansion K).invert (pulse_brom _) (rapid K) t
  have h' := reCLM.hasSum h
  simp only [reCLM_apply, ofReal_re] at h'
  exact ⟨h', h.unique (ofRealCLM.hasSum h')⟩

lemma signal_transform (z : ℂ) : laplace (fun t => signal K t) z = transform K z := by
  rw [← show brom (transform K) 0 = (fun t => (signal K t : ℂ)) from
      funext (fun t => (sum K t).2), (rapid K).transform]

lemma signal_decay (a : ℝ) : HasDecay a (fun _ : Unit ↦ signal K) :=
  ((rapid K).decay a).re

omit [IsTotallyComplex K] in
lemma signal_even : Function.Even (signal K) :=
  fun t => congrArg re (Rapid.even (RecoveryFactor.even K) t)

lemma signal_positive : 0 < ∫ t, Real.exp (-(1/2)*t) * signal K t := by
  suffices (0:ℂ) < ↑(∫ t, Real.exp (-(1/2)*t) * signal K t) from by exact_mod_cast this
  rw [← integral_complex_ofReal]
  push_cast
  change 0 < laplace (fun t ↦ signal K t) (-(1/2))
  rw [signal_transform, RecoveryFactor.even]
  exact positive K

lemma signal_kill [IsGalois ℚ K] (r : Irr Gal(K/ℚ)) (y : ℝ) (h : 0 < mult r y) :
    laplace (fun t ↦ signal K t) (I*y) = 0 := by
  rw [signal_transform]
  exact apply_eq_zero_of_analyticOrderAt_ne_zero
    (lt_of_lt_of_le (by exact_mod_cast h) (multiplicity K r y)).ne'

private lemma lt (t : ℝ)
    (h : ∀ x, |t| + logPitch K ≤ x → ker (m K) (echo (m K)) x < 0) : signal K t < 0 := by
  rw [show signal K t = signal K |t| by
    rw [abs_eq_max_neg]
    cases max_choice t (-t) <;> simp [*, signal_even K t]]
  have hn (J : Index K) := mul_neg_of_pos_of_neg (Real.exp_pos (-step K J / 2))
    (h _ (add_le_add_right (step_lb K J) |t|))
  exact hasSum_lt (fun J => (hn J).le) (hn ⟨1, by simp⟩) (sum K _).1 hasSum_zero

lemma signal_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ t, B ≤ |t| → signal K t < 0 := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (ker_echo_tail (m K))
  exact ⟨max 1 (x-logPitch K), by positivity, fun t ht =>
    lt K t fun _ e => hx _ ((sub_le_iff_le_add.mp ((le_max_right ..).trans ht)).trans e)⟩

lemma signal_sharp (h : Module.finrank ℚ K = 2) (hd : |discr K| = 3)
    (t : ℝ) (ht : 0.54 ≤ |t|) : signal K t < 0 := by
  have h₁ : halfDegree K = 1 := by simp [halfDegree, h]
  have e : logPitch K = Real.log (2*π) - Real.log 3/2 := by
    simp [logPitch, h₁, show |(discr K : ℝ)| = 3 by exact_mod_cast hd]
  have bound : 6 < Real.exp (0.54 + logPitch K) := by
    rw [e, ← Real.log_sqrt (by norm_num), ← add_sub_assoc, Real.exp_sub, Real.exp_add,
      Real.exp_log (by positivity), Real.exp_log (by positivity), lt_div_iff₀ (by positivity)]
    have exp := Real.sum_le_exp_of_nonneg (x := 0.54) (by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at exp
    have sq : Real.sqrt 3 ≤ 1.733 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith [Real.pi_gt_d2]
  refine lt K t fun x hx => ?_
  rw [show m K = 0 by simp [m,h₁]]
  exact ker_echo_sharp (bound.le.trans (Real.exp_le_exp.mpr ((add_le_add_left ht _).trans hx)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator
