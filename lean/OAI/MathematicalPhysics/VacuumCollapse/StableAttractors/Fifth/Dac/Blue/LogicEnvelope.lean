module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicMessage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Absolutely convergent scalar integrals

For both the thin signal calculation and the axial blur. In ray coordinate t
use a quadratic weight; integrals satisfy Echo (power comparison) when
these weighted densities do pointwise, and likewise for ordinary comparison
(the perfect-focus case of Fades).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped Dominance EvRW

open Scale
open Ep (K)
open MeasureTheory Filter
open scoped Topology

/-! ## 1D absolute estimates -/

def wt (t : ℝ) := 1 + t^2
theorem wt_pos (t : ℝ) : 0 < wt t := by unfold wt; positivity

namespace Wt

def mass : ℝ := ∫ t : ℝ, (wt t)⁻¹
theorem int_inv : Integrable (fun t : ℝ => (wt t)⁻¹) := integrable_inv_one_add_sq

section
variable {f : ℝ → ℂ} {b : ℝ}

theorem peel (h : ∀ t, ‖wt t • f t‖ ≤ b) (t : ℝ) :
    ‖f t‖ ≤ b * (wt t)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀' (wt_pos t)]
  simpa only [norm_smul, Real.norm_of_nonneg (wt_pos t).le] using h t

theorem int (hc : Continuous f) (h : ∀ t, ‖wt t • f t‖ ≤ b) : Integrable f :=
  (int_inv.const_mul b).mono' hc.aestronglyMeasurable (.of_forall (peel h))

theorem bound (h : ∀ t, ‖wt t • f t‖ ≤ b) :
    ‖∫ t, f t‖ ≤ b * mass := by
  rw [mass, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (int_inv.const_mul b) (.of_forall (peel h))

end

variable {a : ℝ} {f : ℋ (ℝ → ℂ)}

theorem ev_int (hc : Ev (Continuous f)) (h : ∀ t : ℋ ℝ, K.Bd a (wt t • f t)) :
    Ev (Integrable f) := by
  have hb : Ev (∀ t, ‖wt t • f t‖ ≤ K.val ^ (a+1)) :=
    Ev.forall_iff.mpr fun t => h t (a+1) (lt_add_one _)
  evt [hc, hb]
  exact int hc hb

theorem positive : Ev (∀ t, 0 < (wt t)⁻¹) :=
  .all (fun t => inv_pos.mpr (wt_pos t))

theorem bd (h : ∀ t : ℋ ℝ, K.Bd a (wt t • f t)) :
    K.Bd a (∫ t, f t) := by
  rw [← zero_add a]
  refine bd_integral_density positive (.all int_inv) (K.const_bd _) ?_
  simpa only [inv_inv] using h

theorem exists_eps {ε : ℝ} (he : 0 < ε) : ∃ d : ℝ, 0 < d ∧ d * mass < ε := by
  refine ⟨ε / (|mass|+1), by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left ((le_abs_self mass).trans_lt (lt_add_one _)) he

theorem cv (h : ∀ t : ℋ ℝ, Cv (wt t • f t) 0) :
    Cv (∫ t, f t) 0 := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hd'⟩ := Wt.exists_eps he
  have hw : Ev (∀ t, ‖wt t • f t‖ ≤ δ) :=
    Ev.forall_iff.mpr fun t => (h t).norm.eventually (ge_mem_nhds (by simpa using hd))
  change Ev (dist _ _ < ε)
  evt [hw]
  rw [dist_zero_right]
  exact (bound hw).trans_lt hd'

theorem ev_sub {g : ℋ (ℝ → ℂ)}
    (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    (h : ∀ t : ℋ ℝ, K.Bd 0 (wt t • f t) ∧ K.Bd 0 (wt t • g t)) :
    Ev ((∫ t, f t) - ∫ t, g t = ∫ t, f t - g t) := by
  evt [ev_int hf (fun t => (h t).1), ev_int hg (fun t => (h t).2)] with i j
  exact (integral_sub i j).symm

end Wt

variable {t : ℋ ℝ}

theorem wt_bd (h : K.Bd 0 t) : K.Bd 0 (wt t) := by
  unfold wt
  simp only [sq]
  exact (K.const_bd 1).add ((h.mul h).mono (zero_add _).le)

theorem wt_cv {v : ℝ} (h : Cv t v) : Cv (wt t) (wt v) :=
  h.post (show Continuous wt by unfold wt; fun_prop).continuousAt

theorem bd_fin {F : Type*} [Norm F] {x : ℋ F} (h : ordinary.Dom x 1) : K.Bd 0 x :=
  of_dom_bd h.of_ordinary (K.const_bd _)

def bell (t : ℝ) := Real.exp (-Real.pi * t^2)

theorem bell_int : Integrable bell := integrable_exp_neg_mul_sq Real.pi_pos
theorem bell_pos (t : ℝ) : 0 < bell t := Real.exp_pos _
theorem bell_mass : (∫ t, bell t) = 1 := by
  unfold bell
  rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]

@[fun_prop]
theorem bell_cont : Continuous bell := by unfold bell; fun_prop

private theorem bell_decay (h : ¬ ordinary.Dom t 1) : Cv (wt t * bell t) 0 := by
  have he : Ev ((Real.pi * t^2)^2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (Real.pi * t^2)) :=
    .all (Real.pow_div_factorial_le_exp _ (by positivity) 2)
  simp only [wt, bell, neg_mul, Real.exp_neg]
  rw [cv_zero_iff]
  dominance only [h, he, Real.pi_pos,
    show (0 : ℝ) < Nat.factorial 2 by positivity]

theorem bell_far (h : ¬ ordinary.Dom t 1) : Cv (wt t • (bell t : ℂ)) 0 := by
  simpa only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_zero]
    using (bell_decay h).ofReal

theorem integral_affine (f : ℝ → ℂ) (a b : ℝ) (ha : a ≠ 0) :
    (∫ t : ℝ, f t) = ∫ t : ℝ, |a| • f (a*t+b) := by
  rw [integral_smul]
  have h := Measure.integral_comp_mul_left (fun t => f (t+b)) a
  rw [h, integral_add_right_eq_self, abs_inv, smul_smul,
    mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_smul]

/-! ## Putting a weight on a leg -/

section
variable {n : ℕ} {x : ℋ (X n)} {a : ℋ ℝ}

/-- If a rapid term is negligible, it stays negligible after
multiplication by a quadratic coordinate weight (even on
super-polynomial arguments). -/
theorem wt_negl {d p : ℝ} {f : ℋ (X n → ℂ)}
    (hf : K.Rapid d p f) (hx : K.Negl (f x))
    (ha : K.Modt a) (i : Fin n) (he : Ev (t = a * x i)) :
    K.Negl (wt t • f x) := by
  -- Interpolate values with fourth moment.
  have hi : Ev (‖x i‖ ≤ ‖x‖) := .all (norm_le_pi_norm _ _)
  have hg := decayView_bd.mp (hf.decay 4).bd x
  unfold wt
  dominance only [hi, hg, hx, ha, he]

theorem rapid_cont {d p : ℝ} {f : ℋ (X n → ℂ)} (hf : K.Rapid d p f) :
    Ev (Continuous f) := by
  simp only [continuous_iff_continuousAt, Ev.forall_iff]
  intro x
  have h := ((hf.mono (le_max_left d 0) le_rfl).band.sym
    (le_max_right _ _) x trivial).uc
  evt [h 0 le_top] with hc
  exact hc.continuousAt

end

/-! ## Comparisons -/

/-- Integrals of converging pairs differ infinitesimally. -/
theorem Wt.close {f g : ℋ (ℝ → ℂ)}
    (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    (h : ∀ t : ℋ ℝ, Fades True (wt t • f t) (wt t • g t)) :
    Cv ((∫ t, f t) - ∫ t, g t) 0 := by
  have hbd (t : ℋ ℝ) : K.Bd 0 (wt t • f t) ∧ K.Bd 0 (wt t • g t) := by
    obtain ⟨_, a, b⟩ := (h t).focus trivial
    exact ⟨bd_fin a.dom, bd_fin b.dom⟩
  evrw [Wt.ev_sub hf hg hbd]
  apply Wt.cv
  intro t
  obtain ⟨_, a, b⟩ := (h t).focus trivial
  simpa only [smul_sub, sub_self] using a.sub b

variable [Epoch]

theorem Echo.smul {a b : ℋ ℂ} (h : Echo a b) (ht : K.Bd 0 t) :
    Echo (t • a) (t • b) := by
  constructor
  · simpa only [zero_add] using ht.smul h.bd
  · simpa only [zero_add, smul_sub] using ht.smul h.err

/-- Integral Echo via pointwise weighted Echo. -/
theorem Echo.integral {f g : ℋ (ℝ → ℂ)}
    (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    (h : ∀ t : ℋ ℝ, Echo (wt t • f t) (wt t • g t)) :
    Echo (∫ t, f t) (∫ t, g t) := by
  refine ⟨Wt.bd (fun t => (h t).bd), ?_⟩
  evrw [Wt.ev_sub hf hg (fun t => ⟨(h t).bd, (h t).right⟩)]
  apply Wt.bd
  intro t
  simp only [smul_sub]
  exact (h t).err

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
