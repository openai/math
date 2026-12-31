module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Lift
public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.CIWidth
public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
import OAI.Analysis.AsymptoticField.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.Analysis.AsymptoticField.HolomorphicStrips
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Compact


open OAI.Analysis.AsymptoticField.FourierTransform
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

namespace Saw

variable {z : 𝓒} {l r ξ : 𝓡}

/-- $\exp(i z ξ)$; used only where $\exp(-\mathrm{Im}(z) ξ)$ exists. -/
def phase (z : 𝓒) (ξ : 𝓡) : 𝓒 :=
  wave (cre z * ξ) * cexp (-cim z * ξ)

lemma phase_real (x ξ : 𝓡) : phase x ξ = wave (x * ξ) := by
  rw [phase, cim_ofReal, cre_ofReal, neg_zero, zero_mul, cexp_zero, map_one, mul_one]

lemma norm_phase : ‖phase z ξ‖ = ‖cexp (-cim z * ξ)‖ := by
  simp [phase, norm_mul]

lemma phase_small (h : -cim z * ξ ≤ 1) : ‖phase z ξ‖ ≤ 1 := by
  rw [norm_phase]
  refine (norm_cexp_mono ExpOK.one h).trans ?_
  rw [show (1 : 𝓡) = _ from fixed_one.symm, cexp_fixed]
  exact norm_fixed_le _

lemma ni_phase (h : ∀ ξ ∈ uIcc l r, ExpOK (-cim z * ξ)) :
    NearlyInternalOn (phase z) (uIcc l r) :=
  ((NearlyInternalOn.const _).mul .id).wave.mul (((NearlyInternalOn.const _).mul .id).cexp h).ofReal

lemma hol_phase {D} (h : ∀ z ∈ D, ExpOK (-cim z * ξ)) :
    Hol (fun z => phase z ξ) D := by
  have e : (fun z => phase z ξ) = ArcProof.mode (-ξ) 0 := funext fun z => by
    rw [phase, ArcProof.mode, neg_neg, mul_comm ξ, sub_zero, neg_mul, neg_mul, mul_comm ξ,
      mul_comm]
  rw [e]
  exact ArcProof.hol_mode _ _ (fun z hz => by
    rw [sub_zero, neg_mul, mul_comm ξ, ← neg_mul]; exact h z hz)

lemma deriv_phase (h : ExpOK (-cim z * ξ)) :
    HasRegularDerivAlongAt ξ 1 (phase z) (cI * z * phase z ξ) := by
  refine (((HasRegularDerivAlongAt.const _).mul HasRegularDerivAlongAt.id).wave.mul
    (((HasRegularDerivAlongAt.const _).mul
    HasRegularDerivAlongAt.id).cexp h).ofReal).of_eq ?_
  unfold phase
  conv_rhs => lhs; rhs; rw [← cre_add_cim z]
  simp only [zero_mul, mul_one, zero_add, neg_mul, map_mul, map_neg]
  linear_combination
    - ((cim z : 𝓒) * wave (cre z * ξ) * cexp (-(cim z * ξ))) * cI_mul_cI

lemma dirichlet (h : ∀ ξ ∈ uIcc l r, -cim z * ξ ≤ 1) :
    ‖z‖ * ‖intervalIntegral l r (phase z)‖ ≤ 1 := by
  have hok := fun ξ hξ => ExpOK.one.mono (h ξ hξ)
  have hn := ni_phase hok
  suffices ‖cI * z * intervalIntegral l r (phase z)‖ ≤ 1 by simpa [norm_mul]
  rw [← intervalIntegral_const_mul hn, intervalIntegral_eq_sub hn (fun _ hx =>
    (deriv_phase (hok _ hx)).hasDerivAt.hasDerivWithinAt), sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (phase_small (h r right_mem_uIcc)) (by rw [norm_neg]; exact phase_small (h l left_mem_uIcc)))

/-- Inverse Fourier transform from a hard frequency window, doubled
(we will only need positive frequencies). -/
def win (l r : 𝓡) (g : 𝓡 → 𝓒) (z : 𝓒) :=
  2 * FT.κ * intervalIntegral l r (fun ξ => phase z ξ * g ξ)

variable {g : 𝓡 → 𝓒} {D : Set 𝓒}

lemma hol_win (ho : IsOpen D) (h : ∀ z ∈ D, ∀ ξ ∈ uIcc l r, ExpOK (-cim z * ξ))
    (hg : Regular g) :
    Hol (win l r g) D := by
  refine (Hol.const (2 * FT.κ) D).mul (Hol.integrate
    ?_ (fun ξ hξ => (hol_phase (fun _ hz => h _ hz _ hξ)).mul (.const (g ξ) _) ho) ho) ho
  exact ((RegularOn.id.fst.cre.mul RegularOn.id.snd).wave.mul
    ((RegularOn.id.fst.cim.neg.mul RegularOn.id.snd).cexp (fun _ hp => h _ hp.1 _ hp.2)).ofReal).mul
      (hg.after RegularOn.id.snd)

lemma norm_win : ‖win l r g z‖ = ‖intervalIntegral l r (fun ξ => phase z ξ * g ξ)‖ := by
  rw [win, norm_mul, norm_mul, FT.norm_κ, mul_one, norm_ofNat_col, one_mul]

end Saw

namespace Saw

open Filter
open scoped Topology
variable {a b w u : 𝓡} {F : 𝓒 → 𝓒} {A : ℝ}

lemma exp_fixed {x : 𝓡} {r : ℝ} (hx : ExpOK x) (hr : 0 ≤ r) :
    ‖cexp (fixed r * x)‖ = ‖cexp x‖ ^ r := by
  rw [← norm_crpow]
  have h := represents_reprSeq x
  have h' := ((represents_fixed r).mul h).cexp (hx.fixed_mul hr)
  have h'' := (h.cexp hx).crpow_nonneg hr
  exact congrArg norm (h'.eq (h''.congr (holds_of_all fun i => by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm])))

/-- Horizontal boundary values. -/
def edge (F : 𝓒 → 𝓒) (x : 𝓡) := F x

lemma flat (x : 𝓡) : (x : 𝓒) ∈ strip w univ :=
  ⟨trivial, by simp⟩

/-- Undivided signal, analytic and supported horizontally in a short interval. -/
structure Lamp (w a b : 𝓡) (F : 𝓒 → 𝓒) (A : ℝ) : Prop where
  pos : 0 < w
  small : ‖w‖ < 1
  width : ‖b - a‖ ≤ 1
  fee : 0 ≤ A
  hol : Hol F (strip w univ)
  bound : ∀ z ∈ strip w univ, ‖F z‖ ≤ A
  off : ∀ z ∈ strip w univ, cre z ∉ Ioo a b → F z = 0

namespace Lamp
variable (h : Lamp w a b F A)
include h

lemma ni : NearlyInternal (edge F) :=
  h.hol.reg.ni.comp NearlyInternalOn.id.ofReal (fun _ _ => flat _)

lemma support_edge : Function.support (edge F) ⊆ Icc a b :=
  fun x hx => Ioo_subset_Icc_self (by_contra fun ho =>
    hx (h.off _ (flat x) (by rwa [cre_ofReal])))

lemma short : Short (edge F) (max ‖a‖ ‖b‖) := by
  intro x hx
  by_contra nz
  have e := h.support_edge nz
  apply hx.not_ge
  rcases le_total 0 x with hp | hm
  · exact (norm_mono hp e.2).trans (le_max_right ..)
  · exact le_max_of_le_left (by simpa using norm_mono (neg_nonneg.mpr hm) (neg_le_neg e.1))

lemma whole : Whole (edge F) := ⟨h.ni, _, h.short⟩

lemma formula (ξ) :
    cft (edge F) ξ = intervalIntegral a b (fun x => wave (-ξ * x) * edge F x) := by
  let g x := wave (-ξ * x) * edge F x
  have whole : Whole g := h.whole.mul_left (((NearlyInternalOn.const _).mul NearlyInternalOn.id).wave)
  exact whole.eq_intervalIntegral_of_support fun _ hx => h.support_edge (right_ne_zero_of_mul hx)

lemma bound_win {l r z} (hz : ∀ ξ ∈ uIcc l r, -cim z * ξ ≤ 1) :
    ‖win l r (cft (edge F)) z‖ ≤ A := by
  let f := edge F
  have hf : NearlyInternalOn f (uIcc a b) := h.ni.mono (subset_univ _)
  have hn := ni_phase (fun ξ hξ => ExpOK.one.mono (hz ξ hξ))
  have hj : NearlyInternalOn (fun p : 𝓡 × 𝓡 => phase z p.2 * (wave (-p.2 * p.1) * f p.1))
      (uIcc a b ×ˢ uIcc l r) :=
    hn.liftRight.mul ((NearlyInternalOn.id.snd.neg.mul NearlyInternalOn.id.fst).wave.mul hf.liftLeft)
  have e ξ : phase z ξ * cft (edge F) ξ =
      intervalIntegral a b (fun x => phase z ξ * (wave (-ξ * x) * f x)) := by
    rw [intervalIntegral_const_mul
      (((NearlyInternalOn.const _).mul NearlyInternalOn.id).wave.mul hf), h.formula]
  rw [norm_win, intervalIntegral_congr (fun ξ _ => e ξ), ← intervalIntegral_swap hj]
  -- The CI center estimate charges distance to center;
  -- pay for it by frequency cancellation (`dirichlet`).
  refine norm_intervalIntegral_le_of_center hj.intervalIntegral_const (cre z) (fun x hx => ?_)
  have h' : ∀ ξ ∈ uIcc l r, -cim (z - x) * ξ ≤ 1 := by
    rw [map_sub, cim_ofReal, sub_zero]; exact hz
  have e' ξ : phase z ξ * (wave (-ξ * x) * f x) = f x * phase (z - x) ξ := by
    unfold phase
    simp only [map_sub, cim_ofReal, sub_zero, cre_ofReal]
    rw [show (cre z - x) * ξ = cre z * ξ + -ξ * x by ring, wave_add]
    ring
  rw [intervalIntegral_congr (fun ξ _ => e' ξ), intervalIntegral_const_mul
    (ni_phase (fun ξ hξ => ExpOK.one.mono (h' ξ hξ))),
    norm_mul, mul_left_comm]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.bound _ (flat x))
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (dirichlet h')
  rw [norm_sub_rev]; simpa using norm_cre_le (z - x)

lemma shifted (hu : 0 < u) (he : brim w u)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ξ) (hξ : 0 ≤ ξ) :
    ‖cft (edge F) ξ‖ ≤ A * ‖cexp (-u * ξ)‖ ^ r := by
  let y := -(fixed r * u)
  have hy : y ≤ 0 := neg_nonpos.mpr
    (mul_nonneg (fixed_zero.symm.trans_lt (fixed_lt.mpr hr.1)).le hu.le)
  have mem s (hs : s ∈ uIcc y 0) x : zz x s ∈ strip w univ := by
    rw [uIcc_of_le hy] at hs
    refine ⟨trivial, fraction h.pos he hr ?_⟩
    rw [cim_zz, abs_of_nonpos hs.2]
    exact neg_le.mp hs.1
  have shift := ArcProof.shift_mode h.hol (open_strip _ isOpen_univ)
    (l := a) (r := b) (mul_le_mul_of_nonneg_left hy hξ)
    (fun s hs x _ => mem s hs x) (fun s hs => by
      rw [h.off _ (mem s hs a) (by simp), h.off _ (mem s hs b) (by simp),
        mul_zero, mul_zero])
  simp only [zz_zero, ← show ∀ x, edge F x = F x from fun _ => rfl] at shift
  rw [h.formula, shift, norm_mul, norm_algebraMap',
    show ξ * (y - 0) = fixed r * (-u * ξ) by unfold y; ring,
    exp_fixed (.of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hξ)) hr.1.le,
    mul_comm]
  have n := h.hol.reg.ni.comp (S := uIcc a b) (by unfold zz; fun_prop)
    (fun _ _ => mem _ left_mem_uIcc _)
  refine mul_le_mul_of_nonneg_right
    (norm_intervalIntegral_le_short (((NearlyInternalOn.const _).mul .id).wave.mul n) h.width ?_)
      (by positivity)
  intro x hx
  rw [norm_mul, norm_wave, one_mul]
  exact h.bound _ (mem _ left_mem_uIcc x)

/-- Take the limit of the norm bounds for all standard fractions.
Even if `u` exceeds `w` by a relative infinitesimal, the bound is
still valid. -/
lemma sharp (hu : 0 < u) (he : brim w u) (ξ) (hξ : 0 ≤ ξ) :
    ‖cft (edge F) ξ‖ ≤ A * ‖cexp (-u * ξ)‖ := by
  have i : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [← Real.rpow_one ‖cexp _‖]
  exact ge_of_tendsto ((tendsto_const_nhds.rpow i (.inr one_pos)).const_mul A)
    (Eventually.mono (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one))
      fun _ hr => h.shifted hu he hr ξ hξ)

/-! ### Taking out a critical exponential

Direct division is not viable: the exponential vanishes on a whole
region, and trying to distinguish that region wouldn't guarantee
near-internality.

Use `exists_factor` (division by a weight with relative jet bounds,
via regularization and saturation). `sharp` gives pointwise control
and short support gives qualitative bandwidth of the Fourier transform.
Round the weight off smoothly on the *negative* axis for a full-line
division.
-/

lemma split_factor (hu : 0 < u) (he : brim w u) :
    ∃ g : 𝓡 → 𝓒, Regular g ∧ (∀ ξ, ‖g ξ‖ ≤ A) ∧
      ∀ ξ, 0 ≤ ξ → cft (edge F) ξ = cexp (-u * ξ) * g ξ := by
  let p ξ := -ctoe (-1) 0 (u * ξ)
  let v ξ := cexp (p ξ)
  have step : (-1 : 𝓡) < 0 := by simp
  have ok ξ : ExpOK (p ξ) := ExpOK.one.mono (neg_le.mp (ctoe.lower step _))
  have rv : Regular v :=
    ((ctoe.reg _ _).after ((RegularOn.const _).mul RegularOn.id)).neg.cexp (fun ξ _ => ok ξ)
  have eq ξ (hξ : 0 ≤ ξ) : v ξ = cexp (-u * ξ) := by
    rw [neg_mul]; exact congrArg (fun y => cexp (-y)) (ctoe.right step (mul_nonneg hu.le hξ))
  have bd ξ : ‖cft (edge F) ξ‖ ≤ A * ‖v ξ‖ := by
    rcases le_total 0 ξ with hξ | hξ
    · rw [eq _ hξ]; exact h.sharp hu he ξ hξ
    have hx : 0 ≤ p ξ :=
      neg_nonneg.mpr (ctoe.early step (mul_nonpos_of_nonneg_of_nonpos hu.le hξ)).2
    refine le_trans ?_ (le_mul_of_one_le_right h.fee (by simpa using norm_cexp_mono (ok ξ) hx))
    rw [h.formula]
    exact norm_intervalIntegral_le_short
      (((NearlyInternalOn.const _).mul NearlyInternalOn.id).wave.mul (h.ni.mono (subset_univ _)))
      h.width (fun x _ => by rw [norm_mul, norm_wave, one_mul]; exact h.bound _ (flat x))

  let M := max 1 (max ‖a‖ ‖b‖)
  have hn : 1 ≤ M := le_max_left ..
  have hm : 0 < M := one_pos.trans_le hn
  have jv ξ : JetBound {z | ‖z‖ ≤ M⁻¹} v ξ ‖v ξ‖ := by
    have id := PositiveOrderJetBound.id_box ξ (inv_nonneg.mpr hm.le)
    refine ((cjet_cexp (ok ξ)).comp (f := fun x => -ctoe (-1) 0 x)
      ((ctoe.offset step one_pos (by simp)).neg.toMap)).comp (f := fun ξ => u * ξ)
      (id.const_smul u (fun y hy => ?_))
    rw [mem_ofPred, norm_smul]
    exact ProductBound.le_one ((brim_norm hu.le he).trans h.small.le) (norm_nonneg _)
      (le_trans hy (inv_le_one_of_one_le₀ hn))

  obtain ⟨B, jet⟩ := (h.short.mono (show _ ≤ M from le_max_right ..)).band_cft h.ni
  have jf ξ : JetBound {z | ‖z‖ ≤ M⁻¹} (cft (edge F)) ξ B :=
    (jet ξ).mono_set (fun y hy => show ‖y‖ * M ≤ 1 from (le_div_iff₀ hm).mp
      (by rw [one_div]; exact hy))
  obtain ⟨g, rg, jg, hg⟩ := exists_factor h.fee (inv_pos.mpr hm) rv h.whole.regular_cft
    (fun _ => cexp_nonneg _) jv jf bd
  exact ⟨g, rg, fun ξ => (jg ξ).norm, fun ξ hξ => by rw [← eq ξ hξ]; exact (hg ξ).symm⟩

lemma short_pos {ξ} (hξ : 0 < ξ) (hd : ‖w‖⁻¹ < ‖ξ‖) :
    cft (edge F) ξ = 0 := by
  have h' := h.sharp h.pos (brim_self h.pos) ξ hξ.le
  rw [cexp_eq_zero (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.pos) hξ)
    (by rw [norm_mul, norm_neg]; exact (inv_lt_iff_one_lt_mul₀' (norm_pos_iff.mpr h.pos.ne')).mp hd),
      norm_zero, mul_zero] at h'
  exact norm_le_zero_iff.mp h'

end Lamp

end Saw
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
