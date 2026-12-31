module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CtrlDefs
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
import OAI.Analysis.AsymptoticField.Trapezoid
import OAI.Analysis.AsymptoticField.ConormalBounds.Extras
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
import Mathlib.Analysis.Calculus.Deriv.Mul


open OAI.Analysis.AsymptoticField AnalyticDisc
open ConormalBounds OAI.Analysis.AsymptoticField.FourierTransform
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.PrescribedStep
open Analysis.AsymptoticField Set Function
variable [Scale]

/-- Wheel frequencies `-h * k`, integer `k` from `-n` to `n-1`.
`c f` are the coefficients for radial primitive `K f`. -/
structure Wheel where
  h : 𝓡
  n : 𝓡
  K : (AsymptoticVector2 → 𝓡) → 𝓡 → 𝓡
  c : (AsymptoticVector2 → 𝓡) → 𝓡 → 𝓒

/-- Synthesis guarantees on one normalized discrepancy (`Actuator`). -/
structure Wheel.Handles (w : Wheel) (R : ℝ) (f : AsymptoticVector2 → 𝓡) : Prop where
  ni : NearlyInternal (w.c f)
  cost k : ‖w.c f k‖ ≤ 1
  short k : w.c f k ≠ 0 → ‖k‖ < ‖w.n‖
  reg : Regular (w.K f)
  jet u : JetBound {v | ‖v‖ ≤ (R ^ 4)⁻¹} (w.K f) u 1
  deriv x : x ⬝ᵥ x ≤ 1 → w.K f (x ⬝ᵥ x) + (x ⬝ᵥ x) * deriv (w.K f) (x ⬝ᵥ x) = f x
  fourier u : ‖u‖ ≤ 1 →
    isum (-w.n) (w.n - 1) (fun k => w.c f k * wave (-w.h * k * u)) = (w.K f u : 𝓒)

/-- Uniform wheel; in particular coefficients depend on discrepancy
in a plot-preserving way. -/
structure Wheel.Ok (w : Wheel) (R : ℝ) : Prop where
  mesh : ‖w.h‖ = R⁻¹
  size : ‖w.n‖ = R ^ 6
  pos : 0 < w.n
  int : w.n ∈ cInt
  handles {f} : Actuator R f → w.Handles R f
  variation {f : 𝓡 → AsymptoticVector2 → 𝓡} : (∀ z, ‖z‖ < 1 → Actuator R (f z)) →
    (∀ x, Disc (fun z => f z x)) → ∀ k, Disc (fun z => w.c (f z) k)

end HarmonicTransfer.Tip.PrescribedStep
end

noncomputable section

/-! ## Discrete Fourier synthesis (integral as trapezoid sum) -/
namespace HarmonicTransfer.Asymptotic
open Set

variable [Scale] {f : 𝓡 → 𝓒} {n h : 𝓡} {d R : ℝ}

private theorem isum_scaled_eq_whole (hf : Regular f) (hs : Short f R) (hb : Band f d)
    (hd : 0 < d) (hd' : ‖h‖ * d < 1)
    (hh : 0 < h) (hn : 0 < n) (hi : n ∈ cInt) (hr : R < ‖h‖ * ‖n‖) :
    h • isum (-n) (n - 1) (fun k => f (h * k)) = whole f := by
  have whole_f : Whole f := ⟨hf.ni, _, hs⟩
  have hnh := mul_pos hn hh
  rw [mul_comm, ← norm_mul] at hr
  rw [whole_f.eq_intervalIntegral hs hnh hr, ← neg_mul]
  obtain ⟨A, hb⟩ := hb
  have le := neg_le_self hn.le
  rw [← trapezoid_scaled (A := A) le hh ((lt_div_iff₀ hd).mpr hd') hf]
  · rw [isum_last hi le (hf.ni.after (by fun_prop)), hs hr, add_zero]
    simp only [mul_comm h]
  · intro x hx
    rw [neg_mul] at hx
    have h := (not_le.mp (mt abs_le.mp hx)).le
    apply hs
    exact hr.trans_le (by simpa [norm_abs_eq_norm] using norm_mono hnh.le h)
  · simpa only [le_div_iff₀ hd] using hb

/-- Discrete Fourier synthesis on a ball. -/
theorem isum_wave_icft
    (hf : Regular f) (hs : Short f R) (hb : Band f d) (hd : 0 ≤ d)
    (hR : 0 < R) (hR' : ‖h‖ * R < 1)
    (hh : 0 < h) (hn : 0 < n) (hi : n ∈ cInt) (hr : d < ‖h‖ * ‖n‖)
    {x : 𝓡} (hx : ‖x‖ ≤ R) :
    isum (-n) (n - 1) (fun k => (h • icft f (h * k)) * wave (-h * k * x)) = f x := by
  have ht : Test f := ⟨hf, ⟨_, hs⟩, _, hb⟩
  let g := (fun k => wave (-x * k)) * icft f
  have hg : Regular g := (ht.icft.modulate (-x)).reg
  have hg' : NearlyInternalOn (fun k => g (h * k)) (irange (-n) (n - 1)) := hg.ni.after (by fun_prop)
  have hgs : Short g d := (hb.short_icft ht hd).mul_left _
  have hgb : Band g R :=
    ((Band.wave_phase (-x)).mono (by simpa using hx)).mul (hs.band_icft hf.ni)
  apply Eq.trans _ (show whole g = f x from congrFun ht.cft_icft x)
  rw [← isum_scaled_eq_whole hg hgs hgb hR hR' hh hn hi hr, ← isum_smul hg']
  apply isum_congr
  intro k _
  dsimp [g]
  rw [show -h * k * x = -x * (h * k) by ring, smul_mul_assoc, mul_comm]

end HarmonicTransfer.Asymptotic

/-! ## Extension to negative squared radii -/
namespace HarmonicTransfer.Tip.PrescribedStep
open Analysis.AsymptoticField Set Function

variable [Scale]

namespace WheelPf
open scoped FastCol

variable {a v ρ : 𝓡}

lemma mul_z_tiny {b : 𝓡} (hb : b ≠ 0) (hv : ‖v‖ ≤ ‖b‖) {z : 𝓡} (hz : ‖z‖ < 1) :
    ‖z * v‖ < ‖b‖ := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hb) hz)

/-- Unit vectors. -/
abbrev e (i : Fin 2) : AsymptoticVector2 := asymptoticUnitVec i

variable {R : ℝ} {f : AsymptoticVector2 → 𝓡}

lemma line (hf : Actuator R f) (x : AsymptoticVector2) {v : AsymptoticVector2} (hv : ‖v‖ ≤ R⁻¹) :
    Disc (fun z => f (x + z • v)) :=
  (BDisc.of_cjet_line isOpen_univ hf.reg (fun x _ => hf.jet x) hv
    (fun _ _ => trivial)).disc

/-- Dependence on squared radius away from zero. -/
lemma lane_disc (hf : Actuator R f) (hp : 0 < ρ) (hr : ‖ρ‖ ≤ R⁻¹)
    (ha : ρ^2 ≤ a) (hv : ‖v‖ ≤ ‖ρ^2‖) :
    Disc (fun z => f (csqrt (a + z * v) • e 0)) := by
  have hp' := pow_pos hp 2
  have ha' := hp'.trans_le ha
  have hs := Disc.csqrt (Disc.affine a v) (by simpa using ha') (fun z hz => by
    simp only [zero_mul, add_zero]
    exact um_add le_rfl ((mul_z_tiny hp'.ne' hv hz).le.trans (norm_mono hp'.le ha)))
  refine (hs.smul (.const _)).compose_cjet ((norm_pos_iff.mpr hp.ne').trans_le hr)
    (fun z hz => ?_) (hf.reg.mono (subset_univ _)) (fun x _ => hf.jet x)
  rw [zero_mul, add_zero, ← sub_smul, norm_smul, norm_asymptoticUnitVec, mul_one]
  apply le_trans _ hr
  have he := mul_z_tiny hp'.ne' hv hz
  have hb : 0 ≤ a + z * v :=
    neg_le_iff_add_nonneg.mp ((col_lt hp'.le (by rwa [norm_neg])).le.trans ha)
  -- Hölder bound: compare squares.
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← norm_pow]
  have hs : ‖csqrt (a + z * v) - csqrt a‖ ≤ ‖csqrt (a + z * v) + csqrt a‖ := by
    rw [norm_add_of_nonneg (csqrt_nonneg _) (csqrt_nonneg _)]
    exact um_sub (le_max_left ..) (le_max_right ..)
  refine (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans ?_
  rw [← norm_mul, ← sq_sub_sq, sq_csqrt hb, sq_csqrt ha'.le, add_sub_cancel_left]
  exact he.le

/-- Radial extrapolation integrand. -/
def sample (ρ : 𝓡) (f : AsymptoticVector2 → 𝓡) (u t : 𝓡) : 𝓡 :=
  cramp (-(ρ^2)) (ρ^2) u * f (csqrt (u + (t * (4 * ρ))^2) • e 0)

lemma sample_norm (hf : Actuator R f) (u t) :
    ‖sample ρ f u t‖ ≤ 1 := by
  rw [sample, norm_mul]
  exact ProductBound.le_one (cramp.jetNorm le_rfl).norm (norm_nonneg _) (hf.jet _).norm

lemma sample_disc (hf : Actuator R f) (hp : 0 < ρ) (hr : ‖ρ‖ ≤ R⁻¹)
    (u : 𝓡) (hv : ‖v‖ ≤ ‖ρ^2‖) {t : 𝓡} (ht : t ∈ Quad.sample) :
    Disc (fun z => sample ρ f (u + z * v) t) := by
  have hp' := pow_pos hp 2
  rcases le_total u (-(2 * ρ^2)) with hu | hu
  · apply (Disc.const (0 : 𝓡)).congr
    intro z hz
    have hs := col_lt hp'.le (mul_z_tiny hp'.ne' hv hz)
    rw [sample, cramp.left hp' (by linarith only [hu, hs]), zero_mul]
  · have h : ρ^2 ≤ u + (t * (4 * ρ))^2 := by
      have ht' : 2 * ρ ≤ t * (4 * ρ) := by
        simpa only [← mul_assoc, show (1 : 𝓡) / 2 * 4 = 2 by norm_num] using
          mul_le_mul_of_nonneg_right ht.1 (show 0 ≤ 4 * ρ by positivity)
      linarith only [hu, pow_le_pow_left₀ (by positivity) ht' 2, hp']
    have hd := (BDisc.of_cjet_line isOpen_univ (cramp.reg (-(ρ^2)) (ρ^2))
      (fun _ _ => cramp.jetNorm le_rfl) hv (x := u) (fun _ _ => trivial)).disc
    apply (hd.mul (lane_disc hf hp hr h hv)).congr
    intro z _
    rw [sample, smul_eq_mul, add_right_comm u]

lemma quad_disc (q : Quad) {g : 𝓡 → 𝓡 → 𝓡}
    (hd : ∀ t ∈ Quad.sample, BDisc (fun z => g z t) 1)
    (hi : ∀ z, ‖z‖ < 1 → NearlyInternalOn (g z) Quad.sample) :
    BDisc (fun z => q.apply (g z)) 1 := by
  refine (BDisc.isum ?_ (fun z hz => q.ni_term (hi z hz))).weaken
    (show ‖isize 0 q.top‖ * 1 ≤ 1 by simpa using q.size)
  intro i hi
  exact ((BDisc.const _).mul (hd _ (q.node_mem i hi))).weaken (by simpa using q.norm_weight i hi)

/-- Fixing the scale. Offset scale `ρ` below is `r = h²`. -/
structure Form (R : ℝ) where
  gt : 1 < R
  h : 𝓡
  pos : 0 < h
  norm : ‖h‖ = R⁻¹

namespace Form

variable (m : Form R)
def r := m.h^2

lemma rp : 0 < m.r := pow_pos m.pos _
lemma hlt : ‖m.h‖ < 1 := by rw [m.norm]; exact inv_lt_one_of_one_lt₀ m.gt
lemma rle : ‖m.r‖ ≤ R⁻¹ := by
  rw [r, norm_pow, sq, ← m.norm]
  exact mul_le_of_le_one_right (norm_nonneg _) m.hlt.le
lemma rr : ‖m.r^2‖ = (R^4)⁻¹ := by rw [r, ← pow_mul, norm_pow, m.norm, inv_pow]

/-- Extension of discrepancy to the radial-square line. -/
def extn (f : AsymptoticVector2 → 𝓡) (u : 𝓡) : 𝓡 :=
  Quad.origin.apply (sample m.r f u)

lemma extn_ni (hf : Actuator R f) : NearlyInternal (m.extn f) := by
  have h := hf.reg.ni
  apply Quad.origin.ni_apply
  unfold uncurry sample
  have := (cramp.reg (-(m.r^2)) (m.r^2)).ni
  fun_prop

lemma sample_ni (hf : Actuator R f) (u) :
    NearlyInternalOn (sample m.r f u) Quad.sample := by
  have h := hf.reg.ni
  unfold sample
  fun_prop

lemma extn_disc (hf : Actuator R f) (u) (hv : ‖v‖ ≤ (R^4)⁻¹) :
    BDisc (fun z => m.extn f (u + z * v)) 1 := by
  apply quad_disc _ _ (fun _ _ => m.sample_ni hf _)
  intro t ht
  exact (sample_disc hf m.rp m.rle u (by rwa [m.rr]) ht).bdisc fun _ _ => sample_norm hf ..

variable {g : 𝓡 → AsymptoticVector2 → 𝓡}

lemma extn_var (hg : ∀ z, ‖z‖ < 1 → Actuator R (g z))
    (hd : ∀ x, Disc (fun z => g z x)) (u) :
    BDisc (fun z => m.extn (g z) u) 1 := by
  apply quad_disc _ _ (fun z hz => m.sample_ni (hg z hz) _)
  intro t ht
  apply Disc.bdisc _ (fun z hz => sample_norm (hg z hz) ..)
  exact (Disc.const _).mul (hd _)

lemma normsq (a b : 𝓡) :
    (a • e 0 + b • e 1) ⬝ᵥ (a • e 0 + b • e 1) = a^2 + b^2 := by
  simp [e, asymptoticUnitVec, dotProduct, Fin.sum_univ_two, sq]

lemma normsq_single (a : 𝓡) : (a • e 0) ⬝ᵥ (a • e 0) = a^2 := by
  simpa using normsq a 0

/-- The extrapolation is exact: for genuine radii,
move the offset onto an orthogonal axis to see disc dependence. -/
lemma extn_eval (hf : Actuator R f) (x : AsymptoticVector2) :
    m.extn f (x ⬝ᵥ x) = f x := by
  let u := x ⬝ᵥ x
  have hu : 0 ≤ u := asymptoticVector_dot_self_nonneg x
  let G (t : 𝓡) := f (csqrt u • e 0 + t • ((4 * m.h) • e 1))
  have ht : IsTate (fun t => G (m.h * t)) := by
    have hd : Disc G :=
      line hf _ (by rw [norm_smul, norm_asymptoticUnitVec,
        norm_mul, norm_ofNat_col, m.norm, mul_one, one_mul])
    exact hd m.h m.hlt
  have eqn : sample m.r f u = fun t => G (m.h * t) := by
    funext t
    rw [sample, cramp.right (pow_pos m.rp _) (by simpa using hu), one_mul]
    unfold G
    apply hf.radial
    rw [normsq_single, sq_csqrt (by positivity), smul_smul, normsq, sq_csqrt hu, r]
    ring
  change Quad.origin.apply (sample m.r f u) = _
  rw [eqn, Quad.apply_origin ht]
  simp only [mul_zero, G, zero_smul, add_zero]
  exact hf.radial _ _ ((normsq_single _).trans (sq_csqrt hu))

/-! ## Primitive -/

/-- The radial primitive; smoothly cut off beyond the handling region. -/
def K (f : AsymptoticVector2 → 𝓡) (u : 𝓡) :=
  ccut 4 u * intervalIntegral 0 1 (fun t => m.extn f (t * u))

lemma K_ni (hf : Actuator R f) : NearlyInternal (m.K f) := by
  unfold K
  have h := m.extn_ni hf
  exact NearlyInternalOn.mul (regular_ccut _).ni
    (NearlyInternalOn.intervalIntegral_const (by fun_prop))

lemma K_short (f : AsymptoticVector2 → 𝓡) : Short (m.K f) 1 := by
  intro u hu
  rw [K, ccut_eq_zero_of_lt (by norm_num) (by rwa [norm_ofNat_col]), zero_mul]

lemma cut_disc (a) (hv : ‖v‖ ≤ 1) :
    BDisc (fun z => ccut 4 (a + z * v)) 1 := by
  refine BDisc.of_cjet_line (P := {v | ‖v‖ ≤ 1})
    isOpen_univ (regular_ccut _) (fun x _ => ?_) hv (fun _ _ => trivial)
  refine (cjet_ccut (by norm_num) x).mono_set ?_
  rw [norm_ofNat_col]
  exact fun y h => le_trans (show ‖y‖ ≤ 1 from h) (le_max_right ..)

lemma K_map (hf : Actuator R f) :
    DiscMap 𝓡 univ {v : 𝓡 | ‖v‖ ≤ (R^4)⁻¹} (m.K f) 1 := by
  intro u _ v hv
  change ‖v‖ ≤ (R^4)⁻¹ at hv
  have hv1 := hv.trans (inv_le_one_of_one_le₀ (one_le_pow₀ m.gt.le))
  refine ((cut_disc u hv1).mul (BDisc.ci (A := 1) ?_ ?_)).weaken (by simp)
  · intro t ht
    have htv : ‖t * v‖ ≤ (R^4)⁻¹ := by
      rw [norm_mul]
      have hu : ‖t‖ ≤ 1 := by simpa using col_step ht
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hv
    apply (m.extn_disc hf (t * u) htv).congr
    intro z _
    rw [smul_eq_mul, mul_add, mul_left_comm z]
  · exact fun _ _ => (m.extn_ni hf).after (NearlyInternalOn.id.mul (.const _))

lemma K_var (hg : ∀ z, ‖z‖ < 1 → Actuator R (g z))
    (hd : ∀ x, Disc (fun z => g z x)) (u) :
    Disc (fun z => m.K (g z) u) :=
  (Disc.const _).mul (BDisc.ci (fun _ _ => m.extn_var hg hd _)
    (fun z hz => (m.extn_ni (hg z hz)).after (NearlyInternalOn.id.mul (.const _)))).disc

include m in
lemma region : DiscRegion 𝓡 univ {v : 𝓡 | ‖v‖ ≤ (R^4)⁻¹} := by
  exact DiscRegion.univ_norm (inv_pos.mpr (pow_pos (one_pos.trans m.gt) 4))

lemma K_regular (hf : Actuator R f) : Regular (m.K f) :=
  (m.K_map hf).regOn m.region (m.K_ni hf)

lemma K_jet (hf : Actuator R f) (u) :
    JetBound {v : 𝓡 | ‖v‖ ≤ (R^4)⁻¹} (m.K f) u 1 :=
  (m.K_map hf).cjet m.region (m.K_ni hf) trivial

/-- Divergence identity on the disk. -/
lemma K_deriv (hf : Actuator R f) (x : AsymptoticVector2) (hx : x ⬝ᵥ x ≤ 1) :
    m.K f (x ⬝ᵥ x) + (x ⬝ᵥ x) * deriv (m.K f) (x ⬝ᵥ x) = f x := by
  rw [← m.extn_eval hf x]
  let u := x ⬝ᵥ x
  have hu : u ∈ Ioo (-2 : 𝓡) 2 :=
    ⟨lt_of_lt_of_le (by norm_num) (asymptoticVector_dot_self_nonneg x), hx.trans_lt (by norm_num)⟩
  have hd := (differentiableOn_univ.mp (m.K_regular hf).diff u).hasDerivAt
  have hd' := (hasDerivAt_id' u).mul hd
  rw [one_mul] at hd'
  apply hd'.unique
  have hd0 := hasDerivWithinAt_intervalIntegral ordConnected_univ
    (m.extn_ni hf) (mem_univ 0) (mem_univ u)
  apply (hasDerivWithinAt_univ.mp hd0).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
  have hc : ccut 4 y = 1 :=
    ccut_eq_one (by norm_num) ((abs_lt.mpr hy).le.trans (by norm_num))
  change y * m.K f y = _
  rw [K, hc, one_mul, intervalIntegral_unit ((m.extn_ni hf).mono (subset_univ (uIcc 0 y)))]
  simp only [sub_zero, zero_add, smul_eq_mul]

/-! ## Fourier synthesis of this primitive -/

/-- Disc dependence passes through Fourier inversion. -/
lemma icft_disc {F : 𝓡 → 𝓡 → 𝓒}
    (hi : ∀ z, ‖z‖ < 1 → NearlyInternal (F z)) (hs : ∀ z, ‖z‖ < 1 → Short (F z) 1)
    (hd : ∀ x, BDisc (fun z => F z x) 1) (x) :
    Disc (fun z => icft (F z) x) := by
  obtain ⟨r, hp, hr⟩ := exists_col_pos_gt 1
  let H z u := wave (x * u) * F z u
  have hw z (hz : ‖z‖ < 1) : Whole (H z) :=
    (show Whole (F z) from ⟨hi z hz, _, hs z hz⟩).modulate x
  have hm u : BDisc (fun z => H z u) 1 := by
    refine ((Disc.const _).mul (hd u).disc).bdisc fun z hz => ?_
    simpa [norm_mul, norm_wave] using (hd u).norm_le hz
  have h : Disc (fun z => intervalIntegral (-r) r (H z)) :=
    (BDisc.ci (fun t _ => hm t)
      (fun z hz => (hw z hz).ni.mono (subset_univ _))).disc
  apply ((Disc.const FT.κ).mul h).congr
  intro z hz
  rw [icft_eq]
  simp only [cft, neg_neg]
  exact congrArg (FT.κ * ·) ((hw z hz).eq_intervalIntegral ((hs z hz).mul_left _) hp hr).symm

/-- Complex-valued version. -/
def L (f : AsymptoticVector2 → 𝓡) (u : 𝓡) : 𝓒 := m.K f u

lemma L_short (f) : Short (m.L f) 1 := by
  intro u hu
  simp [L, m.K_short f hu]

lemma L_band (hf : Actuator R f) : Band (m.L f) (R^4) := by
  refine ⟨1, fun u => (m.K_jet hf u).ofReal.mono_set ?_⟩
  intro v hv
  change ‖v‖ ≤ _
  rw [← one_div, le_div_iff₀ (pow_pos (one_pos.trans m.gt) 4)]
  exact hv

lemma L_test (hf : Actuator R f) : Test (m.L f) :=
  ⟨(m.K_regular hf).ofReal, ⟨_, m.L_short f⟩, _, m.L_band hf⟩

lemma L_bound (hf : Actuator R f) (u) : ‖m.L f u‖ ≤ 1 := (m.K_jet hf u).ofReal.norm

lemma L_var (hg : ∀ z, ‖z‖ < 1 → Actuator R (g z))
    (hd : ∀ x, Disc (fun z => g z x)) (u) :
    BDisc (fun z => m.L (g z) u) 1 := by
  refine Disc.bdisc ?_ fun z hz => m.L_bound (hg z hz) _
  exact (m.K_var hg hd u).map (Algebra.linearMap 𝓡 𝓒).toContinuousLinearMap

/-- Take frequencies on the mesh up to `n`. -/
def wheel (n : 𝓡) : Wheel :=
  ⟨m.h, n, m.K, fun f k => m.h • icft (m.L f) (m.h * k)⟩

lemma ok {n : 𝓡} (np : 0 < n) (ni : n ∈ cInt) (nr : ‖n‖ = R^6) :
    (m.wheel n).Ok R := by
  have rp := one_pos.trans m.gt
  have hsize : R^4 < ‖m.h‖ * ‖n‖ := by
    rw [m.norm, nr, lt_inv_mul_iff₀ rp, ← pow_succ']
    exact pow_lt_pow_right₀ m.gt (by decide)
  refine ⟨m.norm, nr, np, ni, ?_, ?_⟩
  · intro f hf
    have ht := m.L_test hf
    refine ⟨(NearlyInternalOn.const _).smul
      (ht.icft.reg.ni.after ((NearlyInternalOn.const _).mul NearlyInternalOn.id)), ?_,
      ?_, m.K_regular hf, m.K_jet hf, m.K_deriv hf, ?_⟩
    · intro k
      change ‖m.h • _‖ ≤ 1
      rw [norm_smul]
      refine ProductBound.le_one m.hlt.le (norm_nonneg _) (norm_icft_le ht.whole ?_ _)
      simpa using (m.L_short f).weighted_bound (m.L_bound hf)
    · intro k hk
      by_contra! high
      refine hk ?_
      have far : R^4 < ‖m.h * k‖ := by
        rw [norm_mul]
        exact hsize.trans_le (mul_le_mul_of_nonneg_left high (norm_nonneg _))
      exact smul_eq_zero_of_right _ ((m.L_band hf).short_icft ht
        (pow_pos rp _).le far)
    · intro u hu
      exact Asymptotic.isum_wave_icft ht.reg (m.L_short f) (m.L_band hf) (pow_pos rp _).le
        one_pos (by simpa using m.hlt) m.pos np ni hsize hu
  · intro g hg hd k
    exact (Disc.const _).smul (icft_disc (fun z hz => (m.L_test (hg z hz)).reg.ni)
      (fun _ _ => m.L_short _) (m.L_var hg hd) _)

end Form

/-- Trim wheel existence. -/
public lemma wheel (hr : 1 < R) : ∃ w : Wheel, w.Ok R := by
  obtain ⟨h, hp, hn⟩ := exists_col_pos (inv_pos.mpr (one_pos.trans hr))
  let m : Form R := ⟨hr, h, hp, hn⟩
  obtain ⟨_, hi, np, nr⟩ := exists_int_norm (R ^ 6) (one_le_pow₀ hr.le)
  exact ⟨_, m.ok np hi nr⟩

end WheelPf

end HarmonicTransfer.Tip.PrescribedStep

end

end OAI.MathematicalPhysics.NavierStokes
