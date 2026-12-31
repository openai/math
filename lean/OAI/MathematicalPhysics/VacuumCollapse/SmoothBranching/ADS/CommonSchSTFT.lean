module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchAPI
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Phase space and window analysis

Weyl displacement, short-time Fourier transform, and Wigner transform for the
oscillator analysis of ADS. Cartesian spaces as in the Schwartz toolkit; complex
*scalar* wavefunctions. Lebesgue measures, no phase-space volume normalization.

Conventions:
* Phase-space pair `Z = (q,p)`. `dispPair Z W` is q·p' − p·q'.
* Displacement uses symmetric phase. Thus
  D(Z)D(W) = exp(−i dispPair Z W / 2) D(Z+W).
* STFT with window φ: `ip2 (disp Z φ) f` (linear f).
* Wigner: `wigner x y` (linear x, conjugate-linear y). Thus
  total integral `ip2 y x`.
* Standard window `oscVac` positive unit Gaussian, self-dual for `SFT`.
  Standard coherent state is simply `disp Z oscVac`.

Analytic results here use the SchAPI assembly class where needed; no additional class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open MeasureTheory
open scoped ComplexConjugate FastInstances FastInstances.Normed Real

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Cartesian E]

def dispPair (Z W : E × E) : ℝ := pairing Z.1 W.2 - pairing Z.2 W.1

def disp (Z : E × E) (φ : E → ℂ) : E → ℂ := fun x ↦
  Complex.exp (Complex.I * pairing Z.2 (x - (2:ℝ)⁻¹ • Z.1)) * φ (x - Z.1)

/-- Chirp multiplication; usually with H symmetric. -/
def dispChirp (H : E →L[ℝ] E) (φ : E → ℂ) : E → ℂ := fun x ↦
  Complex.exp (Complex.I * pairing (H x) x / 2) * φ x

def oscVac : E → ℂ := fun x ↦
  ((Real.sqrt (Real.sqrt π) : ℂ)⁻¹ ^ Module.finrank ℝ E) *
    Complex.exp (-(pairing x x : ℂ) / 2)

variable [MeasureSpace E]

def stft (φ f : E → ℂ) : E × E → ℂ := fun Z ↦ ip2 (disp Z φ) f

/-- STFT synthesis, includes the factor (2π)⁻ᵈ. -/
def stftSynth (φ : E → ℂ) (b : E × E → ℂ) : E → ℂ := fun x ↦
  (sftConst E : ℂ) ^ 2 * ∫ Z, b Z * disp Z φ x

def wigner (x y : E → ℂ) : E × E → ℂ := fun Z ↦
  sftConst E *
    SFT (fun t => conj (y (Z.1 - (2:ℝ)⁻¹ • t)) * x (Z.1 + (2:ℝ)⁻¹ • t)) Z.2

end

/-- Sufficient decay for synthesis. No derivatives required. -/
structure STFTRapid {E : Type} [NormedAddCommGroup E] (b : E → ℂ) : Prop where
  continuous : Continuous b
  decay (k : ℕ) : ∃ C : ℝ, ∀ Z, (1 + ‖Z‖) ^ k * ‖b Z‖ ≤ C

theorem Rapid.stftRapid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E → ℂ} (hb : Rapid b) : STFTRapid b :=
  ⟨hb.continuous, fun k ↦ ⟨_, hb.norm_bound k⟩⟩

section Algebra
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Cartesian E]

theorem pairing_neg_left (x y : E) : pairing (-x) y = -pairing x y := by
  simpa only [neg_one_smul, neg_one_mul] using smul_pairing (-1) x y

theorem pairing_neg_right (x y : E) : pairing x (-y) = -pairing x y := by
  rw [pairing_comm, pairing_neg_left, pairing_comm]

theorem pairing_sub_left (x y z : E) : pairing (x-y) z = pairing x z - pairing y z := by
  simp only [sub_eq_add_neg, add_pairing, pairing_neg_left]

theorem pairing_sub_right (x y z : E) : pairing x (y-z) = pairing x y - pairing x z := by
  simp only [sub_eq_add_neg, pairing_add, pairing_neg_right]

variable (Z W U : E × E)

theorem dispPair_comm : dispPair Z W = -dispPair W Z := by
  rw [dispPair, dispPair, neg_sub, pairing_comm Z.1, pairing_comm Z.2]

theorem dispPair_add : dispPair Z (W + U) = dispPair Z W + dispPair Z U := by
  simp only [dispPair, Prod.fst_add, Prod.snd_add, pairing_add]
  ring

theorem dispPair_smul (r : ℝ) : dispPair Z (r • W) = r * dispPair Z W := by
  simp only [dispPair, Prod.smul_fst, Prod.smul_snd, pairing_smul, mul_sub]

@[simp] theorem dispPair_self : dispPair Z Z = 0 := by
  rw [dispPair, pairing_comm, sub_self]

theorem disp_add (φ ψ : E → ℂ) : disp Z (φ + ψ) = disp Z φ + disp Z ψ := by
  ext; simp only [disp, Pi.add_apply, mul_add]

theorem disp_smul (c : ℂ) (φ : E → ℂ) : disp Z (c • φ) = c • disp Z φ := by
  funext x; exact mul_left_comm _ c _

theorem disp_disp (φ : E → ℂ) :
    disp Z (disp W φ) =
      Complex.exp (-Complex.I * dispPair Z W / 2) • disp (Z + W) φ := by
  funext x
  simp only [disp, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, sub_sub,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [dispPair, pairing_sub_right, add_pairing, pairing_add, pairing_smul,
    pairing_comm W.2 Z.1]
  push_cast
  ring

@[simp] theorem zero_disp (φ : E → ℂ) : disp 0 φ = φ := by
  ext; simp [disp]

@[simp] theorem disp_neg_disp (φ : E → ℂ) : disp (-Z) (disp Z φ) = φ := by
  have : dispPair (-Z) Z = 0 := by
    simp only [dispPair, Prod.fst_neg, Prod.snd_neg, pairing_neg_left, pairing_comm Z.1 Z.2,
      sub_self]
  simp [disp_disp, this]

@[simp] theorem disp_disp_neg (φ : E → ℂ) : disp Z (disp (-Z) φ) = φ := by
  simpa only [neg_neg] using disp_neg_disp (-Z) φ

theorem disp_reflect (φ : E → ℂ) :
    disp Z (fun x ↦ φ (-x)) = fun x ↦ disp (-Z) φ (-x) := by
  funext x
  simp only [disp, Prod.fst_neg, Prod.snd_neg, pairing_sub_right, pairing_smul,
    pairing_neg_left, pairing_neg_right, neg_neg, neg_sub_neg, neg_sub]

theorem disp_pre (A B : E →L[ℝ] E) (h : ∀ x y, pairing (B x) (A y) = pairing x y)
    (φ : E → ℂ) :
    disp Z (fun x ↦ φ (A x)) = fun x ↦ disp (A Z.1, B Z.2) φ (A x) := by
  funext x
  simp only [disp, map_sub, pairing_sub_right, pairing_smul, h]

theorem dispChirp_disp (H : E →L[ℝ] E)
    (h : ∀ x y, pairing (H x) y = pairing (H y) x) (φ : E → ℂ) :
    dispChirp H (disp Z φ) = disp (Z.1, Z.2 + H Z.1) (dispChirp H φ) := by
  funext x
  simp only [disp, dispChirp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [pairing_sub_right, pairing_smul, add_pairing, map_sub, pairing_sub_left,
    h x Z.1]
  push_cast
  ring

theorem dispChirp_smul (H : E →L[ℝ] E) (c : ℂ) (φ : E → ℂ) :
    dispChirp H (c • φ) = c • dispChirp H φ := by
  funext x; exact mul_left_comm _ c _

theorem norm_disp (φ : E → ℂ) (x : E) : ‖disp Z φ x‖ = ‖φ (x-Z.1)‖ := by
  rw [disp, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem unit_mul {a : ℂ} (ha : ‖a‖ = 1) (b c : ℂ) :
    conj (a*b) * (a*c) = conj b * c := by
  rw [map_mul, mul_mul_mul_comm, mul_comm (conj a), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ha]
  simp

variable [MeasureSpace E]

theorem ip2_dispChirp (H : E →L[ℝ] E) (φ ψ : E → ℂ) :
    ip2 (dispChirp H φ) (dispChirp H ψ) = ip2 φ ψ := by
  apply integral_congr_ae
  filter_upwards with x
  unfold dispChirp; apply unit_mul
  simp [Complex.norm_exp]

variable [BorelSpace E] [CartesianVol E]

open scoped CartVolume

theorem ip2_disp (φ ψ : E → ℂ) : ip2 (disp Z φ) (disp Z ψ) = ip2 φ ψ := by
  rw [ip2, ip2, ← integral_sub_right_eq_self (fun x ↦ conj (φ x) * ψ x) Z.1]
  apply integral_congr_ae
  filter_upwards with x
  exact unit_mul (Complex.norm_exp_I_mul_ofReal _) _ _

theorem ip2_disp_left (φ ψ : E → ℂ) : ip2 (disp Z φ) ψ = ip2 φ (disp (-Z) ψ) := by
  rw [← ip2_disp Z φ, disp_disp_neg]

theorem norm2_disp (φ : E → ℂ) : norm2 (disp Z φ) = norm2 φ := by
  simp only [norm2, norm_disp, integral_sub_right_eq_self (fun x ↦ ‖φ x‖ ^ 2)]

end Algebra

/-! ## Displacement estimates -/

section Estimates
variable [SchAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Cartesian E]
  {φ : E → ℂ}

omit [SchAPI] in
theorem disp_eq (Z : E × E) (φ : E → ℂ) :
    disp Z φ = Complex.exp (-Complex.I * pairing Z.2 Z.1 / 2) •
      (fun x ↦ Complex.exp (Complex.I * pairing Z.2 x) * φ (x-Z.1)) := by
  funext x
  rw [disp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [pairing_sub_right, pairing_smul]
  push_cast
  ring

protected theorem Rapid.disp (hφ : Rapid φ) (Z : E × E) : Rapid (disp Z φ) := by
  rw [disp_eq]
  exact ((hφ.translate Z.1).modulate (pairingL Z.2)).smul _

variable (E) in
theorem spn_disp_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : E × E) ⦃φ : E → ℂ⦄, Rapid φ →
      spn k (disp Z φ) ≤ C * (1 + ‖Z‖) ^ (2*k) * spn k φ := by
  let c := max 1 ‖(pairingL (E := E))‖
  refine ⟨2^k * c^k, by unfold c; positivity, fun Z φ hφ ↦ ?_⟩
  have hr := (hφ.translate Z.1).modulate (pairingL Z.2)
  simp only [pairingL_apply] at hr
  rw [disp_eq, hr.spn_smul]
  have he : ‖Complex.exp (-Complex.I * pairing Z.2 Z.1 / 2)‖ = 1 := by
    simp [Complex.norm_exp]
  rw [he, one_mul]
  refine ((hφ.translate Z.1).spn_modulate (pairingL Z.2) _).trans ?_
  have hc : max 1 ‖pairingL Z.2‖ ≤ c * (1 + ‖Z‖) := by
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) (by simp)) ?_
    have hz := (norm_snd_le Z).trans (le_add_of_nonneg_left zero_le_one)
    exact (pairingL.le_opNorm _).trans (mul_le_mul (le_max_right ..) hz (norm_nonneg _)
      (by unfold c; positivity))
  calc
    _ ≤ 2 ^ k * (c * (1 + ‖Z‖)) ^ k * ((1 + ‖Z.1‖) ^ k * spn k φ) := by
      gcongr
      exact hφ.spn_translate _ _
    _ ≤ 2 ^ k * (c * (1 + ‖Z‖)) ^ k * ((1 + ‖Z‖) ^ k * spn k φ) := by
      gcongr
      exact norm_fst_le Z
    _ = _ := by
      rw [mul_pow, two_mul, pow_add]
      simp only [mul_assoc]

theorem rapOp_disp (Z : E × E) : RapOp (disp Z) where
  rapid _ h := h.disp Z
  add _ _ _ _ := disp_add ..
  smul c _ _ := by simpa using disp_smul Z (c:ℂ) _
  bound k := by
    obtain ⟨C,hC,h⟩ := spn_disp_est E k
    exact ⟨k, _, by positivity, h Z⟩

theorem rapAt_disp (hφ : Rapid φ) (Z : E × E) : RapAt (fun W ↦ disp W φ) Z := by
  have := Cartesian.fd E
  have ht : RapAt (fun W x ↦ φ (x-W.1)) Z := by
    simp only [sub_eq_add_neg]
    exact (RapAt.const hφ Z).pre_affine
      (A := fun _ ↦ ContinuousLinearMap.id ℝ E) (b := fun W ↦ -W.1)
      (.of_forall fun _ ↦ contDiffAt_const) (.of_forall fun _ ↦ contDiffAt_fst.neg) (fun _ _ h ↦ h)
  have hm : (fun p : (E × E) × E ↦
      pairingL p.1.2 (p.2 - (2:ℝ)⁻¹ • p.1.1)).HasTemperateGrowth := by
    apply pairingL.bilinear_hasTemperateGrowth
    · have h := (ContinuousLinearMap.snd ℝ E E).hasTemperateGrowth.comp
        (ContinuousLinearMap.fst ℝ _ E).hasTemperateGrowth
      exact h
    · have hf := (ContinuousLinearMap.fst ℝ E E).hasTemperateGrowth.comp
        (ContinuousLinearMap.fst ℝ _ E).hasTemperateGrowth
      exact (ContinuousLinearMap.snd ℝ _ _).hasTemperateGrowth.sub
        ((Function.HasTemperateGrowth.const (2:ℝ)⁻¹).smul hf)
  exact ht.param_temp_mul (temp_exp_i hm)

theorem rapOp_dispChirp (H : E →L[ℝ] E) : RapOp (dispChirp H) := by
  have h : (fun x ↦ pairingL (H x) x / 2).HasTemperateGrowth := by
    simp only [div_eq_mul_inv]
    exact (pairingL.bilinear_hasTemperateGrowth H.hasTemperateGrowth .id').mul (.const _)
  have ht := temp_exp_i h
  push_cast at ht
  simp only [← mul_div_assoc] at ht
  exact rapOp_mul_left ht

protected theorem Rapid.dispChirp (hφ : Rapid φ) (H : E →L[ℝ] E) :
    Rapid (dispChirp H φ) :=
  (rapOp_dispChirp H).rapid hφ

variable [MeasureSpace E] [BorelSpace E] [CartesianVol E]

theorem Rapid.SFT_disp (hφ : Rapid φ) (Z : E × E) :
    SFT (SmoothBranching.ADS.disp Z φ) = SmoothBranching.ADS.disp (Z.2, -Z.1) (SFT φ) := by
  rw [disp_eq, SFT_smul, (hφ.translate Z.1).SFT_modulate, hφ.SFT_translate]
  funext ξ
  simp only [SmoothBranching.ADS.disp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [pairing_sub_right, pairing_neg_left, pairing_smul, pairing_comm Z.2 Z.1]
  push_cast
  ring

theorem Rapid.iSFT_disp (hφ : Rapid φ) (Z : E × E) :
    iSFT (SmoothBranching.ADS.disp Z φ) = SmoothBranching.ADS.disp (-Z.2, Z.1) (iSFT φ) := by
  unfold iSFT
  rw [hφ.SFT_disp, disp_reflect]
  simp

end Estimates

/-! ## STFT bounds -/

open scoped CartVolume

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Cartesian E]
  [MeasureSpace E] [BorelSpace E] [CartesianVol E]

section Window

theorem sftConst_ne (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (sftConst E : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero]
  unfold sftConst
  positivity

private def pairWin (φ f : E → ℂ) (qx : E × E) : ℂ :=
  conj (φ (qx.2 - (2:ℝ)⁻¹ • qx.1)) * f (qx.2 + (2:ℝ)⁻¹ • qx.1)

theorem stft_eq (φ f : E → ℂ) (q p : E) :
    stft φ f (q,p) = (sftConst E : ℂ)⁻¹ *
      SFT (fun x ↦ conj (φ (x - (2:ℝ)⁻¹ • q)) * f (x + (2:ℝ)⁻¹ • q)) p := by
  rw [SFT, inv_mul_cancel_left₀ (sftConst_ne E), stft, ip2]
  rw [← integral_add_right_eq_self _ ((2:ℝ)⁻¹ • q)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [disp, add_sub_cancel_right, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, mul_assoc]
  rw [show x + (2:ℝ)⁻¹ • q - q = x - (2:ℝ)⁻¹ • q from by module]

private theorem stft_eq' (φ f : E → ℂ) :
    stft φ f = (sftConst E : ℂ)⁻¹ •
      (fun Z ↦ SFT (fun x ↦ pairWin φ f (Z.1,x)) Z.2) :=
  funext fun _ ↦ stft_eq φ f _ _

private def pairLin : (E × E) ≃L[ℝ] (E × E) where
  toFun qx := (qx.2 - (2:ℝ)⁻¹ • qx.1, qx.2 + (2:ℝ)⁻¹ • qx.1)
  invFun ab := (ab.2 - ab.1, (2:ℝ)⁻¹ • (ab.1 + ab.2))
  left_inv x := by
    apply Prod.ext <;> dsimp <;> module
  right_inv x := by
    apply Prod.ext <;> dsimp <;> module
  map_add' x y := by
    apply Prod.ext <;> dsimp <;> rw [smul_add] <;> abel
  map_smul' c x := by
    apply Prod.ext <;> dsimp
    · rw [smul_sub, smul_comm _ c]
    · rw [smul_add, smul_comm _ c]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [SchAPI] {φ ψ f : E → ℂ}

omit [Cartesian E] [MeasureSpace E] [BorelSpace E] [CartesianVol E] in
private theorem rapid_pw (hφ : Rapid φ) (hf : Rapid f) : Rapid (pairWin φ f) :=
  (hφ.conj.tensor_mul hf).compCLE pairLin

protected theorem Rapid.stft (hφ : Rapid φ) (hf : Rapid f) : Rapid (stft φ f) := by
  have := Cartesian.fd E
  rw [stft_eq']
  exact (rapOp_SFT.innerOp.rapid (rapid_pw hφ hf)).smul _

variable (E) in
theorem spn_stft_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃φ f : E → ℂ⦄, Rapid φ → Rapid f →
      spn k (stft φ f) ≤
        C * spn (2*k + Module.finrank ℝ E + 1) φ * spn (2*k + Module.finrank ℝ E + 1) f := by
  have := Cartesian.fd E
  obtain ⟨C,hC,h⟩ := spn_SFT_est (E := E) k
  rw [show 2*k + Module.finrank ℝ E + 1 = k + (k + Module.finrank ℝ E + 1) by omega]
  let m := k + (k + Module.finrank ℝ E + 1)
  let d : ℝ := max 1 ‖(pairLin (E:=E)).symm.toContinuousLinearMap‖ ^ m *
      max 1 ‖(pairLin (E:=E)).toContinuousLinearMap‖ ^ m
  have hd : 0 < d := by unfold d; positivity
  have hs := norm_pos_iff.mpr (inv_ne_zero (sftConst_ne E))
  refine ⟨‖(sftConst E : ℂ)⁻¹‖ * (2^k * C) * d * 2^m, by positivity, fun φ f hφ hf ↦ ?_⟩
  have ha : spn m (pairWin φ f) ≤ d * (2^m * spn m φ * spn m f) := by
    refine ((hφ.conj.tensor_mul hf).spn_compCLE pairLin m).trans ?_
    have ht := hφ.conj.spn_tensor_mul hf m
    rw [hφ.spn_conj] at ht
    exact mul_le_mul_of_nonneg_left ht hd.le
  rw [stft_eq', (rapOp_SFT.innerOp.rapid (rapid_pw hφ hf)).spn_smul]
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  refine (rapOp_SFT.spn_innerOp hC.le h (rapid_pw hφ hf)).trans ?_
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  simp only [mul_assoc]
  exact le_rfl

omit [SchAPI] [BorelSpace E] [CartesianVol E] in
theorem stft_smul (φ f : E → ℂ) (c : ℂ) : stft φ (c • f) = c • stft φ f :=
  funext fun _ ↦ ip2_smul_right ..

theorem rapOp_stft (hφ : Rapid φ) : RapOp (stft φ) where
  rapid _ hf := hφ.stft hf
  add _ _ hf hg := by
    have := Cartesian.fd E
    exact funext fun Z ↦ (hφ.disp Z).ip2_add_right hf hg
  smul r f _ := by simpa using stft_smul φ f (r:ℂ)
  bound k := by
    obtain ⟨C,_,h⟩ := spn_stft_est E k
    exact ⟨_, max 1 _, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun f hf ↦
      (h hφ hf).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (spn_nonneg ..))⟩

end Window

/-! ## Synthesis -/

section Synth

omit [BorelSpace E] [CartesianVol E] in
private theorem stftSynth_def (φ : E → ℂ) (b : E × E → ℂ) :
    stftSynth φ b = (sftConst E ^ 2 : ℝ) •
      (fun x ↦ ∫ Z, (b Z • disp Z φ) x) := by
  funext x
  rw [stftSynth, Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]
  rfl

private def floorD (Z : E × E) : ℝ :=
  ((1 + ‖Z‖) ^ (2 * Module.finrank ℝ E + 1))⁻¹

private theorem floorD_int : Integrable (floorD (E:=E)) := by
  have := Cartesian.fd E
  have hd : (Module.finrank ℝ (E × E) : ℝ) < ↑(2 * Module.finrank ℝ E + 1 : ℕ) := by
    rw [Module.finrank_prod]
    exact_mod_cast (by omega : _ + _ < 2 * Module.finrank ℝ E + 1)
  refine (integrable_one_add_norm hd).congr (.of_forall fun Z ↦ ?_)
  change (1 + ‖Z‖) ^ _ = _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

variable [SchAPI] {φ : E → ℂ} {b : E × E → ℂ}

omit [MeasureSpace E] [BorelSpace E] [CartesianVol E] in
private theorem synth_bd (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃φ : E → ℂ⦄, Rapid φ →
      ∀ ⦃b : E × E → ℂ⦄ ⦃R⦄,
      (∀ Z, (1 + ‖Z‖) ^ (2*k + 2 * Module.finrank ℝ E + 1) * ‖b Z‖ ≤ R) →
      ∀ Z, spn k (b Z • disp Z φ) ≤ C * spn k φ * R * floorD Z := by
  obtain ⟨C,hC,h⟩ := spn_disp_est E k
  refine ⟨C,hC,fun φ hφ b R hb Z ↦ ?_⟩
  rw [(hφ.disp Z).spn_smul, floorD, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖b Z‖ * (C * (1 + ‖Z‖) ^ (2*k) * spn k φ) *
        (1 + ‖Z‖) ^ (2 * Module.finrank ℝ E + 1) := by
          gcongr
          exact h _ hφ
    _ ≤ _ := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb Z) (by positivity))
        rw [add_assoc (2*k), pow_add _ (2*k)]
        exact le_of_eq (by ring)

theorem rapInt_disp (hφ : Rapid φ) (hb : STFTRapid b) :
    RapInt (fun Z ↦ b Z • disp Z φ) volume where
  rapid := .of_forall fun Z ↦ (hφ.disp Z).smul _
  meas x := by
    have := Cartesian.fd E
    have h : Continuous (fun Z ↦ disp Z φ x) :=
      continuous_iff_continuousAt.mpr fun Z ↦ (rapAt_disp hφ Z).continuous.tendsto_apply _
    exact (hb.continuous.mul h).aestronglyMeasurable
  bound k := by
    obtain ⟨C,_,h⟩ := synth_bd (E:=E) k
    obtain ⟨R,hR⟩ := hb.decay (2*k + 2 * Module.finrank ℝ E + 1)
    exact ⟨_, floorD_int.const_mul _, .of_forall (h hφ hR)⟩

theorem rapid_stftSynth (hφ : Rapid φ) (hb : STFTRapid b) : Rapid (stftSynth φ b) := by
  have := Cartesian.fd E
  rw [stftSynth_def]
  exact (rapInt_disp hφ hb).rapid_integral.smul _

variable (E) in
theorem spn_stftSynth_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃φ : E → ℂ⦄, Rapid φ →
      ∀ ⦃b : E × E → ℂ⦄, STFTRapid b → ∀ ⦃R⦄,
      (∀ Z, (1 + ‖Z‖) ^ (2*k + 2 * Module.finrank ℝ E + 1) * ‖b Z‖ ≤ R) →
      spn k (stftSynth φ b) ≤ C * spn k φ * R := by
  have := Cartesian.fd E
  obtain ⟨C,hC,h⟩ := synth_bd (E:=E) k
  refine ⟨max 1 (‖sftConst E ^ 2‖ * C * ∫ Z : E × E, floorD Z), by positivity,
    fun φ hφ b hb R hR ↦ ?_⟩
  have hR' : 0 ≤ R := le_trans (by positivity) (hR 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (spn_nonneg ..)) hR')
  have hi := rapInt_disp hφ hb
  rw [stftSynth_def, hi.rapid_integral.spn_smul]
  have hle := (hi.spn_integral k).trans
    (integral_mono (hi.integrable_spn k) (floorD_int.const_mul _) (h hφ hR))
  rw [integral_const_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans (le_of_eq (by ring))

theorem RapObs.stftSynth_eq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {T : (E → ℂ) → G}
    (hT : RapObs T) (hφ : Rapid φ) (hb : STFTRapid b) :
    T (stftSynth φ b) = (sftConst E ^ 2) • ∫ Z, T (b Z • disp Z φ) := by
  have := Cartesian.fd E
  have hi := rapInt_disp hφ hb
  rw [stftSynth_def, hT.smul _ hi.rapid_integral, hT.integral hi]

theorem ip2_stftSynth {f : E → ℂ} (hf : Rapid f) (hφ : Rapid φ) (hb : STFTRapid b) :
    ip2 f (stftSynth φ b) =
      (sftConst E : ℂ) ^ 2 * ip2 (stft φ f) b := by
  have := Cartesian.fd E
  rw [hf.rapObs_ip2.stftSynth_eq hφ hb]
  rw [Complex.real_smul, Complex.ofReal_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards with Z
  rw [ip2_smul_right, stft, ip2_conj, mul_comm]

end Synth

/-! ## Inversion -/

section Inversion
variable [SchAPI] {φ ψ f g : E → ℂ}

private theorem stft_slice (hφ : Rapid φ) (hf : Rapid f)
    (ψ : E → ℂ) (x q : E) :
    (sftConst E : ℂ) ^ 2 * (∫ p, stft φ f (q,p) * disp (q,p) ψ x) =
      (conj (φ (x-q)) * ψ (x-q)) * f x := by
  let w := (2:ℝ)⁻¹ • q
  let u := fun y ↦ pairWin φ f (q,y)
  have hu : Rapid u := (rapid_pw hφ hf).slice q
  have hv : iSFT (SFT u) (x-w) = conj (φ (x-q)) * f x := by
    rw [hu.iSFT_SFT]
    unfold u pairWin
    dsimp only
    rw [show x-w-w = x-q by unfold w; module, sub_add_cancel]
  rw [mul_right_comm (conj _), ← hv, iSFT, SFT, mul_assoc, ← integral_mul_const,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [stft_eq, pairing_neg_left, pairing_comm _ p, Complex.ofReal_neg, neg_mul_neg]
  let r := Complex.exp (Complex.I * pairing p (x-w))
  change _ * ((sftConst E : ℂ)⁻¹ * SFT u p * (r * ψ (x-q))) =
    _ * (r * SFT u p * ψ (x-q))
  rw [sq, mul_assoc, mul_assoc ((sftConst E : ℂ)⁻¹),
    mul_inv_cancel_left₀ (sftConst_ne E), mul_left_comm _ r, ← mul_assoc r]

theorem stftSynth_stft (hφ : Rapid φ) (hψ : Rapid ψ) (hf : Rapid f) :
    stftSynth ψ (stft φ f) = ip2 φ ψ • f := by
  have := Cartesian.fd E
  funext x
  have hi : Integrable (fun Z ↦ stft φ f Z * disp Z ψ x) :=
    (rapInt_disp hψ (hφ.stft hf).stftRapid).integrable_apply _
  rw [stftSynth, Measure.volume_eq_prod, integral_prod _ hi, ← integral_const_mul]
  simp_rw [stft_slice hφ hf]
  rw [integral_mul_const, Pi.smul_apply, smul_eq_mul,
    integral_sub_left_eq_self (fun y ↦ conj (φ y) * ψ y)]
  rfl

theorem ip2_stft (hφ : Rapid φ) (hψ : Rapid ψ) (hf : Rapid f) (hg : Rapid g) :
    (sftConst E : ℂ) ^ 2 * ip2 (stft φ f) (stft ψ g) = ip2 ψ φ * ip2 f g := by
  rw [← ip2_stftSynth hf hφ (hψ.stft hg).stftRapid, stftSynth_stft hψ hφ hg, ip2_smul_right]

theorem stft_reconstruct (hφ : Rapid φ) (hn : norm2 φ = 1) (hf : Rapid f) :
    stftSynth φ (stft φ f) = f := by
  rw [stftSynth_stft hφ hφ hf, ip2_self, hn, one_pow, Complex.ofReal_one, one_smul]

theorem RapObs.ext_disp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {T U : (E → ℂ) → G} (hT : RapObs T) (hU : RapObs U)
    (hφ : Rapid φ) (hn : norm2 φ = 1)
    (h : ∀ (Z : E × E) (c : ℂ), T (c • disp Z φ) = U (c • disp Z φ))
    (hf : Rapid f) : T f = U f := by
  have hb := (hφ.stft hf).stftRapid
  rw [← stft_reconstruct hφ hn hf, hT.stftSynth_eq hφ hb, hU.stftSynth_eq hφ hb]
  simp_rw [h]

end Inversion

/-! ## Wigner -/

section Wigner

/-- Displaced-parity formula. -/
theorem wigner_eq (f g : E → ℂ) (Z : E × E) :
    wigner f g Z = (π : ℂ)⁻¹ ^ Module.finrank ℝ E *
      ip2 g (disp ((2:ℝ) • Z) (fun x ↦ f (-x))) := by
  have := Cartesian.fd E
  let d := Module.finrank ℝ E
  have hc : (π : ℂ)⁻¹ ^ d = (sftConst E : ℂ)^2 * ↑((2:ℝ)^d) := by
    norm_cast
    push_cast
    change π⁻¹ ^ d = ((Real.sqrt (2*π))⁻¹ ^ d)^2 * 2^d
    rw [pow_right_comm, inv_pow _ 2, Real.sq_sqrt (by positivity), ← mul_pow]
    congr 1
    field_simp
  rw [wigner, SFT, hc, ← mul_assoc, ← sq, mul_assoc, ip2]
  congr 1
  symm
  rw [← Complex.real_smul, ← integral_sub_left_eq_self _ _ Z.1,
    ← Measure.integral_comp_inv_smul_of_nonneg _ _ (show (0:ℝ) ≤ 2 from by norm_num)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [disp, Prod.smul_fst, Prod.smul_snd]
  rw [show -(Z.1 - (2:ℝ)⁻¹ • x - (2:ℝ) • Z.1) = Z.1 + (2:ℝ)⁻¹ • x by module,
    mul_left_comm]
  congr 2
  simp only [pairing_sub_right, pairing_smul, smul_pairing]
  push_cast
  ring

theorem wigner_stft (f g : E → ℂ) (Z : E × E) :
    wigner f g Z = (π : ℂ)⁻¹ ^ Module.finrank ℝ E *
      stft g (fun x ↦ f (-x)) ((-2:ℝ) • Z) := by
  rw [wigner_eq, stft, ip2_disp_left, neg_smul, neg_neg]

theorem wigner_conj (f g : E → ℂ) (Z : E × E) :
    conj (wigner f g Z) = wigner g f Z := by
  simp only [wigner_eq, map_mul, map_pow, map_inv₀, Complex.conj_ofReal, ip2_conj, ip2_disp_left]
  congr 1
  rw [ip2, ip2]
  symm
  have := Cartesian.fd E
  rw [← integral_neg_eq_self]
  simp only [disp_reflect, neg_neg]

theorem wigner_smul_left (f g : E → ℂ) (c : ℂ) :
    wigner (c • f) g = c • wigner f g := by
  funext Z
  rw [wigner_stft, show (fun x ↦ (c • f) (-x)) = c • (fun x ↦ f (-x)) from rfl,
    stft_smul, Pi.smul_apply, Pi.smul_apply, wigner_stft]
  exact mul_left_comm ..

theorem wigner_smul_right (f g : E → ℂ) (c : ℂ) :
    wigner f (c • g) = conj c • wigner f g := by
  funext Z
  rw [wigner_eq, ip2_smul_left, Pi.smul_apply, wigner_eq]
  exact mul_left_comm ..

/-- Wigner covariance from intertwining. Usually M will be linear symplectic. -/
theorem wigner_cov {T : (E → ℂ) → E → ℂ} {M : E × E → E × E}
    (hip : ∀ ⦃f g⦄, Rapid f → Rapid g → ip2 (T f) (T g) = ip2 f g)
    (href : ∀ ⦃f⦄, Rapid f → T (fun x ↦ f (-x)) = fun x ↦ T f (-x))
    (hc : ∀ ⦃f⦄, Rapid f → ∀ Z, T (disp Z f) = disp (M Z) (T f))
    (hM : ∀ Z, M ((2:ℝ) • Z) = (2:ℝ) • M Z)
    [SchAPI] {f g : E → ℂ} (hf : Rapid f) (hg : Rapid g) (Z : E × E) :
    wigner (T f) (T g) (M Z) = wigner f g Z := by
  rw [wigner_eq, wigner_eq, ← href hf, ← hM, ← hc hf.reflect, hip hg (hf.reflect.disp _)]

omit [BorelSpace E] [CartesianVol E] in
theorem wigner_disp (f g : E → ℂ) (Z W : E × E) :
    wigner (disp Z f) (disp Z g) (W+Z) = wigner f g W := by
  simp only [wigner, SFT]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  simp only [disp, Prod.fst_add, Prod.snd_add, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal]
  rw [show W.1 + Z.1 - (2:ℝ)⁻¹ • x - Z.1 = W.1 - (2:ℝ)⁻¹ • x by abel,
    show W.1 + Z.1 + (2:ℝ)⁻¹ • x - Z.1 = W.1 + (2:ℝ)⁻¹ • x by abel,
    mul_mul_mul_comm, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [add_pairing, pairing_add, pairing_sub_right, pairing_smul]
  push_cast
  ring

private def negDbl (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] : G ≃L[ℝ] G where
  toFun x := (-2:ℝ) • x
  invFun x := (-2:ℝ)⁻¹ • x
  left_inv _ := inv_smul_smul₀ (by norm_num) _
  right_inv _ := smul_inv_smul₀ (by norm_num) _
  map_add' _ _ := smul_add ..
  map_smul' _ _ := smul_comm ..
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem wig_def (f g : E → ℂ) :
    wigner f g = ((π : ℂ)⁻¹ ^ Module.finrank ℝ E) •
      (fun Z ↦ stft g (fun x ↦ f (-x)) (negDbl (E × E) Z)) :=
  funext fun Z ↦ wigner_stft f g Z

variable [SchAPI] {f g h : E → ℂ}

protected theorem Rapid.wigner (hf : Rapid f) (hg : Rapid g) : Rapid (wigner f g) := by
  rw [wig_def]
  exact ((hg.stft hf.reflect).compCLE _).smul _

variable (E) in
theorem spn_wigner_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f g : E → ℂ⦄, Rapid f → Rapid g →
      spn k (wigner f g) ≤
        C * spn (2*k + Module.finrank ℝ E + 1) f * spn (2*k + Module.finrank ℝ E + 1) g := by
  obtain ⟨C,hC,h⟩ := spn_stft_est E k
  let L := negDbl (E × E)
  let D : ℝ := max 1 ‖L.symm.toContinuousLinearMap‖ ^ k *
      max 1 ‖L.toContinuousLinearMap‖ ^ k
  have hD : 0 < D := by unfold D; positivity
  let c := (π : ℂ)⁻¹ ^ Module.finrank ℝ E
  have hc : 0 < ‖c‖ := by
    rw [norm_pos_iff]
    exact pow_ne_zero _ (inv_ne_zero (by exact_mod_cast Real.pi_ne_zero))
  refine ⟨‖c‖ * D * C, by positivity, fun f g hf hg ↦ ?_⟩
  have hr := hg.stft hf.reflect
  have ha := h hg hf.reflect
  rw [hf.spn_reflect] at ha
  rw [wig_def, (hr.compCLE L).spn_smul]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((hr.spn_compCLE L k).trans (mul_le_mul_of_nonneg_left ha hD.le)) hc.le) ?_
  exact le_of_eq (by unfold D; ring)

theorem wigner_add_left (hf : Rapid f) (hg : Rapid g) (hh : Rapid h) :
    wigner (f+g) h = wigner f h + wigner g h := by
  funext Z
  simp only [wigner_stft, Pi.add_apply]
  rw [← mul_add, show (fun x ↦ f (-x) + g (-x)) =
    (fun x ↦ f (-x)) + (fun x ↦ g (-x)) from rfl, (rapOp_stft hh).add hf.reflect hg.reflect]
  rfl

theorem wigner_add_right (hf : Rapid f) (hg : Rapid g) (hh : Rapid h) :
    wigner f (g+h) = wigner f g + wigner f h := by
  funext Z
  rw [← wigner_conj, wigner_add_left hg hh hf, Pi.add_apply, map_add,
    wigner_conj, wigner_conj, Pi.add_apply]

theorem wigner_SFT (hf : Rapid f) (hg : Rapid g) (Z : E × E) :
    wigner (SFT f) (SFT g) (Z.2, -Z.1) = wigner f g Z := by
  refine wigner_cov (M := fun W ↦ (W.2,-W.1)) (fun _ _ ↦ Rapid.ip2_SFT)
    (fun a ha ↦ ?_) (fun _ ↦ Rapid.SFT_disp) (by simp) hf hg Z
  rw [← ha.SFT_SFT, ha.sft.SFT_SFT]

theorem wigner_dispChirp (hf : Rapid f) (hg : Rapid g)
    (H : E →L[ℝ] E) (hH : ∀ x y, pairing (H x) y = pairing (H y) x) (Z : E × E) :
    wigner (dispChirp H f) (dispChirp H g) (Z.1,Z.2 + H Z.1) = wigner f g Z := by
  refine wigner_cov (M := fun W ↦ (W.1,W.2 + H W.1))
    (fun _ _ _ _ ↦ ip2_dispChirp ..) (fun a _ ↦ ?_)
    (fun _ _ W ↦ dispChirp_disp W H hH _) (by simp [smul_add]) hf hg Z
  funext x
  simp only [dispChirp, map_neg, pairing_neg_left, pairing_neg_right, neg_neg]

theorem wigner_marginal (hf : Rapid f) (hg : Rapid g) (x : E) :
    (∫ ξ, wigner f g (x, ξ)) = conj (g x) * f x := by
  have hu := (rapid_pw hg hf).slice' x
  let u := fun t ↦ pairWin g f (t,x)
  change (∫ ξ, (sftConst E : ℂ) * SFT u ξ) = _
  calc
    _ = iSFT (SFT u) 0 := by
      rw [integral_const_mul, iSFT, SFT]
      simp
    _ = u 0 := congrFun hu.iSFT_SFT 0
    _ = _ := by simp [u, pairWin]

theorem wigner_marginal_momentum (hf : Rapid f) (hg : Rapid g) (ξ : E) :
    (∫ x, wigner f g (x, ξ)) = conj (SFT g ξ) * SFT f ξ := by
  have := Cartesian.fd E
  simp_rw [← wigner_marginal hf.sft hg.sft]
  simp_rw [← wigner_SFT hf hg]
  exact integral_neg_eq_self (fun x ↦ wigner (SFT f) (SFT g) (ξ,x)) _

theorem integral_wigner (hf : Rapid f) (hg : Rapid g) :
    (∫ Z, wigner f g Z) = ip2 g f := by
  have := Cartesian.fd E
  rw [Measure.volume_eq_prod, integral_prod _ (hf.wigner hg).integrable]
  simp_rw [wigner_marginal hf hg]
  rfl

end Wigner

/-! ## Gaussian window -/

theorem norm_iter_cexp_le (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp z‖ ≤ ‖Complex.exp z‖ := by
  induction n with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ n ih =>
    let L := ContinuousLinearMap.mul ℝ ℂ
    have eq : fderiv ℝ Complex.exp = L ∘ Complex.exp := by
      funext x
      rw [((Complex.hasDerivAt_exp x).hasFDerivAt.restrictScalars ℝ).fderiv]
      ext1 y
      exact mul_comm y _
    rw [← norm_iteratedFDeriv_fderiv, eq]
    refine (L.norm_iteratedFDeriv_comp_left Complex.contDiff_exp.contDiffAt le_rfl).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ..)).trans ih

section Exp
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℂ}

theorem norm_iter_cexp_comp {n : ℕ} (hf : ContDiff ℝ n f) (x : V)
    {D : ℝ} (h : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun y ↦ Complex.exp (f y)) x‖ ≤
      n.factorial * ‖Complex.exp (f x)‖ * D ^ n :=
  norm_iteratedFDeriv_comp_le Complex.contDiff_exp hf le_rfl x (fun _ _ ↦ norm_iter_cexp_le ..) h

theorem rapid_cexp (hf : f.HasTemperateGrowth)
    (decay : ∀ k : ℕ, ∃ C : ℝ, ∀ x, (1 + ‖x‖)^k * Real.exp (f x).re ≤ C) :
    Rapid (fun x ↦ Complex.exp (f x)) where
  smooth := hf.1.cexp
  decay n := by
    obtain ⟨k,C,hC,h⟩ := hf.norm_iteratedFDeriv_le_uniform n
    obtain ⟨A,hA⟩ := decay (n + k*n)
    refine ⟨n.factorial * (C+1)^n * A, fun i hi x ↦ ?_⟩
    have hx : 1 ≤ 1 + ‖x‖ := by simp
    have hx' : 1 ≤ (C+1) * (1 + ‖x‖)^k :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hC) (one_le_pow₀ hx)
    calc
      _ ≤ (1 + ‖x‖)^n * (i.factorial * ‖Complex.exp (f x)‖ * ((C+1) * (1 + ‖x‖)^k)^i) := by
        gcongr
        refine norm_iter_cexp_comp (hf.1.of_le (by exact_mod_cast le_top)) _ fun j hj hj' ↦ ?_
        refine (h j (hj'.trans hi) x).trans (le_trans ?_ (pow_le_pow_right₀ hx' hj))
        rw [pow_one]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ ≤ (1 + ‖x‖)^n * (n.factorial * ‖Complex.exp (f x)‖ * ((C+1) * (1 + ‖x‖)^k)^n) := by
        gcongr
      _ ≤ _ := by
        rw [Complex.norm_exp]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA x) (by positivity))
        exact le_of_eq (by rw [mul_pow]; ring)

theorem rapid_cexp_of_coercive (hf : f.HasTemperateGrowth) {c : ℝ} (hc : 0 < c)
    {b : ℝ} (h : ∀ x, (f x).re ≤ b - c * ‖x‖) :
    Rapid (fun x ↦ Complex.exp (f x)) := by
  refine rapid_cexp hf fun k ↦ ⟨k.factorial / c^k * Real.exp (b+c), fun x ↦ ?_⟩
  have hp : (1 + ‖x‖)^k ≤ k.factorial / c^k * Real.exp (c * (1 + ‖x‖)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (c^k), ← mul_pow,
      mul_comm (k.factorial : ℝ), ← div_le_iff₀ (by positivity)]
    exact Real.pow_div_factorial_le_exp _ (by positivity) k
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr 2
  linarith only [h x]

variable [Cartesian V]

variable (V) in
theorem exists_mul_norm_sq_le_pairing :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, c * ‖x‖^2 ≤ pairing x x := by
  let D := ‖(Cartesian.coords (E:=V)).symm.toContinuousLinearMap‖
  have hd : 0 ≤ D := norm_nonneg _
  refine ⟨((D+1)^2)⁻¹, by positivity, fun x ↦ ?_⟩
  let y := Cartesian.coords x
  have hx : ‖x‖ ≤ D * ‖y‖ := by
    simpa only [y, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      (Cartesian.coords (E:=V)).symm.toContinuousLinearMap.le_opNorm y
  have hy : ‖y‖ ≤ Real.sqrt (pairing x x) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, sq, pairing_eq]
    exact Finset.single_le_sum (f := fun j ↦ y j * y j) (fun _ _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ((D+1) * Real.sqrt (pairing x x))^2 := by
      gcongr 1
      refine hx.trans ?_
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by rw [mul_pow, Real.sq_sqrt (pairing_nonneg x)]

theorem rapid_gaussian_add {a : ℂ} (ha : 0 < a.re) (L : V →L[ℝ] ℂ) :
    Rapid (fun x ↦ Complex.exp (-a * pairing x x + L x)) := by
  obtain ⟨c,hc,h⟩ := exists_mul_norm_sq_le_pairing V
  refine rapid_cexp_of_coercive ?_ zero_lt_one (b := (‖L‖+1)^2 / (4*a.re*c)) fun x ↦ ?_
  · have hq := Complex.ofRealCLM.hasTemperateGrowth.comp
      ((pairingL (E:=V)).bilinear_hasTemperateGrowth .id' .id')
    exact ((Function.HasTemperateGrowth.const (-a)).mul hq).add L.hasTemperateGrowth
  · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hr := (Complex.re_le_norm _).trans (L.le_opNorm x)
    have hle := mul_le_mul_of_nonneg_left (h x) ha.le
    refine le_trans (b := -a.re*c*‖x‖^2 + ‖L‖ * ‖x‖) (by linarith only [hle,hr]) ?_
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (2*a.re*c*‖x‖ - (‖L‖+1))]

theorem rapid_gaussian {a : ℂ} (ha : 0 < a.re) :
    Rapid (fun x : V ↦ Complex.exp (-a * pairing x x)) := by
  simpa using rapid_gaussian_add ha (0 : V →L[ℝ] ℂ)

theorem rapid_oscVac : Rapid (oscVac : V → ℂ) := by
  unfold oscVac
  simp only [div_eq_inv_mul, mul_neg, ← neg_mul]
  exact (rapid_gaussian (V:=V) (a := (2:ℂ)⁻¹) (by norm_num)).smul
    ((Real.sqrt (Real.sqrt π) : ℂ)⁻¹ ^ Module.finrank ℝ V)

@[simp] theorem oscVac_neg (x : V) : oscVac (-x) = oscVac x := by
  simp [oscVac, pairing_neg_left, pairing_neg_right]

@[simp] theorem conj_oscVac (x : V) : conj (oscVac x) = oscVac x := by
  simp [oscVac, ← Complex.exp_conj, map_ofNat]

theorem hasFDerivAt_pairing_self (x : V) :
    HasFDerivAt (fun y ↦ pairing y y) ((2:ℝ) • pairingL x) x := by
  convert! (pairingL.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x) using 1
  ext1 y
  simp [pairing_comm y x, two_mul]

theorem fderiv_oscVac (x v : V) :
    fderiv ℝ oscVac x v = -(pairing v x : ℂ) * oscVac x := by
  have hp := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_pairing_self x)
  have h := (hp.neg.const_mul (2:ℂ)⁻¹).cexp.const_mul
    ((Real.sqrt (Real.sqrt π) : ℂ)⁻¹ ^ Module.finrank ℝ V)
  unfold oscVac
  simp only [div_eq_inv_mul]
  erw [h.fderiv]
  simp [pairing_comm v x]
  ring

end Exp

section Gaussian

theorem integral_gaussian_plane {a : ℂ} (ha : 0 < a.re) (p : E) :
    (∫ x, Complex.exp (-a * pairing x x - Complex.I * pairing p x)) =
      (π / a) ^ ((Module.finrank ℝ E : ℂ) / 2) *
        Complex.exp (-(pairing p p : ℂ) / (4*a)) := by
  rw [← (Cartesian.mp_symm E).integral_comp
      Cartesian.coords.symm.toHomeomorph.measurableEmbedding,
    (Cartesian.coords (E:=E)).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp only [pairing_eq, ContinuousLinearEquiv.apply_symm_apply, dotProduct,
    Complex.ofReal_sum, Complex.ofReal_mul]
  simpa only [mul_pow, neg_sq, Complex.I_sq, one_mul, ← sq, Finset.sum_neg_distrib,
      mul_assoc, ← Finset.mul_sum, neg_mul, ← sub_eq_add_neg] using
    GaussianFourier.integral_cexp_neg_mul_sum_add ha
      (fun i ↦ -Complex.I * Cartesian.coords p i)

private theorem cpow_sqrt {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (a : ℂ) ^ ((n : ℂ) / 2) = (Real.sqrt a : ℂ) ^ n := by
  rw [div_eq_mul_inv, Complex.cpow_nat_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow ha]
  simp

theorem SFT_gaussian {a : ℂ} (ha : 0 < a.re) (p : E) :
    SFT (fun x ↦ Complex.exp (-a * pairing x x)) p =
      sftConst E * ((π / a) ^ ((Module.finrank ℝ E : ℂ) / 2) *
        Complex.exp (-(pairing p p : ℂ) / (4*a))) := by
  rw [← integral_gaussian_plane ha, SFT]
  simp only [sub_eq_add_neg, ← neg_mul, add_comm (-a * _), Complex.exp_add]

theorem SFT_oscVac [SchAPI] : SFT (oscVac : E → ℂ) = oscVac := by
  let d := Module.finrank ℝ E
  let g : E → ℂ := fun x ↦ Complex.exp (-(2:ℂ)⁻¹ * pairing x x)
  have h : oscVac = ((Real.sqrt (Real.sqrt π) : ℂ)⁻¹ ^ d) • g := by
    funext x
    rw [oscVac, div_eq_inv_mul, mul_neg, ← neg_mul]
    rfl
  rw [h, SFT_smul]
  congr 1
  funext p
  rw [SFT_gaussian (by norm_num), show (π:ℂ) / 2⁻¹ = ↑(2*π : ℝ) by push_cast; ring,
    cpow_sqrt (by positivity), sftConst, Complex.ofReal_pow, Complex.ofReal_inv, inv_pow,
    inv_mul_cancel_left₀]
  · congr 1
    ring
  · exact_mod_cast (by positivity : Real.sqrt (2*π) ^ Module.finrank ℝ E ≠ 0)

theorem iSFT_oscVac [SchAPI] : iSFT (oscVac : E → ℂ) = oscVac := by
  funext x
  simp only [iSFT, SFT_oscVac, oscVac_neg]

theorem stft_oscVac (Z : E × E) :
    stft oscVac oscVac Z = Complex.exp (-(pairing Z Z : ℂ) / 4) := by
  obtain ⟨q,p⟩ := Z
  let c := (Real.sqrt π : ℂ) ^ Module.finrank ℝ E
  have hc : c ≠ 0 := by
    unfold c
    exact_mod_cast (by positivity : Real.sqrt π ^ Module.finrank ℝ E ≠ 0)
  have hm : ((Real.sqrt (Real.sqrt π) : ℂ)⁻¹ ^ Module.finrank ℝ E)^2 = c⁻¹ := by
    rw [pow_right_comm, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), inv_pow]
  have hi := integral_gaussian_plane (a := 1) (by norm_num) p
  rw [div_one, cpow_sqrt Real.pi_pos.le, mul_one] at hi
  rw [stft_eq, SFT, inv_mul_cancel_left₀ (sftConst_ne E), pairing_prod,
    Complex.ofReal_add, neg_add_rev, add_div, Complex.exp_add]
  symm
  calc
    _ = (c⁻¹ * (c * Complex.exp (-(pairing p p : ℂ)/4))) *
        Complex.exp (-(pairing q q : ℂ)/4) := by rw [inv_mul_cancel_left₀ hc]
    _ = _ := by
      rw [← hi, ← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      rw [conj_oscVac, oscVac, oscVac, mul_mul_mul_comm, ← sq, hm, mul_left_comm _ c⁻¹,
        mul_assoc]
      simp only [← Complex.exp_add]
      congr 2
      simp only [add_pairing, pairing_sub_left, pairing_sub_right, pairing_add,
        smul_pairing, pairing_smul]
      push_cast
      ring

theorem ip2_oscVac : ip2 (oscVac : E → ℂ) oscVac = 1 := by
  simpa [stft] using stft_oscVac (0 : E × E)

theorem norm2_oscVac : norm2 (oscVac : E → ℂ) = 1 := by
  have h := ip2_oscVac (E:=E)
  rw [ip2_self, Complex.ofReal_eq_one] at h
  nlinarith [norm2_nonneg (oscVac : E → ℂ)]

theorem stft_disp (φ f : E → ℂ) (Z W : E × E) :
    stft φ (disp W f) Z =
      Complex.exp (Complex.I * dispPair Z W / 2) * stft φ f (Z-W) := by
  rw [stft, ← ip2_disp (-W), disp_neg_disp, disp_disp, ip2_smul_left, add_comm (-W),
    ← sub_eq_add_neg, ← Complex.exp_conj]
  simp only [map_div₀, map_ofNat, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  have he : dispPair (-W) Z = dispPair Z W := by
    rw [dispPair_comm]
    simp only [dispPair, Prod.fst_neg, Prod.snd_neg, pairing_neg_right, neg_sub_neg, neg_sub]
  rw [he]
  rfl

theorem ip2_disp_oscVac (Z W : E × E) :
    ip2 (disp Z oscVac) (disp W oscVac) =
      Complex.exp (-(pairing (Z-W) (Z-W) : ℂ)/4 + Complex.I * dispPair Z W / 2) := by
  rw [Complex.exp_add, mul_comm, ← stft_oscVac, ← stft_disp]
  rfl

theorem wigner_oscVac (Z : E × E) :
    wigner oscVac oscVac Z = (π : ℂ)⁻¹ ^ Module.finrank ℝ E *
      Complex.exp (-(pairing Z Z : ℂ)) := by
  rw [wigner_stft, show (fun x : E ↦ oscVac (-x)) = oscVac from funext oscVac_neg,
    stft_oscVac, smul_pairing, pairing_smul]
  congr 2
  push_cast
  ring

theorem wigner_disp₂ (f g : E → ℂ) (Z V W : E × E) :
    wigner (disp V f) (disp W g) Z =
      Complex.exp (Complex.I * (dispPair Z (V-W) + (dispPair V W : ℂ) / 2)) *
        wigner f g (Z - (2:ℝ)⁻¹ • (V+W)) := by
  have hr : (fun x ↦ disp V f (-x)) = disp (-V) (fun x ↦ f (-x)) := by
    rw [disp_reflect, neg_neg]
  rw [wigner_eq, wigner_eq, hr, ip2_disp_left, disp_disp (-W),
    ip2_smul_right, disp_disp, ip2_smul_right, ← mul_assoc (Complex.exp _), ← Complex.exp_add,
    show -W + (2:ℝ) • Z + -V = (2:ℝ) • (Z - (2:ℝ)⁻¹ • (V+W)) by module, mul_left_comm]
  congr 2
  simp only [dispPair, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_pairing, pairing_sub_right, smul_pairing,
    pairing_smul, pairing_neg_left, pairing_neg_right]
  simp only [pairing_comm]
  push_cast
  ring

end Gaussian

/-! ## Linear changes and products -/

theorem integral_compCLE {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E ≃L[ℝ] E) (f : E → F) :
    (∫ x, f (A x)) = |LinearMap.det A.toLinearMap|⁻¹ • ∫ x, f x := by
  have := Cartesian.fd E
  have hd : LinearMap.det A.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hm : MeasurableEmbedding A.toLinearMap := A.toHomeomorph.measurableEmbedding
  change (∫ x, f (A.toLinearMap x)) = _
  rw [← hm.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

theorem ip2_compCLE (A : E ≃L[ℝ] E) (f g : E → ℂ) :
    ip2 (fun x ↦ f (A x)) (fun x ↦ g (A x)) =
      |LinearMap.det A.toLinearMap|⁻¹ • ip2 f g :=
  integral_compCLE A (fun x ↦ conj (f x) * g x)

theorem wigner_pre (A : E ≃L[ℝ] E) (B : E →L[ℝ] E)
    (h : ∀ x y, pairing (B x) (A y) = pairing x y) (f g : E → ℂ) (Z : E × E) :
    wigner (fun x ↦ f (A x)) (fun x ↦ g (A x)) Z =
      |LinearMap.det A.toLinearMap|⁻¹ • wigner f g (A Z.1, B Z.2) := by
  rw [wigner_eq, wigner_eq]
  simp only [map_neg]
  rw [← mul_smul_comm, ← ip2_compCLE]
  congr 2
  simpa using disp_pre ((2:ℝ) • Z) A.toContinuousLinearMap B h (fun x ↦ f (-x))

section Tensor

theorem ip2_tensor {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume (α:=X))] [SFinite (volume (α:=Y))]
    (f g : X → ℂ) (h k : Y → ℂ) :
    ip2 (fun z : X × Y ↦ f z.1 * h z.2) (fun z ↦ g z.1 * k z.2) = ip2 f g * ip2 h k := by
  unfold ip2
  rw [Measure.volume_eq_prod, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul, mul_mul_mul_comm]

theorem norm2_tensor {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume (α:=X))] [SFinite (volume (α:=Y))]
    (f : X → ℂ) (g : Y → ℂ) :
    norm2 (fun z : X × Y ↦ f z.1 * g z.2) = norm2 f * norm2 g := by
  unfold norm2
  simp only [Measure.volume_eq_prod, norm_mul, mul_pow]
  rw [integral_prod_mul (fun x ↦ ‖f x‖^2) (fun y ↦ ‖g y‖^2), Real.sqrt_mul]
  positivity

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Cartesian F]

omit [MeasureSpace E] [BorelSpace E] [CartesianVol E] in
theorem oscVac_tensor : oscVac = fun z : E × F ↦ oscVac z.1 * oscVac z.2 := by
  have := Cartesian.fd E
  have := Cartesian.fd F
  funext z
  simp only [oscVac, pairing_prod, Module.finrank_prod, Complex.ofReal_add, neg_add_rev,
    add_div, pow_add, Complex.exp_add]
  ring

omit [MeasureSpace E] [BorelSpace E] [CartesianVol E] in
theorem disp_tensor (f : E → ℂ) (g : F → ℂ) (Z : (E × F) × (E × F)) :
    disp Z (fun z ↦ f z.1 * g z.2) =
      fun z ↦ disp (Z.1.1,Z.2.1) f z.1 * disp (Z.1.2,Z.2.2) g z.2 := by
  funext z
  simp only [disp, pairing_prod, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  exact mul_mul_mul_comm ..

variable [MeasureSpace F] [BorelSpace F] [CartesianVol F]
  (φ f : E → ℂ) (ψ g : F → ℂ) (Z : (E × F) × (E × F))

theorem stft_tensor :
    stft (fun z ↦ φ z.1 * ψ z.2) (fun z ↦ f z.1 * g z.2) Z =
      stft φ f (Z.1.1,Z.2.1) * stft ψ g (Z.1.2,Z.2.2) := by
  have := Cartesian.fd E
  have := Cartesian.fd F
  simp only [stft, disp_tensor, ip2_tensor]

theorem wigner_tensor :
    wigner (fun z ↦ φ z.1 * ψ z.2) (fun z ↦ f z.1 * g z.2) Z =
      wigner φ f (Z.1.1,Z.2.1) * wigner ψ g (Z.1.2,Z.2.2) := by
  have := Cartesian.fd E
  have := Cartesian.fd F
  simp only [wigner_stft, Module.finrank_prod, pow_add, Prod.fst_neg, Prod.snd_neg]
  rw [stft_tensor f (fun x ↦ φ (-x)) g (fun y ↦ ψ (-y)), mul_mul_mul_comm]
  rfl

end Tensor

/-! ## Reconstruction estimates -/

omit [BorelSpace E] [CartesianVol E] in
theorem stftSynth_smul (φ : E → ℂ) (b : E × E → ℂ) (c : ℂ) :
    stftSynth φ (c • b) = c • stftSynth φ b := by
  funext x
  simp only [stftSynth, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  exact mul_left_comm ..

variable [SchAPI] {φ f : E → ℂ} {b d : E × E → ℂ}

theorem stftSynth_add (hφ : Rapid φ) (hb : STFTRapid b) (hd : STFTRapid d) :
    stftSynth φ (b+d) = stftSynth φ b + stftSynth φ d := by
  funext x
  simp only [stftSynth, Pi.add_apply, add_mul, ← mul_add]
  congr 1
  exact integral_add ((rapInt_disp hφ hb).integrable_apply x)
    ((rapInt_disp hφ hd).integrable_apply x)

theorem rapOp_stftSynth (hφ : Rapid φ) : RapOp (stftSynth φ) := by
  refine .of_bound (fun _ hb ↦ rapid_stftSynth hφ hb.stftRapid)
    (fun _ _ hb hd ↦ stftSynth_add hφ hb.stftRapid hd.stftRapid)
    (fun c b _ ↦ by simpa using stftSynth_smul φ b (c:ℂ)) fun k ↦ ?_
  obtain ⟨C,_,h⟩ := spn_stftSynth_est E k
  exact ⟨_, _, fun _ hb ↦ h hφ hb.stftRapid (hb.norm_bound _)⟩

theorem stft_reconstruct_oscVac (hf : Rapid f) :
    stftSynth oscVac (stft oscVac f) = f :=
  stft_reconstruct rapid_oscVac norm2_oscVac hf

theorem spn_from_stft_est (hφ : Rapid φ) (hn : norm2 φ = 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ∀ ⦃R⦄,
      (∀ Z, (1 + ‖Z‖) ^ (2*k + 2 * Module.finrank ℝ E + 1) * ‖stft φ f Z‖ ≤ R) →
      spn k f ≤ C * R := by
  obtain ⟨C,_,h⟩ := spn_stftSynth_est E k
  refine ⟨max 1 (C * spn k φ), by positivity, fun f hf R hR ↦ ?_⟩
  rw [← stft_reconstruct hφ hn hf]
  exact (h hφ (hφ.stft hf).stftRapid hR).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (le_trans (by positivity) (hR 0)))

theorem RapOp.ext_disp {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {T U : (E → ℂ) → G → H} (hT : RapOp T) (hU : RapOp U)
    (hφ : Rapid φ) (hn : norm2 φ = 1)
    (h : ∀ (Z : E × E) (c : ℂ), T (c • disp Z φ) = U (c • disp Z φ))
    (hf : Rapid f) : T f = U f := by
  funext x
  exact ((rapObs_eval x).comp hT).ext_disp ((rapObs_eval x).comp hU) hφ hn
    (fun Z c ↦ congrFun (h Z c) x) hf

end

/-! ## Compact rotations

The vacuum-preserving convention, i.e. no half-determinant phase.
-/

open MeasureTheory
open scoped FastInstances FastInstances.Normed CartVolume

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Cartesian E]

structure PairIsom (F : E → E) : Prop where
  pair (x y : E) : pairing (F x) (F y) = pairing x y

namespace PairIsom
variable {F : E → E} (h : PairIsom F)
include h

theorem zero : F 0 = 0 := by
  rw [← pairing_self_eq_zero, h.pair, pairing_zero]

theorem add (x y : E) : F (x+y) = F x + F y := by
  rw [← sub_eq_zero, ← pairing_self_eq_zero]
  simp only [pairing_sub_left, pairing_sub_right, add_pairing, pairing_add, h.pair]
  ring

theorem smul (c : ℝ) (x : E) : F (c • x) = c • F x := by
  rw [← sub_eq_zero, ← pairing_self_eq_zero]
  simp only [pairing_sub_left, pairing_sub_right, smul_pairing, pairing_smul, h.pair]
  ring

theorem injective : Function.Injective F := by
  rintro x y he
  rw [← sub_eq_zero, ← pairing_self_eq_zero]
  rw [pairing_sub_left, ← h.pair x, ← h.pair y, he, sub_self]

def cle : E ≃L[ℝ] E :=
  have := Cartesian.fd E
  (LinearEquiv.ofInjectiveEndo
    { toFun := F, map_add' := h.add, map_smul' := h.smul }
    h.injective).toContinuousLinearEquiv

@[simp] theorem cle_apply (x : E) : h.cle x = F x := rfl

theorem surjective : Function.Surjective F := h.cle.surjective

theorem neg (x : E) : F (-x) = -F x := map_neg h.cle x

theorem sub (x y : E) : F (x-y) = F x - F y := map_sub h.cle x y

theorem inv_apply (x : E) : Function.invFun F (F x) = x :=
  Function.leftInverse_invFun h.injective x

theorem apply_inv (x : E) : F (Function.invFun F x) = x :=
  Function.rightInverse_invFun h.surjective x

theorem inv : PairIsom (Function.invFun F) where
  pair x y := by rw [← h.pair, h.apply_inv, h.apply_inv]

theorem rapOp [SchAPI] : RapOp (fun (f : E → ℂ) x ↦ f (F x)) :=
  rapOp_compCLE h.cle

variable [MeasureSpace E] [BorelSpace E] [CartesianVol E]

theorem abs_det : |LinearMap.det h.cle.toLinearMap| = 1 := by
  have hv : (fun x ↦ oscVac (h.cle x)) = oscVac := by
    funext x
    simp only [oscVac, cle_apply, h.pair]
  have hip := ip2_compCLE h.cle oscVac oscVac
  rw [hv, ip2_oscVac, Complex.real_smul, mul_one] at hip
  simpa using hip.symm

theorem volume_preserving : MeasurePreserving F volume volume where
  measurable := h.cle.continuous.measurable
  map_eq := by
    have := Cartesian.fd E
    have hd : LinearMap.det h.cle.toLinearMap ≠ 0 := abs_ne_zero.mp (by rw [h.abs_det]; simp)
    change Measure.map h.cle.toLinearMap volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd, abs_inv, h.abs_det]
    simp

theorem integral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) :
    (∫ x, f (F x)) = ∫ x, f x :=
  h.volume_preserving.integral_comp h.cle.toHomeomorph.measurableEmbedding _

theorem ip (f g : E → ℂ) :
    ip2 (fun x ↦ f (F x)) (fun x ↦ g (F x)) = ip2 f g :=
  h.integral (fun x ↦ starRingEnd ℂ (f x) * g x)

end PairIsom

variable (E) in
theorem pairIsom_bounded :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃F : E → E⦄, PairIsom F → ∀ x, ‖F x‖ ≤ C * ‖x‖ := by
  obtain ⟨c,hc,h⟩ := exists_mul_norm_sq_le_pairing E
  let d := ‖pairingL (E:=E)‖
  refine ⟨max 1 (Real.sqrt (d/c)), le_max_left .., fun F hF x ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg x),
    ← Real.sqrt_mul (by unfold d; positivity : 0 ≤ d/c)]
  apply Real.le_sqrt_of_sq_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  refine (h _).trans ?_
  rw [hF.pair, sq, ← mul_assoc]
  exact (le_abs_self _).trans (pairingL.le_opNorm₂ x x)

structure PhaseRotation (M : E × E → E × E) : Prop extends PairIsom M where
  skew (Z W : E × E) : dispPair (M Z) (M W) = dispPair Z W

variable [MeasureSpace E]

def mpCompact (M : E × E → E × E) (f : E → ℂ) : E → ℂ :=
  stftSynth oscVac (fun Z ↦ stft oscVac f (Function.invFun M Z))

theorem mpCompact_smul (M : E × E → E × E) (c : ℂ) (f : E → ℂ) :
    mpCompact M (c • f) = c • mpCompact M f := by
  unfold mpCompact
  rw [stft_smul, ← stftSynth_smul]
  rfl

variable [BorelSpace E] [CartesianVol E] [SchAPI] {f g : E → ℂ}

theorem vac_ext (hf : Rapid f) (hg : Rapid g)
    (h : ∀ Z, stft oscVac f Z = stft oscVac g Z) : f = g := by
  rw [← stft_reconstruct_oscVac hf, funext h, stft_reconstruct_oscVac hg]

namespace PhaseRotation
variable {M : E × E → E × E} (h : PhaseRotation M)
include h

theorem rapOp_mp : RapOp (mpCompact M) :=
  (rapOp_stftSynth rapid_oscVac).comp (h.inv.rapOp.comp (rapOp_stft rapid_oscVac))

theorem rapid_mp (hf : Rapid f) : Rapid (mpCompact M f) :=
  h.rapOp_mp.rapid hf

omit [SchAPI] in
private theorem vac_d (Z W : E × E) :
    stft oscVac (disp (M Z) oscVac) (M W) = stft oscVac (disp Z oscVac) W := by
  simp only [stft, ip2_disp_oscVac, ← h.sub, h.pair, h.skew]

theorem mp_coherent (Z : E × E) :
    mpCompact M (disp Z oscVac) = disp (M Z) oscVac := by
  have he : (fun W ↦ stft oscVac (disp Z oscVac) (Function.invFun M W)) =
      stft oscVac (disp (M Z) oscVac) := by
    funext W
    rw [← h.vac_d, h.apply_inv]
  rw [mpCompact, he, stft_reconstruct_oscVac (rapid_oscVac.disp _)]

theorem mp_oscVac : mpCompact M oscVac = oscVac := by
  simpa [h.zero] using h.mp_coherent 0

theorem stft_mp_vac (hf : Rapid f) (W : E × E) :
    stft oscVac (mpCompact M f) (M W) = stft oscVac f W := by
  refine ((rapObs_eval (M W)).comp ((rapOp_stft rapid_oscVac).comp h.rapOp_mp)).ext_disp
    ((rapObs_eval W).comp (rapOp_stft rapid_oscVac)) rapid_oscVac norm2_oscVac
    (fun Z c ↦ ?_) hf
  change stft oscVac (mpCompact M (c • disp Z oscVac)) (M W) = stft oscVac (c • disp Z oscVac) W
  simp only [mpCompact_smul, h.mp_coherent, stft_smul, Pi.smul_apply, h.vac_d]

theorem ip2_mp (hf : Rapid f) (hg : Rapid g) :
    ip2 (mpCompact M f) (mpCompact M g) = ip2 f g := by
  have := Cartesian.fd E
  have he {u v : E → ℂ} (hu : Rapid u) (hv : Rapid v) :=
    ip2_stft rapid_oscVac rapid_oscVac hu hv
  simp only [ip2_oscVac, one_mul] at he
  rw [← he (h.rapid_mp hf) (h.rapid_mp hg), ← he hf hg, ← h.ip]
  simp only [h.stft_mp_vac hf, h.stft_mp_vac hg]

theorem mp_disp (hf : Rapid f) (Z : E × E) :
    mpCompact M (disp Z f) = disp (M Z) (mpCompact M f) := by
  refine vac_ext (h.rapid_mp (hf.disp _)) ((h.rapid_mp hf).disp _) fun W ↦ ?_
  obtain ⟨W,rfl⟩ := h.surjective W
  rw [h.stft_mp_vac (hf.disp _), stft_disp, stft_disp, h.skew, ← h.sub, h.stft_mp_vac hf]

theorem stft_mp (hf : Rapid f) (hg : Rapid g) (Z : E × E) :
    stft (mpCompact M f) (mpCompact M g) (M Z) = stft f g Z := by
  rw [stft, ← h.mp_disp hf, h.ip2_mp (hf.disp _) hg, stft]

omit h [SchAPI] in
private theorem stft_refl (f : E → ℂ) (Z : E × E) :
    stft oscVac (fun x ↦ f (-x)) Z = stft oscVac f (-Z) := by
  have := Cartesian.fd E
  rw [stft, ip2, ← integral_neg_eq_self]
  have he : disp Z (oscVac : E → ℂ) = fun x ↦ disp (-Z) oscVac (-x) := by
    simpa only [oscVac_neg] using disp_reflect Z oscVac
  simp only [he, neg_neg]
  rfl

theorem mp_reflect (hf : Rapid f) :
    mpCompact M (fun x ↦ f (-x)) = fun x ↦ mpCompact M f (-x) := by
  refine vac_ext (h.rapid_mp hf.reflect) (h.rapid_mp hf).reflect fun W ↦ ?_
  obtain ⟨W,rfl⟩ := h.surjective W
  rw [h.stft_mp_vac hf.reflect, stft_refl, stft_refl, ← h.neg, h.stft_mp_vac hf]

theorem wigner_mp (hf : Rapid f) (hg : Rapid g) (Z : E × E) :
    wigner (mpCompact M f) (mpCompact M g) (M Z) = wigner f g Z :=
  wigner_cov (fun _ _ ↦ h.ip2_mp) (fun _ ↦ h.mp_reflect) (fun _ ↦ h.mp_disp)
    (h.smul _) hf hg Z

variable {N : E × E → E × E} (k : PhaseRotation N)

include k

omit [MeasureSpace E] [BorelSpace E] [CartesianVol E] [SchAPI] in
theorem comp : PhaseRotation (fun Z ↦ M (N Z)) where
  pair _ _ := (h.pair ..).trans (k.pair ..)
  skew _ _ := (h.skew ..).trans (k.skew ..)

theorem mp_comp (hf : Rapid f) :
    mpCompact (fun Z ↦ M (N Z)) f = mpCompact M (mpCompact N f) := by
  refine vac_ext ((h.comp k).rapid_mp hf) (h.rapid_mp (k.rapid_mp hf)) fun W ↦ ?_
  obtain ⟨W,rfl⟩ := (h.comp k).surjective W
  rw [(h.comp k).stft_mp_vac hf, h.stft_mp_vac (k.rapid_mp hf), k.stft_mp_vac hf]

end PhaseRotation

theorem mpCompact_id (hf : Rapid f) : mpCompact (fun Z ↦ Z) f = f := by
  have hi (Z : E × E) : Function.invFun (fun W ↦ W) Z = Z :=
    Function.leftInverse_invFun (fun _ _ h ↦ h) Z
  simp only [mpCompact, hi, stft_reconstruct_oscVac hf]

variable (E) in
theorem spn_mpCompact_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃M : E × E → E × E⦄, PhaseRotation M →
      ∀ ⦃f⦄, Rapid f → spn k (mpCompact M f) ≤
        C * spn (4*k + 5 * Module.finrank ℝ E + 3) f := by
  let m := 2*k + 2 * Module.finrank ℝ E + 1
  let n := 2*m + Module.finrank ℝ E + 1
  rw [show 4*k + 5 * Module.finrank ℝ E + 3 = n by unfold n m; omega]
  obtain ⟨C,hC,h⟩ := spn_from_stft_est (E:=E) rapid_oscVac norm2_oscVac k
  obtain ⟨D,hD,hd⟩ := pairIsom_bounded (E × E)
  obtain ⟨B,hB,hb⟩ := spn_stft_est E m
  refine ⟨max 1 (C * D^m * B * spn n (oscVac : E → ℂ)), by positivity,
    fun M hM f hf ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (spn_nonneg ..))
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine h (hM.rapid_mp hf) (fun Z ↦ ?_)
  obtain ⟨Z,rfl⟩ := hM.surjective Z
  rw [hM.stft_mp_vac hf]
  have hz : 1 + ‖M Z‖ ≤ D * (1 + ‖Z‖) := by
    rw [mul_add, mul_one]
    exact add_le_add hD (hd hM.toPairIsom Z)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz m)
    (norm_nonneg _)) ?_
  rw [mul_pow, mul_assoc, ← mul_assoc B]
  exact mul_le_mul_of_nonneg_left
    (((rapid_oscVac.stft hf).norm_bound m Z).trans (hb rapid_oscVac hf))
    (pow_nonneg (zero_le_one.trans hD) _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
