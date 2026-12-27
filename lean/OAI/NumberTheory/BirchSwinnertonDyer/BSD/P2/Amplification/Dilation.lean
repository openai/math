module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Window
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification

open Profile Filter MeasureTheory Common
open scoped Topology Matrix.Norms.Frobenius

namespace Dilation

open P1

def φ : ℝ → ℝ := trPlateau (-2) (-1) 1 2

variable {F : Level} {L : ℝ}

def make (hL : 0 < L) : Seam :=
  Seam.ofCompact (fun z ↦ Real.exp (-(z.t/2)) * φ (z.t/L))
    (by
      let K : Level := Classical.ofNonempty
      refine ⟨K,fun {x y} h ↦ ?_⟩
      have : x.t = y.t := congrArg (fun z : K.Time ↦ z.t) h
      simp only [this])
    (fun _ ↦ ContDiff.mul (by fun_prop)
      ((trPlateau.contDiff ..).comp (by fun_prop)))
    ⟨2*L, fun z hz ↦ by
      have h := trPlateau.support_subset (right_ne_zero_of_mul hz)
      exact abs_le.mpr ⟨by simpa using (lt_div_iff₀ hL).mp h.1 |>.le,
        ((div_lt_iff₀ hL).mp h.2).le⟩⟩

variable (hL : 0 < L)

def mat := (make hL).toProfile

lemma mat_apply (z) : mat hL z = Real.exp (-(z.t/2)) * φ (z.t/L) := rfl

lemma bal_mat (z) : (mat hL).bal z = φ (z.t/L) := by
  rw [bal, mat_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

lemma sig (F : Level) :
    (mat hL).signalDown F = fun _ t ↦ φ (t/L) := by
  funext g t
  exact bal_mat hL (F.liftTime ⟨t,g⟩)

lemma compact : (mat hL).Compact := Seam.compact_ofCompact ..

lemma good : Phase F (mat hL) := by
  refine ⟨fun z ↦ ?_,compact _,fun {x y} h ↦ ?_,(make hL).bv⟩
  · rw [zero_apply, mat_apply]
    exact mul_nonneg (Real.exp_pos _).le (trPlateau.nonneg ..)
  · have : x.t = y.t := congrArg (fun z : F.Time ↦ z.t) h
    rw [mat_apply, mat_apply, this]

lemma decay (F : Level) : P1.HasDecay 1 ((mat hL).signalDown F) := by
  have h := (make hL).smooth.hasDecay_of_compact (compact hL) 1
  exact P1.HasDecay.reindex h (fun g : F.G ↦ (F.surjective_res g).choose)

lemma only_trivial {r : Irr F.G} (hr : r ≠ 1) (y : ℝ) :
    (mat hL).fourier F r y = 0 := by
  rw [Profile.fourier, sig]
  exact finiteFourier_constant_zero hr _

lemma scale (r : Irr F.G) (y : ℝ) :
    (mat hL).fourier F r y = L • (mat zero_lt_one).fourier F r (L*y) := by
  rw [Profile.fourier, Profile.fourier, sig, sig, P1.fourier, P1.fourier, fourierC, fourierC,
    ← LinearMap.map_smul_of_tower]
  congr 1
  funext g
  simp only [laplace, div_one, Pi.smul_apply]
  trans ∫ x : ℝ,
      Complex.exp ((center (L*y) - 1/2) * (↑(x/L) : ℂ)) * φ (x/L)
  · apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [show (center (L*y) - 1/2) * (↑(x/L) : ℂ) = (center y - 1/2) * x by
      rw [center, center]
      push_cast
      rw [add_sub_cancel_left, add_sub_cancel_left]
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp]
  · exact (Measure.integral_comp_div
      (fun u ↦ Complex.exp ((center (L*y) - 1/2) * u) * φ u) L).trans (by rw [abs_of_pos hL])

lemma bounds (F : Level) :
    ∃ B ≥ (0:ℝ), ∀ {L} (hL : 0 < L) (y : ℝ), mult (1 : Irr F.G) y ≠ 0 →
      ‖(mat hL).fourier F 1 y‖ ≤ B/L / (1+|y|)^2 := by
  obtain ⟨_,_,hm⟩ := maxMult_sparse F
  obtain ⟨δ,hδ⟩ := hm.exists_zeroGap
  obtain ⟨C,hC⟩ : ∃ C, ∀ y : ℝ,
      ‖(mat zero_lt_one).fourier F 1 y‖ ≤ C / (1+|y|)^2 :=
    ⟨_,(decay zero_lt_one F).fourier_rapid zero_lt_one 1 2⟩
  have hd := hδ.pos
  let M := 1 + δ⁻¹
  have hM : 0 < M := by unfold M; positivity
  refine ⟨|C| * M^2, by positivity, fun {L} hL y hy ↦ ?_⟩
  have hy' : δ ≤ |y| :=
    hδ.le y ((Nat.pos_of_ne_zero hy).trans_le (mult_le_max _ _)).ne'
      (by rintro rfl; exact hy mult_one_zero)
  have hd' : 1 + |y| ≤ M * |y| := by
    have := mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hd.le)
    rw [inv_mul_cancel₀ hd.ne'] at this
    unfold M
    linarith
  rw [scale, norm_smul, Real.norm_of_nonneg hL.le]
  refine (mul_le_mul_of_nonneg_left (hC (L*y)) hL.le).trans ?_
  have : L / M * (1+|y|) ≤ 1 + |L*y| := by
    rw [abs_mul, abs_of_pos hL]
    refine (mul_le_mul_of_nonneg_left hd' (show 0 ≤ L/M by positivity)).trans ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']
    exact le_add_of_nonneg_left zero_le_one
  calc
    L * (C / _) ≤ L * (|C| / (L/M * (1+|y|))^2) := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      gcongr
      exact le_abs_self _
    _ = _ := by field_simp

lemma energy_bound (F : Level) :
    ∃ C, ∀ {L} (hL : 0 < L), (mat hL).energy ≤ C / L^2 := by
  obtain ⟨B,hB,h⟩ := bounds F
  let w (y : ℝ) : ℝ := mult (1 : Irr F.G) y / (1+|y|)^2
  refine ⟨(∑' y, w y) * B^2 / 2, fun {L} hL ↦ ?_⟩
  have hg : Phase F (mat hL) := good _
  rw [hg.level.energy_eq, Finset.sum_eq_single (1 : Irr F.G),
    div_right_comm _ 2 (L^2), mul_div_assoc, ← div_pow, ← tsum_mul_right]
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (hg.bv.fourier_summable F 1).tsum_le_tsum (fun y ↦ ?_)
      ((mult_summable _).mul_right _)
    dsimp only [w]
    by_cases hy : mult (1 : Irr F.G) y = 0
    · simp [hy]
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    gcongr
    refine (h hL y hy).trans ?_
    gcongr
    nlinarith [abs_nonneg y]
  · intro r _ hr
    simp [only_trivial hL hr]
  · simp

end Dilation

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Dilation

public theorem cheap_complement {F : Level} {p : Profile} (hp : Phase F p)
    {ε : ℝ} (hε : 0 < ε) : ∃ q, Phase F q ∧ (p+q).energy ≤ ε := by
  obtain ⟨R,hR⟩ := hp.compact
  obtain ⟨b,hb⟩ := p.bounded_bal
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  obtain ⟨C,hC⟩ := energy_bound F
  have ht : Tendsto (fun L : ℝ ↦ b^2 * (C/L^2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_div_atTop C).const_mul (b^2)
  obtain ⟨L,hL,hRL,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop R).and (ht.eventually_le_const hε))).exists
  let r := b • mat hL
  have hr : Phase F r := (good hL).smul hb'
  refine ⟨r-p, ⟨sub_nonneg.mpr ?_,hr.compact.sub hp.compact,
    hr.level.sub hp.level,hr.bv.sub hp.bv⟩,?_⟩
  · intro z
    by_cases hz : p z = 0
    · rw [hz]
      exact hr.nonneg z
    have : φ (z.t/L) = 1 := by
      refine trPlateau.one (by norm_num) (by norm_num) (abs_le.mp ?_)
      rw [abs_div, abs_of_pos hL, div_le_one hL]
      exact (hR z hz).trans hRL
    apply le_of_mul_le_mul_left _ (Real.exp_pos (z.t/2))
    rw [show r z = b * mat hL z from rfl, mul_left_comm _ b,
      ← bal, ← bal, bal_mat, this, mul_one]
    exact (le_abs_self _).trans (hb z)
  · rw [add_sub_cancel, energy_smul]
    exact (mul_le_mul_of_nonneg_left (hC hL) (sq_nonneg b)).trans he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification
