module

public import OAI.Analysis.Fourier.WeightedSobolev.Product
public import OAI.Analysis.Fourier.WeightedSobolev.LerayProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Weighted Sobolev estimates

A `Gauge` describes a weighted L² quantity on the frequency side for use in energy
estimates. For weights satisfying a subadditivity inequality we have the usual
tame product estimate using Hartley L¹ on one factor; we prove this via
`WeightedSobolev.Product` (see `Gauge.outer_le`). We also prove some Wiener and energy
estimates with these weights (`wiener_diss`, `pairing`).
-/

open OAI.Analysis.VectorCalculus (R3)
open OAI.Analysis
open Fourier.WeightedSobolev
open scoped NormEstimates VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
open Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob
open scoped Real RealInnerProductSpace
open _root_.MeasureTheory

variable {m : ℕ}

/-- An even frequency weight, bounded by a multiple of the order-`m` Sobolev weight. -/
structure Gauge (m : ℕ) where
  w : R3 → ℝ
  meas : Measurable w
  nonneg (ξ) : 0 ≤ w ξ
  neg (ξ) : w (-ξ) = w ξ
  bound : ∃ C : ℝ, ∀ ξ, w ξ ≤ C * Weight.polynomial m ξ

/-- Standard Sobolev weight. -/
def H (m : ℕ) : Gauge m where
  w := Weight.polynomial m
  meas := (Weight.continuous _).measurable
  nonneg _ := (Weight.pos ..).le
  neg := Weight.neg _
  bound := ⟨1, fun _ => (one_mul _).ge⟩

namespace Gauge

variable (G : Gauge m)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Analysis.Fourier.WeightedSobolev.HartleySpace Product

def lift : Sobolev m E →L[ℝ] SpatialL2 E :=
  hartleyTransform ∘L scalar (.polynomial 0) G.w

theorem ae {v : Sobolev m E} {φ} (h : v.HasHartleyTransform φ) :
    (G.lift v : R3 → E) =ᵐ[volume] fun ξ => G.w ξ • φ ξ := by
  obtain ⟨C, hc⟩ := G.bound
  refine (h.scalar G.meas.aestronglyMeasurable (C := C) (.of_forall fun ξ => ?_)).ae
  simpa only [Weight.polynomial_zero_apply, one_mul, abs_of_nonneg (G.nonneg ξ)] using hc ξ

theorem norm_ae {v : Sobolev m E} {φ} (h : v.HasHartleyTransform φ) :
    ∀ᵐ ξ ∂volume, ‖G.lift v ξ‖ = G.w ξ * ‖φ ξ‖ := by
  filter_upwards [G.ae h] with ξ e
  rw [e, norm_smul, Real.norm_of_nonneg (G.nonneg ξ)]

theorem norm_sq (v : Sobolev m E) :
    ‖G.lift v‖ ^ 2 = ∫ ξ, (G.w ξ * ‖v.hartleyTransform ξ‖) ^ 2 := by
  rw [norm_L2_sq]
  refine integral_congr_ae ?_
  filter_upwards [G.norm_ae v.hasHart] with ξ e
  rw [e]

theorem weighs {v : Sobolev m E} {A : ℝ} :
    Weighs G.w 2 v A ↔ ‖G.lift v‖ ≤ A :=
  ⟨fun h => (h.congr (G.ae v.hasHart).symm).le,
    fun h => Bound.congr ⟨Lp.memLp _, h⟩ (G.ae v.hasHart)⟩

theorem high (v : Sobolev m E) :
    Bound 2 (fun ξ => G.w ξ * ‖v.hartleyTransform ξ‖) ‖G.lift v‖ := by
  simpa only [norm_smul, Real.norm_of_nonneg (G.nonneg _)] using
    ((G.weighs (v := v)).mpr le_rfl).norm

theorem norm_H (v : Sobolev m E) : ‖(H m).lift v‖ = ‖v‖ := by
  have : (H m).lift v = v.coeff :=
    Lp.ext (((H m).ae v.hasHart).trans (coeff_ae v).symm)
  rw [this, norm_coeff]

theorem le (M : Gauge m) {C : ℝ} (h : ∀ ξ, G.w ξ ≤ C * M.w ξ) (v : Sobolev m E) :
    ‖G.lift v‖ ≤ C * ‖M.lift v‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [G.norm_ae v.hasHart, M.norm_ae v.hasHart] with ξ e e'
  rw [e, e', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

theorem mono (M : Gauge m) (h : ∀ ξ, G.w ξ ≤ M.w ξ) (v : Sobolev m E) :
    ‖G.lift v‖ ≤ ‖M.lift v‖ := by
  simpa only [one_mul] using G.le M (C := 1) (fun ξ => (h ξ).trans (one_mul _).ge) v

theorem sq_le {l : ℕ} (F : Gauge l) (M : Gauge m) {a b : ℝ}
    (h : ∀ ξ, F.w ξ ^ 2 ≤ a * G.w ξ ^ 2 + b * M.w ξ ^ 2)
    {u : Sobolev l E} (v : Sobolev m E) (he : u.hartleyTransform = v.hartleyTransform) :
    ‖F.lift u‖ ^ 2 ≤ a * ‖G.lift v‖ ^ 2 + b * ‖M.lift v‖ ^ 2 := by
  have h₁ := (G.high v).mem.integrable_sq.const_mul a
  have h₂ := (M.high v).mem.integrable_sq.const_mul b
  rw [norm_sq, norm_sq, norm_sq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h₁ h₂]
  refine integral_mono (F.high u).mem.integrable_sq (h₁.add h₂) fun ξ => ?_
  simpa [he, mul_pow, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right (h ξ) (sq_nonneg ‖v.hartleyTransform ξ‖)

/-! ## The tame product estimate with Hartley L¹ -/

def Tame : Prop :=
  ∀ ξ η, G.w (ξ + η) ≤ 2 ^ m * (G.w ξ + G.w η)

theorem reflect (v : Sobolev m E) : ‖G.lift (HartleySpace.reflect v)‖ = ‖G.lift v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq,
    ← integral_neg_eq_self (fun ξ => (G.w ξ * ‖v.hartleyTransform ξ‖) ^ 2) volume]
  refine integral_congr_ae ?_
  filter_upwards [v.hasHart.reflect.ae] with ξ e
  rw [e, G.neg]

variable {F J : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

theorem bilinear_le [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ J]
    (hm : 2 ≤ m) (ht : G.Tame)
    (L : E →L[ℝ] F →L[ℝ] J) (u : Sobolev m E) (v : Sobolev m F) :
    ‖G.lift (bilinear L u v)‖ ≤
      2 ^ (m + 1) * ‖L‖ * (‖G.lift u‖ * v.hartL1 + u.hartL1 * ‖G.lift v‖) := by
  have h : Pair G.w (fun _ => 1) (2 ^ m) := by
    refine ⟨G.meas, G.neg, fun _ => rfl, by positivity, fun ξ η => ?_⟩
    simpa only [Real.norm_of_nonneg (G.nonneg _), norm_one, mul_one, one_mul] using ht ξ η
  rw [bilinear_eq L u v hm, pow_succ', ← G.weighs]
  exact h.op_bound L hm one_le_two (G.weighs.mpr le_rfl) ((wiener hm u).mpr le_rfl)
    (G.weighs.mpr le_rfl) ((wiener hm v).mpr le_rfl)

/-- Tame product estimate for the advective stress. -/
theorem outer_le (hm : 2 ≤ m) (ht : G.Tame) (u v : Sobolev m R3) :
    ‖G.lift (HartleySpace.outer u v)‖ ≤
      2 ^ (m + 1) * (‖G.lift u‖ * v.hartL1 + u.hartL1 * ‖G.lift v‖) := by
  rw [outer_eq]
  refine (G.bilinear_le hm ht ..).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [ContinuousLinearMap.norm_bilinearRestrictScalars]
    exact mul_le_of_le_one_right (by positivity) VectorCalculus.norm_outerCLM_le
  · have hu := L1_nn u
    have hv := L1_nn v
    positivity

end Gauge

/-! ## Standard polynomial weight -/

open Analysis.Fourier.WeightedSobolev.HartleySpace

def br (ξ : R3) := Real.sqrt (1 + angularFrequency ξ ^ 2)

theorem poly (m : ℕ) (ξ : R3) : Weight.polynomial m ξ = br ξ ^ m := polynomial_eq ..

theorem H_w (m : ℕ) (ξ : R3) : (H m).w ξ = br ξ ^ m := poly ..

@[fun_prop] theorem continuous_br : Continuous br := by unfold br; fun_prop

theorem one_br (ξ : R3) : 1 ≤ br ξ :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem br_pos (ξ : R3) : 0 < br ξ := zero_lt_one.trans_le (one_br _)

@[simp] theorem br_neg (ξ : R3) : br (-ξ) = br ξ := by simp [br]

theorem rad_br (ξ : R3) : angularFrequency ξ ≤ br ξ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

theorem br_add_rad (ξ η : R3) : br (ξ + η) ≤ br ξ + angularFrequency η := by
  have h := mul_le_mul_of_nonneg_right (rad_br ξ) (angularFrequency_nn η)
  have hr := pow_le_pow_left₀ (angularFrequency_nn _) (angularFrequency_add ξ η) 2
  have hb : br ξ ^ 2 = 1 + angularFrequency ξ ^ 2 := Real.sq_sqrt (by positivity)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (br_pos ξ).le (angularFrequency_nn η), ?_⟩
  linarith

theorem br_add (ξ η : R3) : br (ξ + η) ≤ br ξ + br η :=
  (br_add_rad ..).trans (add_le_add_right (rad_br η) _)

theorem tame_pow {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : c ≤ a + b) :
    c ^ m ≤ 2 ^ m * (a ^ m + b ^ m) :=
  (pow_le_pow_left₀ hc.le h m).trans ((add_pow_le ha.le hb.le m).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le ..)) (by positivity)))

theorem H_tame (m : ℕ) : (H m).Tame := by
  intro ξ η
  rw [H_w, H_w, H_w]
  exact tame_pow (br_pos _) (br_pos _) (br_pos _) (br_add ..)

/-- Part of the dissipation, capped above. -/
def Gauge.diss (G : Gauge m) (ε : ℝ) : Gauge m where
  w ξ := min 1 (|ε| * angularFrequency ξ) * G.w ξ
  meas := (measurable_const.min (measurable_const.mul continuous_angularFrequency.measurable)).mul G.meas
  nonneg ξ := mul_nonneg
    (le_min zero_le_one (mul_nonneg (abs_nonneg _) (angularFrequency_nn ξ))) (G.nonneg ξ)
  neg ξ := by rw [angularFrequency_neg, G.neg]
  bound := by
    obtain ⟨C, h⟩ := G.bound
    exact ⟨C, fun ξ => (mul_le_of_le_one_left (G.nonneg ξ) (min_le_left ..)).trans (h ξ)⟩

theorem Gauge.diss_w (G : Gauge m) {ε : ℝ} (hε : 0 ≤ ε) (ξ : R3) :
    (G.diss ε).w ξ = min 1 (ε * angularFrequency ξ) * G.w ξ := by
  simp only [Gauge.diss, abs_of_nonneg hε]

theorem H_outer (hm : 2 ≤ m) (v : Sobolev m R3) :
    ‖HartleySpace.outer v v‖ ≤ 2 ^ (m + 2) * ‖v‖ * v.hartL1 := by
  have h := (H m).outer_le hm (H_tame m) v v
  rw [Gauge.norm_H, Gauge.norm_H] at h
  exact h.trans_eq (by ring)

/-! ## Softening -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discount two orders, convenient in reading low frequencies. -/
def Gauge.soft (G : Gauge m) : Gauge m where
  w ξ := G.w ξ / br ξ ^ 2
  meas := G.meas.div (continuous_br.measurable.pow_const _)
  nonneg ξ := div_nonneg (G.nonneg ξ) (sq_nonneg _)
  neg ξ := by rw [G.neg, br_neg]
  bound := by
    obtain ⟨C, h⟩ := G.bound
    exact ⟨C, fun ξ => (div_le_self (G.nonneg ξ) (one_le_pow₀ (one_br ξ))).trans (h ξ)⟩

theorem Gauge.soft_w (G : Gauge m) (ξ : R3) : G.soft.w ξ = G.w ξ / br ξ ^ 2 := rfl

theorem Gauge.soft_le (G : Gauge m) (v : Sobolev m E) :
    ‖G.soft.lift v‖ ≤ ‖G.lift v‖ :=
  G.soft.mono G (fun ξ => div_le_self (G.nonneg ξ) (one_le_pow₀ (one_br ξ))) v

/-! ## Wiener and other frequency L¹ estimates -/

open Product

theorem sqrt_int {f : R3 → ℝ} (h : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal = √(∫ ξ, f ξ ^ 2) := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp [← one_div, ← Real.sqrt_eq_rpow]

structure Wiener (G : Gauge m) (K : ℝ) : Prop where
  pos : ∀ᵐ ξ ∂volume, 0 < G.w ξ
  bound : Bound 2 (fun ξ => (G.w ξ)⁻¹) K

variable {G : Gauge m} {K C : ℝ}

/-- Paying an L² expression by the weight times an L¹ envelope. -/
theorem Wiener.envelope (hw : Wiener G K) {f : R3 → ℝ} (hf : Bound 2 f C)
    (hf₀ : ∀ ξ, 0 ≤ f ξ) :
    ∃ M : R3 → ℝ, (∀ ξ, 0 ≤ M ξ) ∧ Integrable M ∧ (∫ ξ, M ξ) ≤ K * C ∧
      ∀ᵐ ξ ∂volume, f ξ = G.w ξ * M ξ := by
  have hg := hw.bound
  refine ⟨_, fun ξ => mul_nonneg (inv_nonneg.mpr (G.nonneg ξ)) (hf₀ ξ),
    hg.mem.integrable_mul hf.mem, ?_, hw.pos.mono fun _ h => (mul_inv_cancel_left₀ h.ne' _).symm⟩
  refine (integral_mul_le_sqrt_mul_sqrt hg.mem hf.mem).trans ?_
  rw [← sqrt_int hg.mem, ← sqrt_int hf.mem]
  exact mul_le_mul hg.le hf.le ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hg.le)

theorem Wiener.le (hw : Wiener G K) (v : Sobolev m E) :
    v.hartL1 ≤ K * ‖G.lift v‖ := by
  obtain ⟨M, _, _, h, he⟩ := hw.envelope (G.high v)
    (fun ξ => mul_nonneg (G.nonneg _) (norm_nonneg _))
  exact (integral_congr_ae ((hw.pos.and he).mono fun _ e =>
    mul_left_cancel₀ e.1.ne' e.2)).trans_le h

/-- Even when using the capped dissipation norm in place of the original
one, the inverse weight is square integrable in 3D. -/
theorem wiener_diss (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {m} (G : Gauge m), Wiener G K → (∀ ξ, 1 ≤ G.w ξ) →
      Wiener (G.diss 1) C := by
  let s : R3 → ℝ := (Metric.ball 0 1).indicator (fun ξ => ‖ξ‖⁻¹)
  have hs : MemLp s 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_ball]
    refine (memLp_two_iff_integrable_sq (f := fun ξ => ‖ξ‖⁻¹)
      measurable_norm.inv.aestronglyMeasurable).mpr ?_
    exact integrableOn_ball_of_norm_le_rpow
      (by rw [finrank_R3]; decide) (α := 2) (C := 1) (by rw [finrank_R3]; norm_num)
      (.of_forall fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _), one_mul,
        Real.rpow_neg (norm_nonneg _), Real.rpow_two, inv_pow])
      ((measurable_norm.inv.pow_const _).aestronglyMeasurable)
  have hsb : Bound 2 s ((eLpNorm s 2 volume).toReal + 1) := ⟨hs, (lt_add_one _).le⟩
  refine ⟨K + ((eLpNorm s 2 volume).toReal + 1), by positivity, fun {m} G hw hG => ?_⟩
  have he ξ : (G.diss 1).w ξ = min 1 (angularFrequency ξ) * G.w ξ := by
    rw [Gauge.diss_w _ zero_le_one, one_mul]
  have ae_ne_zero : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
  refine ⟨?_, ((hw.bound.add hsb one_le_two).mono (G.diss 1).meas.inv.aestronglyMeasurable ?_)⟩
  · filter_upwards [ae_ne_zero, hw.pos] with ξ h hp
    rw [he]
    exact mul_pos (lt_min one_pos (by unfold angularFrequency; positivity)) hp
  filter_upwards [ae_ne_zero] with ξ h
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ((G.diss 1).nonneg _)), he, Pi.add_apply]
  refine le_trans ?_ (Real.le_norm_self _)
  rcases le_or_gt 1 (angularFrequency ξ) with hr | hr
  · rw [min_eq_left hr, one_mul]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _)
  · have hx : ‖ξ‖ ≤ angularFrequency ξ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
    unfold s
    rw [indicator_of_mem (mem_ball_zero_iff.mpr (hx.trans_lt hr)), min_eq_right hr.le]
    exact le_add_of_nonneg_of_le (inv_nonneg.mpr (G.nonneg _)) (inv_anti₀ (by positivity)
      (hx.trans (le_mul_of_one_le_right (angularFrequency_nn _) (hG ξ))))

theorem H_wiener : ∃ K > 0, ∀ {m : ℕ}, 2 ≤ m → Wiener ((H m).diss 1) K := by
  let f ξ := (Weight.polynomial 2 ξ)⁻¹
  obtain ⟨K, hK, h⟩ := wiener_diss (eLpNorm f 2 volume).toReal ENNReal.toReal_nonneg
  refine ⟨K, hK, fun {m} hm => h _ ⟨.of_forall (Weight.pos _), ?_⟩ (Weight.one_le _)⟩
  have hb : Bound 2 f _ := ⟨mem_inv_polynomial, le_rfl⟩
  refine hb.mono (H m).meas.inv.aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ((H m).nonneg _))]
  exact (inv_anti₀ (Weight.pos ..) (Weight.le_def.mp (Weight.polynomial_mono hm) ξ)).trans
    (Real.le_norm_self _)

/-- Frequency envelope for arbitrary data (for dyadic summation). -/
theorem H_envelope : ∃ K > 0, ∀ {w : Weight}, 2 ≤ w.order → ∀ f : HartleySpace w R3,
    ∃ M : R3 → ℝ, (∀ ξ, 0 ≤ M ξ) ∧ Integrable M ∧ (∫ ξ, M ξ) ≤ K * ‖f‖ ∧
      ∀ᵐ ξ ∂volume, ‖f.hartleyTransform ξ‖ ≤ angularFrequency ξ * M ξ := by
  obtain ⟨K, hK, h⟩ := H_wiener
  refine ⟨K, hK, fun {w} hw f => ?_⟩
  let v := toWeight (.polynomial 2) f
  obtain ⟨M, hm, hi, hl, he⟩ := (h le_rfl).envelope ((H 2).high v)
    (fun ξ => mul_nonneg ((H 2).nonneg _) (norm_nonneg _))
  rw [Gauge.norm_H] at hl
  have hw' : Weight.polynomial 2 ≤ w := Weight.polynomial_le hw
  refine ⟨M, hm, hi, hl.trans (mul_le_mul_of_nonneg_left (norm_toWeight_le hw' _) hK.le), ?_⟩
  filter_upwards [he] with ξ e
  unfold v at e
  rw [hartleyTransform_toWeight hw', Gauge.diss_w _ zero_le_one, one_mul, mul_comm _ ((H 2).w ξ), mul_assoc]
    at e
  rw [mul_left_cancel₀ (show (H 2).w ξ ≠ 0 from (Weight.pos ..).ne') e]
  exact mul_le_mul_of_nonneg_right (min_le_right ..) (hm ξ)

end

/-!
## Energy inequality

Estimate the time derivative of a weighted Sobolev energy, paying stress terms
from the dissipation (`pairing`). We also record a direct estimate of the
derivative, two orders lower.
-/

abbrev Tensor := VectorCalculus.Mat 3 3 ℝ

/-- Symbol of the stress operator `D = -P div` (apply to Hartley transform at
opposite frequency). -/
def Dsym (ξ : R3) : Tensor →L[ℝ] R3 :=
  -((leraySymbol ℝ ξ).comp (matDivSymbol ℝ ξ))

theorem Dsym_le (ξ : R3) (A : Tensor) : ‖Dsym ξ A‖ ≤ angularFrequency ξ * ‖A‖ := by
  rw [Dsym, _root_.neg_apply, norm_neg]
  exact (Leray.le_apply ..).trans (HartleySpace.Vector.norm_mat ξ A)

/-- The identity `y' = ε² Δy + ε D F + f` in Hartley variables. -/
def Evolves (ε : ℝ) (y : ℝ → Sobolev m R3) (t : ℝ)
    (F : Sobolev m Tensor) (f : Sobolev m R3) : Prop :=
  ∃ v, HasDerivAt y (v + f) t ∧
    v.HasHartleyTransform (fun ξ =>
      -((ε * angularFrequency ξ) ^ 2) • (y t).hartleyTransform ξ + ε • Dsym ξ (F.hartleyTransform (-ξ)))

private theorem integrate (y v d : SpatialL2 R3) (F : SpatialL2 Tensor)
    (h : ∀ᵐ ξ ∂volume, 2 * ⟪y ξ, v ξ⟫ + (3 / 2) * ‖d ξ‖ ^ 2 ≤ 2 * ‖F ξ‖ ^ 2) :
    2 * ⟪y, v⟫ + (3 / 2) * ‖d‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 := by
  have hi := (L2.integrable_inner (𝕜 := ℝ) y v).const_mul 2
  have hd := (Lp.memLp d).norm.integrable_sq.const_mul (3 / 2)
  rw [L2.inner_def, norm_L2_sq, norm_L2_sq,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hi hd]
  exact integral_mono_ae (hi.add hd) ((Lp.memLp F).norm.integrable_sq.const_mul _) h

private theorem absorb (y z : R3) {r b : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ ≤ r * b) :
    2 * ⟪y, -(r ^ 2) • y + z⟫ + (3 / 2) * (min 1 r * ‖y‖) ^ 2 ≤ 2 * b ^ 2 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := (real_inner_le_norm y z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  have hs : (min 1 r * ‖y‖) ^ 2 ≤ (r * ‖y‖) ^ 2 := by gcongr; exact min_le_right ..
  linear_combination 2 * h + (3 / 2) * hs + sq_nonneg (2 * b - r * ‖y‖) / 2

variable {ε : ℝ} {y : ℝ → Sobolev m R3} {t : ℝ} {F : Sobolev m Tensor} {f : Sobolev m R3}

/-- Energy inequality by pairing, with the derivative on the stress `F`
absorbed using diffusion. -/
theorem pairing (h : Evolves ε y t F f) (hε : 0 ≤ ε) (G : Gauge m) :
    ∃ d, HasDerivAt (fun s => ‖G.lift (y s)‖ ^ 2) d t ∧
      d + (3 / 2) * ‖(G.diss ε).lift (y t)‖ ^ 2 ≤
        2 * ‖G.lift F‖ ^ 2 + 2 * ‖G.lift (y t)‖ * ‖G.lift f‖ := by
  obtain ⟨v, hv, he⟩ := h
  have hy := (y t).hasHart
  have hi := integrate (G.lift (y t)) (G.lift v)
    ((G.diss ε).lift (y t)) (G.lift (HartleySpace.reflect F)) (by
      filter_upwards [G.ae hy, G.ae he, (G.diss ε).ae hy, G.ae F.hasHart.reflect]
        with ξ h₁ h₂ h₃ h₄
      have hr := mul_nonneg hε (angularFrequency_nn ξ)
      rw [h₁, h₂, h₃, h₄, smul_add, smul_comm,
        smul_comm (G.w ξ) ε, ← map_smul, G.diss_w hε, ← smul_smul,
        norm_smul, Real.norm_of_nonneg (le_min zero_le_one hr)]
      apply absorb _ _ hr
      rw [norm_smul, Real.norm_of_nonneg hε, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Dsym_le ξ _) hε)
  rw [G.reflect] at hi
  refine ⟨_, (G.lift.hasFDerivAt.comp_hasDerivAt t hv).norm_sq, ?_⟩
  rw [map_add, inner_add_right, Function.comp_apply]
  linear_combination hi + 2 * real_inner_le_norm (G.lift (y t)) (G.lift f)

theorem pairing_H (h : Evolves ε y t F 0) (hε : 0 ≤ ε) :
    ∃ d, HasDerivAt (fun s => ‖y s‖ ^ 2) d t ∧
      d + (3 / 2) * ‖((H m).diss ε).lift (y t)‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 := by
  simpa [Gauge.norm_H] using pairing h hε (H m)

theorem two_lower (h : Evolves ε y t F f) (hε : 0 ≤ ε) (G : Gauge m) :
    ∃ v, HasDerivAt y (v + f) t ∧
      ‖G.soft.lift v‖ ≤ ε ^ 2 * ‖G.lift (y t)‖ + ε * ‖G.lift F‖ := by
  obtain ⟨v, hv, he⟩ := h
  refine ⟨v, hv, ?_⟩
  rw [← G.reflect F]
  refine ((((G.high _).mul (sq_nonneg ε)).add ((G.high _).mul hε)
    one_le_two).mono (Lp.aestronglyMeasurable _) ?_).le
  filter_upwards [G.soft.norm_ae he, F.hasHart.reflect.ae] with ξ e ef
  refine le_trans ?_ (Real.le_norm_self _)
  rw [e, Pi.add_apply, ef, Gauge.soft_w, div_eq_inv_mul, mul_assoc]
  have hb := br_pos ξ
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (G.nonneg ξ)).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hε]
  have hr := angularFrequency_nn ξ
  have h₁ := pow_le_pow_left₀ hr (rad_br _) 2
  have h₂ := (Dsym_le ξ (F.hartleyTransform (-ξ))).trans (mul_le_mul_of_nonneg_right
    ((rad_br _).trans (le_self_pow₀ (one_br _) (by decide : 2 ≠ 0))) (norm_nonneg _))
  have := G.nonneg ξ
  linear_combination (G.w ξ * ε ^ 2 * ‖(y t).hartleyTransform ξ‖) * h₁ + (G.w ξ * ε) * h₂

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
