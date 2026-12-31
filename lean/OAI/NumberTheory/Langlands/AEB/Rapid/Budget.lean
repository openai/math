module

public import OAI.NumberTheory.Langlands.AEB.Rapid.Weight.Weighted
public import OAI.NumberTheory.Langlands.HeightDefs
public import OAI.NumberTheory.Langlands.AutVolume
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.NumberTheory.Langlands.AdelicRational
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Budget for smoothing in the adelic group

Via disintegration and summability on rational points, we can take a
weight with square-integrable inverse.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Rapid

open _root_.MeasureTheory Filter Topology MGL
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

namespace Weight

variable {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]

def times (w v : Weight X) : Weight X where
  val x := w x * v x
  continuous := w.continuous.mul v.continuous
  one_le x := one_le_mul_of_one_le_of_one_le (w.one_le x) (v.one_le x)
  unit := by rw [w.unit, v.unit, mul_one]
  inv _ := by rw [w.inv, v.inv]
  mul x y := by
    rw [mul_mul_mul_comm]
    exact mul_le_mul (w.mul ..) (v.mul ..) (v.pos _).le
      (mul_nonneg (w.pos x).le (w.pos y).le)

def comp (w : Weight X) (f : Y →* X) (hf : Continuous f) : Weight Y where
  val y := w (f y)
  continuous := w.continuous.comp hf
  one_le _ := w.one_le _
  unit := by rw [map_one, w.unit]
  inv _ := by rw [map_inv, w.inv]
  mul _ _ := by rw [map_mul]; exact w.mul ..

variable {H : Type} [Group H]
open scoped ENNReal

private lemma fiber (w : Weight X) (i : H →* X) (x : X) :
    ∃ k, ∀ h : H, (w (i h * x))⁻¹ ^ 2 ≤ 2 * (w (i (h * k)))⁻¹ := by
  have hb : BddBelow (Set.range (fun h => w (i h * x))) :=
    ⟨1, by rintro _ ⟨h, rfl⟩; exact w.one_le _⟩
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt
    (lt_add_one (⨅ h, w (i h * x)))
  refine ⟨k⁻¹, fun h => ?_⟩
  rw [inv_pow, ← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (w.pos _) _) (w.pos _), one_mul]
  rw [map_mul, map_inv, show i h * (i k)⁻¹ = (i h * x) * (i k * x)⁻¹ by group]
  refine (w.mul ..).trans ?_
  rw [w.inv, pow_two, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [ciInf_le hb h, w.one_le (i h * x)])
    (w.pos _).le

variable [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace H] [MeasurableMul H]

/-- From integrability on a subgroup of finite covolume to square integrability
on the group. -/
lemma lift (w : Weight X) {i : H →* X} {σ : Measure H} {μ ν : Measure X}
    [σ.IsMulRightInvariant] [IsFiniteMeasure ν] (h : IsQHaar i σ μ ν)
    (hw : Integrable (fun a => (w (i a))⁻¹) σ) :
    MemLp (fun x => (w x)⁻¹) 2 μ := by
  let C := ∫⁻ a, ENNReal.ofReal (2 * (w (i a))⁻¹) ∂σ
  have hc : (∫⁻ (_ : X), C ∂ν) < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (hw.const_mul 2).lintegral_lt_top (measure_lt_top ..)
  have hm := w.continuous.measurable.inv
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ⟨(hm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr ?_⟩
  rw [h.lintegral (hm.pow_const 2).ennreal_ofReal]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hc
  obtain ⟨k, hk⟩ := w.fiber i x
  unfold C
  rw [← lintegral_mul_right_eq_self (fun a => ENNReal.ofReal (2 * (w (i a))⁻¹)) k]
  exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hk a)

end Weight

def cost (d : ℕ) : Weight G where
  val g := height g ^ d
  continuous := by exact continuous_height.pow _
  one_le g := one_le_pow₀ (one_le_height g)
  unit := by simp
  inv _ := by rw [height_inv]
  mul _ _ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (height_pos _).le (height_mul_le ..) _

def time : Weight (Multiplicative ℝ) where
  val t := (1 + ‖t.toAdd‖) ^ 2
  continuous := (continuous_const.add continuous_toAdd.norm).pow _
  one_le _ := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  unit := by simp
  inv _ := by simp
  mul t s := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    change 1 + ‖t.toAdd + s.toAdd‖ ≤ _
    nlinarith [norm_add_le t.toAdd s.toAdd, norm_nonneg t.toAdd, norm_nonneg s.toAdd]

lemma integrable_time : Integrable (fun t => (time t)⁻¹) := by
  have h : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  apply (show Integrable (fun t : Multiplicative ℝ => (1 + ‖t.toAdd‖) ^ (-(2 : ℝ))) volume
    from h).congr
  refine .of_forall fun t => ?_
  change (1 + ‖t.toAdd‖) ^ (-(2 : ℝ)) = ((1 + ‖t.toAdd‖) ^ 2)⁻¹
  rw [Real.rpow_neg (by positivity)]
  norm_cast

/-- Budget for the envelope: even a prescribed weight can be made square
integrable if divided by a sufficiently large one. -/
lemma budget [NeZero n] [HasFiniteVolume]
    (hs : ∃ d : ℕ, Summable (fun γ : MGL n F => (height (rat γ) ^ d)⁻¹))
    (p : Weight G) :
    ∃ w : Weight G, MemLp (fun g => p g / w g) 2 (adelHaar n F) := by
  obtain ⟨d, hd⟩ := hs
  let w : Weight G := ((cost d).comp _ continuous_centered).times
    (time.comp _ continuous_logDet)
  refine ⟨p.times w, ?_⟩
  rw [show (fun g => p g / p.times w g) = fun g => (w g)⁻¹ by
    funext g
    change p g / (p g * w g) = _
    field_simp [(p.pos g).ne', (w.pos g).ne']]
  apply withRatDiscrete n F; intro _ _ _ _ _
  apply w.lift isQHaar_auto
  refine ((integrable_count_iff.mpr hd.norm).mul_prod integrable_time).congr ?_
  refine .of_forall fun z => ?_
  change _ = (height (centered (ratSplit n F z)) ^ d * time (logDet (ratSplit n F z)))⁻¹
  simp [ratSplit_apply, mul_comm]

end OAI.NumberTheory.Langlands.AEB.Rapid
