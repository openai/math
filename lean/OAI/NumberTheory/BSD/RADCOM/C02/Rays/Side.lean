module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Density

/-!
# Angular integration per orientation

Two radial kernels encode the price interaction between left and
right: compare to the baseline of interaction between origins,
and remember the one-sided *vertical* heights, for centering.
This file integrates them against the momentum law. The kernels
at this level are at one index, in physical units.
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Fan OAI.NumberTheory.RankCircuits.Momentum MeasureTheory Set Filter

/-- Oriented radial kernel for a left and right pair. -/
structure Side where
  /-- Right point height. -/
  h : ℝ → ℝ
  /-- Directed length at x = separation × slope (nonnegative). -/
  g : ℝ → ℝ → ℝ

namespace Side
variable (K L : Side)

structure Good : Prop where
  h_meas : Measurable K.h
  h_int : Integrable K.h dR
  g_meas : Measurable (Function.uncurry K.g)
  g_nn (r) {x} : 0 ≤ x → 0 ≤ K.g r x
  g_anti (r) : AntitoneOn (K.g r) (Ici 0)
  g_int (x) : 0 ≤ x → Integrable (fun r => K.g r x) dR

/-- Right centering score. -/
def offset : ℝ := -(∫ r, K.h r ∂dR) / 2

def total (x : ℝ) : ℝ := ∫ r, K.g r x ∂dR

/-- Directed excess. -/
def excess (H : ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), K.total (H*y) ∂slope

def pair (H : ℝ) (q : ℝ × ℝ) : ℝ :=
  if 0 ≤ q.2 then K.h q.1 + K.g q.1 (H*q.2)
  else L.h q.1 + L.g q.1 (H*(-q.2))

variable {K L}

lemma Good.measurable_total (k : K.Good) : Measurable K.total :=
  k.g_meas.stronglyMeasurable.integral_prod_left.measurable

lemma Good.total_nn (k : K.Good) {x} (hx : 0 ≤ x) : 0 ≤ K.total x :=
  integral_nonneg fun _ => k.g_nn _ hx

lemma Good.total_anti (k : K.Good) : AntitoneOn K.total (Ici 0) :=
  fun _ hx _ hy h => integral_mono (k.g_int _ hy) (k.g_int _ hx)
    (fun _ => k.g_anti _ hx hy h)

lemma Good.pair_meas (k : K.Good) (l : L.Good) (H : ℝ) :
    Measurable (K.pair L H) :=
  .ite (measurableSet_le measurable_const measurable_snd)
    ((k.h_meas.comp measurable_fst).add (k.g_meas.comp
      (measurable_fst.prodMk (measurable_const.mul measurable_snd))))
    ((l.h_meas.comp measurable_fst).add (l.g_meas.comp
      (measurable_fst.prodMk (measurable_const.mul measurable_snd.neg))))

lemma density_slope {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ y in s, f y ∂slope) = ∫ y in s, speed y / 2 * f y := by
  rw [Fan.slope, restrict_withDensity hs, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal (div_nonneg (speed_pos _).le zero_le_two)]

lemma integral_slope (f : ℝ → ℝ) (h : Integrable f slope) :
    (∫ y, f y ∂slope) =
      (∫ y in Ioi (0:ℝ), f y ∂slope) + (∫ y in Ioi (0:ℝ), f (-y) ∂slope) := by
  have e : (∫ y in Iic (0:ℝ), f y ∂slope) = ∫ y in Ioi (0:ℝ), f (-y) ∂slope := by
    rw [density_slope measurableSet_Iic, density_slope measurableSet_Ioi]
    simpa only [speed, neg_zero, neg_sq] using
      (integral_comp_neg_Ioi 0 (fun y => speed y / 2 * f y)).symm
  rw [← e, ← compl_Ioi, integral_add_compl measurableSet_Ioi h]

variable [Density]

lemma integral_slope_const (c : ℝ) : (∫ _ in Ioi (0:ℝ), c ∂slope) = c / 2 := by
  have h := integral_slope _ (integrable_const c)
  rw [integral_const, probReal_univ, one_smul] at h
  linarith

lemma Good.pair_int (k : K.Good) (l : L.Good) {H} (hp : 0 ≤ H) :
    Integrable (K.pair L H) (dR.prod slope) := by
  have b {K} (k : Good K) (r x) (hx : 0 ≤ x) :
      ‖K.h r + K.g r x‖ ≤ ‖K.h r‖ + ‖K.g r 0‖ := by
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [Real.norm_of_nonneg (k.g_nn _ hx), Real.norm_of_nonneg (k.g_nn _ le_rfl)]
    exact k.g_anti _ self_mem_Ici hx hx
  refine (((k.h_int.norm.add (k.g_int 0 le_rfl).norm).add
    (l.h_int.norm.add (l.g_int 0 le_rfl).norm)).comp_fst _).mono'
      (k.pair_meas l H).aestronglyMeasurable (.of_forall fun q => ?_)
  simp only [Pi.add_apply, pair]
  split
  · exact le_add_of_le_of_nonneg (b k _ _ (by positivity)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (b l _ _ (mul_nonneg hp (by linarith)))

lemma Good.int_total (k : K.Good) {H} (hp : 0 ≤ H) :
    IntegrableOn (fun y => K.total (H*y)) (Ioi 0) slope := by
  refine IntegrableOn.of_bound (measure_lt_top _ _)
    (k.measurable_total.comp (by fun_prop)).aestronglyMeasurable (K.total 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have t := mul_nonneg hp (le_of_lt hy)
  rw [Real.norm_of_nonneg (k.total_nn t)]
  exact k.total_anti self_mem_Ici t t

lemma Good.integral_pair (k : K.Good) (l : L.Good) {H} (hp : 0 ≤ H) :
    (∫ q, K.pair L H q ∂(dR.prod slope)) + L.offset + K.offset =
      K.excess H + L.excess H := by
  have aux {K} (k : Good K) (f : ℝ → ℝ → ℝ)
      (h : ∀ r y, 0 < y → f r y = K.h r + K.g r (H*y)) :
      (∫ y in Ioi (0:ℝ), ∫ r, f r y ∂dR ∂slope) = K.excess H - K.offset := by
    calc
      _ = ∫ y in Ioi (0:ℝ), ((∫ r, K.h r ∂dR) + K.total (H*y)) ∂slope := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
        simp_rw [h _ _ hy]
        exact integral_add k.h_int (k.g_int _ (mul_nonneg hp (le_of_lt hy)))
      _ = _ := by
        rw [integral_add (integrable_const _) (k.int_total hp), integral_slope_const, excess, offset]
        ring
  rw [integral_prod_symm _ (k.pair_int l hp),
    integral_slope _ (k.pair_int l hp).integral_prod_right,
    aux k (fun r y => K.pair L H (r,y)), aux l (fun r y => K.pair L H (r,-y))]
  · ring
  · intro r y hy; simp [pair, not_le.mpr hy]
  · intro r y hy; simp [pair, hy.le]

lemma Good.integral_ang (k : K.Good) (l : L.Good) {H} (hp : 0 ≤ H) (ι : Tilt) :
    (∫ q, K.pair L H (ang ι q) ∂(Λ Base)) + L.offset + K.offset =
      K.excess H + L.excess H := by
  rw [← integral_map (Density.mp ι).measurable.aemeasurable
    (k.pair_meas l H).aestronglyMeasurable, (Density.mp ι).map_eq]
  exact k.integral_pair l hp

end Side
end OAI.NumberTheory.BSD.RADCOM.Rays
