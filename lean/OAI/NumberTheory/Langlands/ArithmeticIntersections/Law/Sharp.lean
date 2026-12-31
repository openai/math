module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.Relax
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.Walk

/-!
# Sharp convolution on profiles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Law

open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

open Profile (WTendsto WLowerSemicontinuous)
variable [T2Space G] [SecondCountableTopology G] {E : Profile G → ℝ≥0∞}

def prob (k : Profile G) := (kappa G).withDensity (fun z ↦ ENNReal.ofReal (k z))

variable {k : Profile G}

omit [T2Space G] [SecondCountableTopology G] in
theorem isProbability_prob (hm : k.mass = 1) : IsProbabilityMeasure (prob k) := by
  constructor
  rw [prob, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal k.integrable (.of_forall k.nonneg), ← Profile.mass,
    hm, ENNReal.ofReal_one]

theorem samples_zoom (k g : Profile G) :
    Samples (prob k) (fun z ↦ g.zoom z⁻¹) (k.dual.convolve g) := by
  have hm := ENNReal.continuous_ofReal.measurable.comp k.measurable
  refine ⟨fun z ↦ .zoom .const (continuous_inv.tendsto z), ?_, ?_, ?_⟩
  · simp only [Profile.zoom_apply, inv_inv]
    exact (g.measurable.comp (measurable_fst.mul measurable_snd)).div
      ((continuous_scale.comp continuous_fst.inv).measurable)
  · obtain ⟨b, hb⟩ := g.bdd_zoom_compact (k.hasCompactSupport.image continuous_inv)
    refine ⟨b, (ae_withDensity_iff hm).mpr (.of_forall fun z hz ↦ ?_)⟩
    have h : k z ≠ 0 := fun e ↦ hz (show ENNReal.ofReal (k z) = 0 by simp [e])
    exact hb _ (mem_image_of_mem _ (subset_tsupport k h))
  · intro x
    rw [Profile.convolve_apply]
    conv_rhs => rw [← integral_inv_eq_self]
    rw [prob, integral_withDensity_eq_integral_toReal_smul _ (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    · congr 1
      ext z
      rw [smul_eq_mul, ENNReal.toReal_ofReal (k.nonneg z), Profile.zoom_apply,
        Profile.dual_apply_inv, scale_inv, div_inv_eq_mul]
      ring
    · exact hm

namespace Regular
variable (he : Regular E) {f g : Profile G}
include he

omit [T2Space G] [SecondCountableTopology G] in
private theorem restrict_le (hk : k.Jordan) (hm : k.mass = 1)
    (hf : f.Jordan) (hfin : E f ≠ ∞) (hg : g.Jordan) (hg' : E g ≠ ∞)
    (a b : ℝ≥0) (hb : 0 < b) (hab : E k ≤ a * b) :
    (∫⁻ z, E (f + g.zoom z⁻¹) * ENNReal.ofReal (k z) ∂kappa G) ≤
      (1 + b) * E f + (ENNReal.ofReal k.moment + a) * E g := by
  have hc : Continuous fun x : ℝ≥0 ↦ (1 + b) * E f + (ENNReal.ofReal k.moment + x) * E g :=
    continuous_const.add ((ENNReal.continuous_mul_const hg').comp
      (continuous_const.add ENNReal.continuous_coe))
  apply ge_of_tendsto ((hc.tendsto a).mono_left (nhdsWithin_le_nhds (s := Ioi a)))
  filter_upwards [eventually_mem_nhdsWithin] with x (hx : a < x)
  have hab' : E k < ENNReal.ofReal (x * (b : ℝ)) := by
    refine hab.trans_lt ?_
    rw [← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
    exact mul_lt_mul_of_pos_right hx hb
  simpa only [ENNReal.ofReal_add zero_le_one b.coe_nonneg,
    ENNReal.ofReal_add k.moment_nonneg x.coe_nonneg, hm, ENNReal.ofReal_one,
    ENNReal.ofReal_coe_nnreal] using
    he.restrict k hk _ _ (NNReal.coe_pos.mpr (lt_of_le_of_lt bot_le hx))
      (NNReal.coe_pos.mpr hb) hab' f g hf hg hfin hg'

private theorem sharp_normalized (hk : k.Jordan) (hm : k.mass = 1) (hk' : E k ≠ ∞)
    (hf : f.Jordan) (hg : g.Jordan) (hg' : E g ≠ ∞) :
    Young (E (f + k.dual.convolve g)) (E f) (E k * E g) := by
  let := isProbability_prob hm
  let c := ENNReal.ofReal k.moment * E g
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg'
  refine (samples_zoom k g).young he.lsc (P := Profile.Jordan) ?_
    (fun x z d hx ↦ hx.add ((jordan_zoom hg _).smul d)) hf hc
  intro x hx a d ha hd
  by_cases hfin : E x = ∞
  · simp [hfin, ha.ne', hd.ne']
  have hj : E (d • g) ≠ ∞ := by rw [he.smul]; finiteness
  let b := d * a⁻¹
  let r := (E k).toNNReal * a * d⁻¹
  have hr : E k ≤ r * b := by
    rw [← ENNReal.coe_mul, show r * b = (E k).toNNReal from by
      unfold r b; field_simp, ENNReal.coe_toNNReal hk']
  simp_rw [← Profile.zoom_smul]
  have meas : Measurable fun z ↦ E (x + (d • g).zoom z⁻¹) :=
    (he.lsc.comp fun z ↦ .add .const (.zoom .const (continuous_inv.tendsto z))).measurable
  rw [prob, lintegral_withDensity_eq_lintegral_mul _ (by
    exact ENNReal.continuous_ofReal.measurable.comp k.measurable) meas]
  simp_rw [Pi.mul_apply, mul_comm (ENNReal.ofReal _)]
  refine (he.restrict_le hk hm hx hfin (hg.smul d) hj r b (by unfold b; positivity) hr).trans ?_
  have h1 : 1 + b = (a+d)*a⁻¹ := by rw [add_mul, mul_inv_cancel₀ ha.ne']
  have h2 : (r : ℝ≥0∞) * (d : ℝ≥0∞)^2 = a * d * E k := by
    rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, show r*d^2 = a*d*(E k).toNNReal from by
      unfold r; field_simp, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal hk']
  rw [he.smul, add_mul (ENNReal.ofReal _), ← mul_assoc (r : ℝ≥0∞), h2]
  rw [show 1 + (b : ℝ≥0∞) = (a+d)*↑(a⁻¹) from by exact_mod_cast h1]
  apply (le_add_of_nonneg_right (show 0 ≤ (d : ℝ≥0∞)^2 * E k * E g from bot_le)).trans
  unfold c
  exact le_of_eq (by ring)

private theorem sharp_jordan (hk : k.Jordan) (hk' : E k ≠ ∞)
    (hf : f.Jordan) (hg : g.Jordan) (hg' : E g ≠ ∞) :
    Young (E (f + k.dual.convolve g)) (E f) (E k * E g) := by
  by_cases hm : k.mass = 0
  · have hkd : k.dual.mass = 0 := by
      apply (Profile.mass_eq_zero_iff _).mpr
      filter_upwards [(Measure.measurePreserving_inv _).quasiMeasurePreserving.ae
        ((k.mass_eq_zero_iff).mp hm)] with z hz
      simp [Profile.dual_apply, show k z⁻¹ = 0 from hz]
    have h0 : dist (f + k.dual.convolve g) f = 0 := by
      rw [dist_comm, Profile.dist_of_le le_self_add]
      simp [hkd]
    rw [he.lsc.congr h0]
    intro a ha
    rw [mul_add, add_mul, ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ ha.ne',
      ENNReal.coe_one, one_mul]
    exact le_self_add.trans le_self_add
  let c : ℝ≥0 := ⟨_, k.mass_nonneg⟩
  have hc : c ≠ 0 := NNReal.coe_ne_zero.mp hm
  have hmass : (c⁻¹ • k).mass = 1 := by
    rw [Profile.mass_smul, NNReal.coe_inv]; exact inv_mul_cancel₀ hm
  have h := he.sharp_normalized (hk.smul _) hmass (by rw [he.smul]; finiteness) hf
    (hg.smul c) (by rw [he.smul]; finiteness)
  rw [Profile.dual_smul, Profile.smul_convolve, Profile.convolve_smul, inv_smul_smul₀ hc,
    he.smul, he.smul, mul_mul_mul_comm, ← mul_pow, ← ENNReal.coe_mul, inv_mul_cancel₀ hc,
    ENNReal.coe_one, one_pow, one_mul] at h
  exact h

theorem sharp (hk : E k ≠ ∞) (hg : E g ≠ ∞) :
    Young (E (f + k.convolve g)) (E f) (E k * E g) := by
  intro a ha
  by_cases hf : E f = ∞
  · simp [hf, ha.ne']
  obtain ⟨x, hxj, hx, hxt⟩ := he.approx hf
  obtain ⟨y, hyj, hy, hyt⟩ := he.approx hk
  obtain ⟨z, hzj, hz, hzt⟩ := he.approx hg
  apply he.lsc.le (hx.add (hy.convolve hz))
    (ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.const_mul hxt (.inr (by simp))).add
      (ENNReal.Tendsto.mul hyt (.inr hg) hzt (.inr hk))) (.inr (by finiteness)))
  filter_upwards [hyt.eventually (compl_singleton_mem_nhds hk),
    hzt.eventually (compl_singleton_mem_nhds hg)] with i hi hi'
  have h := he.sharp_jordan (jordan_dual (hyj i)) (by rw [he.dual]; exact hi)
    (hxj i) (hzj i) hi' a ha
  rw [Profile.dual_dual, he.dual] at h
  exact h

end Regular

namespace Young

variable {z x y : ℝ≥0∞}

/-- Homogenized Young bound on a step of size d. -/
theorem step {d a : ℝ≥0} (h : Young z x ((d : ℝ≥0∞)^2 * y)) (ha : 0 < a) (hd : 0 < d) :
    z ≤ (a + d) * (↑(a⁻¹) * x + d * y) := by
  have hh := h (a/d) (by positivity)
  have e : (a/d : ℝ≥0) + 1 = (a+d)*d⁻¹ := by field_simp
  have e' : (a/d : ℝ≥0)⁻¹ = d*a⁻¹ := by field_simp
  have e'' : (↑(d⁻¹) : ℝ≥0∞) * d = 1 := by exact_mod_cast inv_mul_cancel₀ hd.ne'
  norm_cast at hh
  rw [e, e'] at hh
  push_cast at hh
  convert hh using 1
  rw [sq, mul_assoc, mul_assoc (d : ℝ≥0∞) _ x, mul_assoc (d : ℝ≥0∞) _ y,
    ← mul_add, ← mul_assoc (↑(d⁻¹) : ℝ≥0∞), e'', one_mul]

private theorem sq_le {r s : ℝ≥0} (h : Young z ((r:ℝ≥0∞)^2) ((s:ℝ≥0∞)^2)) :
    z ≤ (r + s)^2 := by
  have hc : Continuous (fun t : ℝ≥0 ↦ (((r+t)+(s+t))^2 : ℝ≥0)) := by fun_prop
  have ht := ENNReal.tendsto_coe.mpr ((hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))
  simp only [add_zero, ENNReal.coe_pow, ENNReal.coe_add] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  let a := (r+t)/(s+t)
  have e : (a+1)*(a⁻¹*(r+t)^2 + (s+t)^2) = ((r+t)+(s+t))^2 := by
    unfold a
    field_simp
  apply (h a (by unfold a; positivity)).trans
  exact_mod_cast (show (a+1)*(a⁻¹*r^2+s^2) ≤ _ from (by gcongr <;> exact le_self_add :
    (a+1)*(a⁻¹*r^2+s^2) ≤ (a+1)*(a⁻¹*(r+t)^2+(s+t)^2)).trans_eq e)

theorem optimized (h : Young z x y) :
    z ≤ (x ^ ((1:ℝ)/2) + y ^ ((1:ℝ)/2))^2 := by
  have hs (w : ℝ≥0∞) : (w ^ ((1:ℝ)/2))^2 = w := by
    rw [← ENNReal.rpow_mul_natCast]; norm_num
  rw [← hs x, ← hs y] at h
  generalize x ^ ((1:ℝ)/2) = r, y ^ ((1:ℝ)/2) = s at *
  cases r with
  | top => simp
  | coe r =>
    cases s with
    | top => simp
    | coe s => exact sq_le h

theorem zero (h : Young z 0 y) : z ≤ y :=
  h.optimized.trans_eq (by rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_add,
    ← ENNReal.rpow_mul_natCast]; norm_num)

theorem sqrt_le (h : Young z x y) :
    z ^ ((1:ℝ)/2) ≤ x ^ ((1:ℝ)/2) + y ^ ((1:ℝ)/2) :=
  (ENNReal.rpow_le_rpow h.optimized (by norm_num : 0 ≤ (1:ℝ)/2)).trans_eq
    (by rw [← ENNReal.rpow_natCast_mul]; norm_num)

end Young
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Law
