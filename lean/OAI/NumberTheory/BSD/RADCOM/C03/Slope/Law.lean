module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawDefs
public import Mathlib.Analysis.Convex.Function
import OAI.NumberTheory.HeckeWeil.AR.StrikeExist

/-!
# Slope law basics
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

lemma mass_nonneg : 0 ≤ a.mass := measureReal_nonneg
lemma measureReal_le_mass (S : Set ℝ) : a.μ.real S ≤ a.mass :=
  measureReal_mono (subset_univ S)

lemma call_int (t : ℝ) : Integrable (fun x ↦ max (x - t) 0) a.μ :=
  OAI.NumberTheory.HeckeWeil.AR.Strike.payoff a.integrable t
lemma put_int (t : ℝ) : Integrable (fun x ↦ max (t - x) 0) a.μ :=
  ((integrable_const _).sub a.integrable).sup (integrable_const 0)
lemma dev_int (t : ℝ) : Integrable (fun x ↦ |x - t|) a.μ :=
  (a.integrable.sub (integrable_const _)).abs

lemma call_nonneg (t : ℝ) : 0 ≤ a.call t :=
  integral_nonneg fun _ ↦ le_max_right ..
lemma put_nonneg (t : ℝ) : 0 ≤ a.put t :=
  integral_nonneg fun _ ↦ le_max_right ..
lemma dev_nonneg (t : ℝ) : 0 ≤ a.dev t :=
  integral_nonneg fun _ ↦ abs_nonneg ..

lemma call_antitone : Antitone a.call := fun _ _ h ↦
  integral_mono (a.call_int _) (a.call_int _)
    (fun _ ↦ max_le_max (sub_le_sub_left h _) le_rfl)

lemma put_monotone : Monotone a.put := fun _ _ h ↦
  integral_mono (a.put_int _) (a.put_int _)
    (fun _ ↦ max_le_max (sub_le_sub_right h _) le_rfl)

lemma parity (t : ℝ) : a.call t - a.put t = a.moment - a.mass * t := by
  rw [call, put, moment, mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub a.integrable (integrable_const _),
    ← integral_sub (a.call_int _) (a.put_int _)]
  congr 1; funext x; grind

lemma call_add_put (t : ℝ) : a.call t + a.put t = a.dev t := by
  rw [call, put, dev, ← integral_add (a.call_int _) (a.put_int _)]
  congr 1; funext x; grind

lemma call_le_dev (t : ℝ) : a.call t ≤ a.dev t :=
  (le_add_of_nonneg_right (a.put_nonneg _)).trans_eq (a.call_add_put _)
lemma put_le_dev (t : ℝ) : a.put t ≤ a.dev t :=
  (le_add_of_nonneg_left (a.call_nonneg _)).trans_eq (a.call_add_put _)

lemma moment_eq : a.moment = a.call 0 - a.put 0 := by simp [a.parity]
lemma put_eq (t : ℝ) : a.put t = a.call t - (a.moment - a.mass * t) := by
  rw [← a.parity]; ring

lemma moment_sub_le_call (t : ℝ) : a.moment - a.mass * t ≤ a.call t := by
  rw [← a.parity]; exact sub_le_self _ (a.put_nonneg _)
lemma le_dev (t : ℝ) : |a.moment - a.mass * t| ≤ a.dev t := by
  rw [← a.parity, ← a.call_add_put]
  have := abs_add_le (a.call t) (-a.put t)
  rwa [abs_neg, abs_of_nonneg (a.put_nonneg t), abs_of_nonneg (a.call_nonneg t)] at this

@[simp] lemma mass_zero : (0 : SLaw).mass = 0 := by simp [mass]
@[simp] lemma mass_dirac (x) : (dirac x).mass = 1 := by simp [mass]
@[simp] lemma mass_one : (1 : SLaw).mass = 1 := by simp [mass]
@[simp] lemma mass_add : (a + b).mass = a.mass + b.mass :=
  by simp [mass, Measure.real, ENNReal.toReal_add]
@[simp] lemma mass_smul (r : ℝ≥0) : (r • a).mass = r * a.mass :=
  measureReal_nnreal_smul_apply _
lemma mass_scale {r : ℝ} (hr : 0 ≤ r) : (a.scale r).mass = r * a.mass := by
  rw [scale, mass_smul, Real.coe_toNNReal _ hr]
lemma mass_normalize : a.normalize.mass = a.mass / a.mass := by
  rw [normalize, mass_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

@[simp] lemma moment_zero : (0 : SLaw).moment = 0 := by simp [moment]
@[simp] lemma moment_dirac (x) : (dirac x).moment = x := by simp [moment]
@[simp] lemma moment_one : (1 : SLaw).moment = 0 := by simp [moment]
@[simp] lemma moment_add : (a + b).moment = a.moment + b.moment :=
  integral_add_measure a.integrable b.integrable
@[simp] lemma moment_smul (r : ℝ≥0) : (r • a).moment = r * a.moment :=
  integral_smul_nnreal_measure _ _
lemma moment_scale {r : ℝ} (hr : 0 ≤ r) : (a.scale r).moment = r * a.moment := by
  rw [scale, moment_smul, Real.coe_toNNReal _ hr]
lemma moment_normalize : a.normalize.moment = a.moment / a.mass := by
  rw [normalize, moment_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

@[simp] lemma call_zero (t) : (0 : SLaw).call t = 0 := by simp [call]
@[simp] lemma call_dirac (x) (t) : (dirac x).call t = max (x - t) 0 := by simp [call]
@[simp] lemma call_one (t) : (1 : SLaw).call t = max (-t) 0 := by simp [call]
@[simp] lemma call_add (t) : (a + b).call t = a.call t + b.call t :=
  integral_add_measure (a.call_int t) (b.call_int t)
@[simp] lemma call_smul (r : ℝ≥0) (t) : (r • a).call t = r * a.call t :=
  integral_smul_nnreal_measure _ _
lemma call_scale {r : ℝ} (hr : 0 ≤ r) (t) : (a.scale r).call t = r * a.call t := by
  rw [scale, call_smul, Real.coe_toNNReal _ hr]
lemma call_normalize (t) : a.normalize.call t = a.call t / a.mass := by
  rw [normalize, call_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

@[simp] lemma put_zero (t) : (0 : SLaw).put t = 0 := by simp [put]
@[simp] lemma put_dirac (x) (t) : (dirac x).put t = max (t - x) 0 := by simp [put]
@[simp] lemma put_one (t) : (1 : SLaw).put t = max t 0 := by simp [put]
@[simp] lemma put_add (t) : (a + b).put t = a.put t + b.put t :=
  integral_add_measure (a.put_int t) (b.put_int t)
@[simp] lemma put_smul (r : ℝ≥0) (t) : (r • a).put t = r * a.put t :=
  integral_smul_nnreal_measure _ _
lemma put_scale {r : ℝ} (hr : 0 ≤ r) (t) : (a.scale r).put t = r * a.put t := by
  rw [scale, put_smul, Real.coe_toNNReal _ hr]
lemma put_normalize (t) : a.normalize.put t = a.put t / a.mass := by
  rw [normalize, put_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

@[simp] lemma dev_zero (t) : (0 : SLaw).dev t = 0 := by simp [dev]
@[simp] lemma dev_dirac (x) (t) : (dirac x).dev t = |x - t| := by simp [dev]
@[simp] lemma dev_one (t) : (1 : SLaw).dev t = |t| := by simp [dev]
@[simp] lemma dev_add (t) : (a + b).dev t = a.dev t + b.dev t :=
  integral_add_measure (a.dev_int t) (b.dev_int t)
@[simp] lemma dev_smul (r : ℝ≥0) (t) : (r • a).dev t = r * a.dev t :=
  integral_smul_nnreal_measure _ _
lemma dev_scale {r : ℝ} (hr : 0 ≤ r) (t) : (a.scale r).dev t = r * a.dev t := by
  rw [scale, dev_smul, Real.coe_toNNReal _ hr]
lemma dev_normalize (t) : a.normalize.dev t = a.dev t / a.mass := by
  rw [normalize, dev_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

lemma μ_scale (r) : (a.scale r).μ = r.toNNReal • a.μ := rfl
lemma μ_normalize : a.normalize.μ = a.mass⁻¹.toNNReal • a.μ := rfl

section
variable {ι : Type*} (s : Finset ι) (f : ι → SLaw)
@[simp] lemma μ_sum : (∑ i ∈ s, f i).μ = ∑ i ∈ s, (f i).μ :=
  map_sum (⟨⟨fun u => u.μ, μ_zero⟩, μ_add⟩ : SLaw →+ _) _ _
@[simp] lemma mass_sum : (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass :=
  map_sum (⟨⟨fun u => u.mass, mass_zero⟩, mass_add⟩ : SLaw →+ _) _ _
@[simp] lemma moment_sum : (∑ i ∈ s, f i).moment = ∑ i ∈ s, (f i).moment :=
  map_sum (⟨⟨fun u => u.moment, moment_zero⟩, moment_add⟩ : SLaw →+ _) _ _
@[simp] lemma call_sum (t) : (∑ i ∈ s, f i).call t = ∑ i ∈ s, (f i).call t :=
  map_sum (⟨⟨fun u => u.call t, call_zero t⟩, fun _ _ ↦ call_add _ _ _⟩ : SLaw →+ _) _ _
@[simp] lemma put_sum (t) : (∑ i ∈ s, f i).put t = ∑ i ∈ s, (f i).put t :=
  map_sum (⟨⟨fun u => u.put t, put_zero t⟩, fun _ _ ↦ put_add _ _ _⟩ : SLaw →+ _) _ _
@[simp] lemma dev_sum (t) : (∑ i ∈ s, f i).dev t = ∑ i ∈ s, (f i).dev t :=
  map_sum (⟨⟨fun u => u.dev t, dev_zero t⟩, fun _ _ ↦ dev_add _ _ _⟩ : SLaw →+ _) _ _
end

@[simp] lemma mass_eq_zero : a.mass = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ext ?_, by rintro rfl; simp⟩
  rwa [mass, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h

lemma mass_pos : 0 < a.mass ↔ a ≠ 0 := by
  rw [a.mass_nonneg.lt_iff_ne, ne_comm, Ne, mass_eq_zero]

instance : Nontrivial SLaw := ⟨0, 1, by intro h; simpa using congrArg mass h⟩

lemma call_ext {a b : SLaw} (h : ∀ t, a.call t = b.call t) : a = b :=
  ext (OAI.NumberTheory.HeckeWeil.AR.Strike.ext a.integrable b.integrable h)

instance : IsCancelAdd SLaw := by
  refine { add_left_cancel := ?_, add_right_cancel := ?_ }
  all_goals
    intros x y z h
    apply call_ext
    intro t
    simpa using congrArg (fun a => a.call t) h

@[simp] lemma add_eq_zero : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← mass_eq_zero, mass_add, add_eq_zero_iff_of_nonneg a.mass_nonneg b.mass_nonneg]
  simp

lemma scale_mass_normalize : a.normalize.scale a.mass = a := by
  by_cases h : a = 0
  · simp [h, scale]
  apply call_ext
  intro t
  rw [call_scale _ a.mass_nonneg, call_normalize,
    mul_div_cancel₀ _ (a.mass_pos.mpr h).ne']

@[simp] lemma normalize_zero : (0 : SLaw).normalize = 0 := by simp [normalize, scale]

section
variable (f : ℝ → ℝ) (hf : Integrable f a.μ)
@[simp] lemma μ_map : (a.map f hf).μ = a.μ.map f := rfl
@[simp] lemma mass_map : (a.map f hf).mass = a.mass := by
  rw [mass, μ_map, Measure.real, Measure.map_apply_of_aemeasurable hf.aemeasurable
    MeasurableSet.univ, preimage_univ]
  rfl
@[simp] lemma moment_map : (a.map f hf).moment = ∫ x, f x ∂a.μ :=
  integral_map hf.aemeasurable (by fun_prop)
@[simp] lemma call_map (t) : (a.map f hf).call t = ∫ x, max (f x - t) 0 ∂a.μ :=
  integral_map hf.aemeasurable (by fun_prop)
@[simp] lemma put_map (t) : (a.map f hf).put t = ∫ x, max (t - f x) 0 ∂a.μ :=
  integral_map hf.aemeasurable (by fun_prop)
@[simp] lemma dev_map (t) : (a.map f hf).dev t = ∫ x, |f x - t| ∂a.μ :=
  integral_map hf.aemeasurable (by fun_prop)
end

@[simp] lemma μ_reflect : a.reflect.μ = a.μ.map (- ·) := rfl
@[simp] lemma mass_reflect : a.reflect.mass = a.mass := mass_map ..
@[simp] lemma moment_reflect : a.reflect.moment = -a.moment := by
  rw [reflect, moment_map]; exact integral_neg _
@[simp] lemma call_reflect (t) : a.reflect.call t = a.put (-t) := by
  rw [reflect, call_map, put]; congr 1; funext; congr 1; ring
@[simp] lemma put_reflect (t) : a.reflect.put t = a.call (-t) := by
  rw [reflect, put_map, call]; congr 1; funext; congr 1; ring
@[simp] lemma dev_reflect (t) : a.reflect.dev t = a.dev (-t) := by
  rw [← call_add_put, call_reflect, put_reflect, add_comm, call_add_put]

lemma reflect_involutive : Function.Involutive reflect := by
  intro a; exact call_ext (by simp)
@[simp] lemma reflect_reflect : a.reflect.reflect = a := reflect_involutive a

lemma put_ext {a b : SLaw} (h : ∀ t, a.put t = b.put t) : a = b :=
  reflect_involutive.injective (call_ext (by simp [h]))

@[simp] lemma reflect_zero : reflect 0 = 0 := call_ext (by simp)
@[simp] lemma reflect_dirac (x) : (dirac x).reflect = dirac (-x) :=
  call_ext fun _ ↦ by rw [call_reflect, put_dirac, call_dirac]; congr 1; ring
@[simp] lemma reflect_one : reflect 1 = 1 := call_ext (by simp)
@[simp] lemma reflect_add : (a + b).reflect = a.reflect + b.reflect := call_ext (by simp)
@[simp] lemma reflect_smul (c : ℝ≥0) : (c • a).reflect = c • a.reflect := call_ext (by simp)

lemma upper_iff (t) : a.Upper t ↔ a.call t = 0 :=
  (OAI.NumberTheory.HeckeWeil.AR.Strike.ae_le_iff a.integrable t).symm
lemma lower_iff (t) : a.Lower t ↔ a.put t = 0 := by
  rw [put, integral_eq_zero_iff_of_nonneg (f := fun x ↦ max (t - x) 0)
    (fun _ ↦ le_max_right ..) (a.put_int _)]
  exact eventually_congr (.of_forall fun _ ↦ (max_eq_right_iff.trans sub_nonpos).symm)

lemma upper_reflect_iff (t) : a.reflect.Upper t ↔ a.Lower (-t) := by
  rw [upper_iff, lower_iff, call_reflect]
lemma lower_reflect_iff (t) : a.reflect.Lower t ↔ a.Upper (-t) := by
  rw [upper_iff, lower_iff, put_reflect]

section
variable {a b}
lemma Upper.call (h : a.Upper t) : a.call t = 0 := (a.upper_iff _).mp h
lemma Lower.put (h : a.Lower t) : a.put t = 0 := (a.lower_iff _).mp h
lemma Upper.moment (h : a.Upper t) : a.moment ≤ a.mass * t := by
  rw [← sub_nonpos, ← a.parity, h.call]; exact sub_nonpos.mpr (a.put_nonneg _)
lemma Lower.moment (h : a.Lower t) : a.mass * t ≤ a.moment := by
  rw [← sub_nonneg, ← a.parity, h.put, sub_zero]; exact a.call_nonneg _

lemma Upper.mono (h : a.Upper s) (hst : s ≤ t) : a.Upper t :=
  Eventually.mono h (fun _ hx ↦ le_trans hx hst)
lemma Lower.mono (h : a.Lower s) (hts : t ≤ s) : a.Lower t :=
  Eventually.mono h (fun _ hx ↦ le_trans hts hx)

lemma Upper.lower (h : a.Upper t) (hm : a.moment = a.mass * t) : a.Lower t := by
  rw [lower_iff, put_eq, h.call, hm, sub_self, sub_self]
lemma Lower.upper (h : a.Lower t) (hm : a.moment = a.mass * t) : a.Upper t := by
  have := a.parity t
  rw [hm, sub_self, h.put, sub_zero] at this
  exact (a.upper_iff _).mpr this
end

lemma dev_eq_zero (t) : a.dev t = 0 ↔ a.Upper t ∧ a.Lower t := by
  rw [upper_iff, lower_iff, ← call_add_put,
    add_eq_zero_iff_of_nonneg (a.call_nonneg _) (a.put_nonneg _)]

lemma eq_dirac {a : SLaw} (hl : a.Lower t) (hu : a.Upper t) :
    a = (dirac t).scale a.mass := by
  apply call_ext
  intro s
  rw [call_scale _ a.mass_nonneg, call_dirac]
  rcases le_total t s with h|h
  · rw [(hu.mono h).call, max_eq_right (sub_nonpos.mpr h), mul_zero]
  have := a.parity s
  rw [(hl.mono h).put, sub_zero, le_antisymm hu.moment hl.moment] at this
  rw [max_eq_left (sub_nonneg.mpr h), this, mul_sub]

lemma dev_interval {a : SLaw} (hl : a.Lower s) (hu : a.Upper t) {x : ℝ}
    (hx : x ∈ Icc s t) : a.dev x ≤ a.mass * (t - s) := by
  rw [mass, ← smul_eq_mul, ← integral_const]
  apply integral_mono_ae (a.dev_int _) (integrable_const _)
  filter_upwards [hl, hu] with y hyl hyu
  exact abs_sub_le_iff.mpr ⟨sub_le_sub hyu hx.1, sub_le_sub hx.2 hyl⟩

@[simp] lemma upper_zero (t) : (0 : SLaw).Upper t := by simp [upper_iff]
@[simp] lemma lower_zero (t) : (0 : SLaw).Lower t := by simp [lower_iff]
@[simp] lemma upper_dirac_iff (s t) : (dirac s).Upper t ↔ s ≤ t := by simp [upper_iff]
@[simp] lemma lower_dirac_iff (s t) : (dirac s).Lower t ↔ t ≤ s := by simp [lower_iff]

@[simp] lemma upper_add_iff (t) : (a + b).Upper t ↔ a.Upper t ∧ b.Upper t := by
  simp only [upper_iff, call_add, add_eq_zero_iff_of_nonneg (a.call_nonneg _) (b.call_nonneg _)]
@[simp] lemma lower_add_iff (t) : (a + b).Lower t ↔ a.Lower t ∧ b.Lower t := by
  simp only [lower_iff, put_add, add_eq_zero_iff_of_nonneg (a.put_nonneg _) (b.put_nonneg _)]

@[simp] lemma μ_restrict (S) : (a.restrict S).μ = a.μ.restrict S := rfl
@[simp] lemma mass_restrict (S) : (a.restrict S).mass = a.μ.real S := by simp [mass]
lemma restrict_add_compl {S} (hS : MeasurableSet S) : a.restrict S + a.restrict Sᶜ = a :=
  ext (Measure.restrict_add_restrict_compl hS)
lemma lower_restrict_Ici (t) : (a.restrict (Ici t)).Lower t :=
  ae_restrict_mem measurableSet_Ici
lemma upper_restrict_Iic (t) : (a.restrict (Iic t)).Upper t :=
  ae_restrict_mem measurableSet_Iic

lemma call_secant (hst : s < t) :
    (a.call s - a.call t) / (t - s) ∈ Icc (a.μ.real (Ici t)) (a.μ.real (Ioi s)) :=
  OAI.NumberTheory.HeckeWeil.AR.Strike.secant a.integrable hst

lemma call_spread (hst : s ≤ t) :
    a.call s - a.call t ∈
      Icc (a.μ.real (Ici t) * (t - s)) (a.μ.real (Ioi s) * (t - s)) := by
  change OAI.NumberTheory.HeckeWeil.AR.strike a.μ s - OAI.NumberTheory.HeckeWeil.AR.strike a.μ t ∈ _
  rw [OAI.NumberTheory.HeckeWeil.AR.Strike.strike_sub a.integrable]
  exact OAI.NumberTheory.HeckeWeil.AR.Strike.spread_bounds hst

lemma call_secant_left (t) :
    Tendsto (fun s ↦ (a.call s - a.call t) / (t - s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) :=
  OAI.NumberTheory.HeckeWeil.AR.Strike.slope_left a.integrable t

lemma call_lip (s t) : |a.call s - a.call t| ≤ a.mass * |s - t| := by
  wlog h : s ≤ t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this a _ _ (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (a.call_antitone h)), abs_sub_comm s,
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact (a.call_spread h).2.trans
    (mul_le_mul_of_nonneg_right (a.measureReal_le_mass _) (sub_nonneg.mpr h))

lemma put_lip (s t) : |a.put s - a.put t| ≤ a.mass * |s - t| := by
  simpa only [call_reflect, neg_neg, mass_reflect, neg_sub_neg, abs_sub_comm t]
    using a.reflect.call_lip (-s) (-t)

lemma dev_lip (s t) : |a.dev s - a.dev t| ≤ a.mass * |s - t| := by
  wlog h : s ≤ t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this a _ _ (le_of_not_ge h)
  rw [← a.call_add_put, ← a.call_add_put, abs_le]
  have := (abs_le.mp (a.call_lip s t)).2
  have := (abs_le.mp (a.put_lip s t)).1
  constructor
  · linarith [a.call_antitone h]
  · linarith [a.put_monotone h]

lemma dev_le (s t) : a.dev s ≤ a.dev t + a.mass * |s - t| :=
  sub_le_iff_le_add'.mp (abs_le.mp (a.dev_lip s t)).2

lemma call_lipschitz : LipschitzWith ⟨a.mass, a.mass_nonneg⟩ a.call :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by rw [Real.dist_eq, Real.dist_eq]; exact a.call_lip s t
lemma put_lipschitz : LipschitzWith ⟨a.mass, a.mass_nonneg⟩ a.put :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by rw [Real.dist_eq, Real.dist_eq]; exact a.put_lip s t
lemma dev_lipschitz : LipschitzWith ⟨a.mass, a.mass_nonneg⟩ a.dev :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by rw [Real.dist_eq, Real.dist_eq]; exact a.dev_lip s t

lemma call_continuous : Continuous a.call := a.call_lipschitz.continuous
lemma put_continuous : Continuous a.put := a.put_lipschitz.continuous
lemma dev_continuous : Continuous a.dev := a.dev_lipschitz.continuous

lemma call_convex : ConvexOn ℝ univ a.call := by
  apply convexOn_of_slope_mono_adjacent convex_univ
  intro x y z _ _ hxy hyz
  rw [← neg_le_neg_iff, ← neg_div, ← neg_div, neg_sub, neg_sub]
  exact (a.call_secant hyz).2.trans
    ((measureReal_mono Ioi_subset_Ici_self).trans (a.call_secant hxy).1)

lemma put_convex : ConvexOn ℝ univ a.put := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ x y hx hy h
  simpa only [smul_neg, ← neg_add, call_reflect, neg_neg] using
    a.reflect.call_convex.2 (mem_univ (-s)) (mem_univ (-t)) hx hy h

lemma dev_convex : ConvexOn ℝ univ a.dev := by
  rw [← funext (a.call_add_put)]
  exact a.call_convex.add a.put_convex

lemma call_tail : Tendsto a.call atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := a.μ)]
  unfold call
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ max (x - 0) 0)
    (.of_forall fun t ↦ (a.call_int _).1) _ (a.call_int 0)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop x] with t ht
    exact (max_eq_right (sub_nonpos.mpr ht)).symm
  · filter_upwards [eventually_ge_atTop 0] with t ht
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
    exact max_le_max (sub_le_sub_left ht _) le_rfl

lemma put_neg_tail : Tendsto (fun t ↦ a.put (-t)) atTop (𝓝 0) := by
  simpa only [funext a.call_reflect] using a.reflect.call_tail

lemma put_tail : Tendsto a.put atBot (𝓝 0) := by
  simpa [Function.comp_def] using a.put_neg_tail.comp tendsto_neg_atBot_atTop

lemma exists_law {C P : ℝ → ℝ} {m M : ℝ} (hm : 0 ≤ m)
    (hc0 : ∀ t, 0 ≤ C t) (hp0 : ∀ t, 0 ≤ P t)
    (hc : Antitone C) (hp : Monotone P)
    (hpar : ∀ t, C t - P t = M - m * t)
    (hconv : ConvexOn ℝ univ C)
    (hcp : Tendsto C atTop (𝓝 0))
    (hpn : Tendsto P atBot (𝓝 0)) :
    ∃ a : SLaw, a.call = C ∧ a.put = P ∧ a.mass = m ∧ a.moment = M := by
  have h : OAI.NumberTheory.HeckeWeil.AR.PricePair C (fun t ↦ P (-t)) m M := {
    rate := hm
    call_nonneg := hc0
    put_nonneg := fun _ ↦ hp0 _
    anti_call := hc
    anti_put := fun _ _ h ↦ hp (neg_le_neg h)
    parity := by simpa
    cont := by
      apply LipschitzWith.continuous (K := ⟨m, hm⟩)
      refine LipschitzWith.of_dist_le_mul ?_
      intro s t
      rw [Real.dist_eq, Real.dist_eq]
      change |C s - C t| ≤ m * |s - t|
      rcases le_total s t with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr (hc h)),
          abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hp h, hpar s, hpar t]
      · rw [abs_of_nonpos (sub_nonpos.mpr (hc h)),
          abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hp h, hpar s, hpar t]
    convex := hconv
    call_tail := hcp
    put_tail := hpn.comp tendsto_neg_atTop_atBot
  }
  let a : SLaw := ⟨_, h.int⟩
  have e : a.call = C := funext h.call
  have r : a.mass = m := h.mass
  have d : a.moment = M := h.mean
  refine ⟨a, e, ?_, r, d⟩
  funext t; rw [a.put_eq, r, d, e, ← hpar]; ring

end OAI.NumberTheory.BSD.RADCOM.SLaw
