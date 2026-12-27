module

public import Mathlib.Analysis.Complex.Periodic

/-!
# `qexp`, high half-planes, and a tip at 0
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Function.Periodic Complex Filter
open scoped Real Topology

abbrev high : Filter ℂ := comap im atTop

lemma tendsto_im : Tendsto im high atTop := tendsto_comap

lemma eventually_high {p : ℂ → Prop} :
    (∀ᶠ z in high, p z) ↔ ∃ Y, ∀ z, Y < z.im → p z := by
  constructor
  · intro h
    obtain ⟨Y,hY⟩ := eventually_atTop.1 (eventually_comap.mp h)
    exact ⟨Y, fun z hz => hY _ hz.le z rfl⟩
  · rintro ⟨Y,hY⟩
    exact (tendsto_im.eventually (eventually_gt_atTop Y)).mono fun z hz => hY z hz

lemma high_im (Y : ℝ) : ∀ᶠ z in high, Y < z.im :=
  tendsto_im.eventually (eventually_gt_atTop Y)

lemma high_add (a : ℂ) : Tendsto (· + a) high high :=
  tendsto_comap_iff.mpr (tendsto_atTop_add_const_right _ _ tendsto_im)

lemma high_mul {a : ℝ} (ha : 0 < a) : Tendsto (fun z : ℂ => a*z) high high := by
  rw [tendsto_comap_iff]
  simpa [Function.comp_def] using tendsto_im.const_mul_atTop ha

lemma high_div {a : ℝ} (ha : 0 < a) : Tendsto (fun z : ℂ => z / a) high high := by
  rw [tendsto_comap_iff]
  simpa [Function.comp_def] using tendsto_im.atTop_div_const ha

lemma high_ray : Tendsto (fun x : ℝ => (x : ℂ)*I) atTop high := by
  rw [tendsto_comap_iff]
  simp [Function.comp_def]
  exact tendsto_id

instance : high.NeBot := high_ray.neBot

def qexp (z : ℂ) := exp (2 * π * I * z)

variable (z w : ℂ)

lemma qexp_div (a : ℝ) : qexp (z / a) = qParam a z := by
  rw [qexp, qParam, mul_div_assoc]

lemma qexp_eq_qParam : qexp = qParam 1 := by
  funext z
  simp [qexp, qParam]

@[simp] lemma qexp_ne : qexp z ≠ 0 := exp_ne_zero _

lemma norm_qexp : ‖qexp z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [qexp_eq_qParam, norm_qParam, div_one]; ring_nf

lemma norm_qexp_lt (Y : ℝ) : ‖qexp z‖ < Real.exp (-(2 * π * Y)) ↔ Y < z.im := by
  rw [norm_qexp, Real.exp_lt_exp, neg_lt_neg_iff,
      mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * π)]

lemma qexp_tendsto : Tendsto qexp high (𝓝[≠] 0) := by
  rw [qexp_eq_qParam]; exact qParam_tendsto zero_lt_one

lemma qexp_tendsto_zero : Tendsto qexp high (𝓝 0) := qexp_tendsto.mono_right nhdsWithin_le_nhds

@[fun_prop] lemma continuous_qexp : Continuous qexp := by unfold qexp; fun_prop

lemma strict_qexp : HasStrictDerivAt qexp (qexp z * (2 * π * I)) z := by
  simpa using! ((hasStrictDerivAt_id z).const_mul (2 * π * I)).cexp

lemma analyticAt_qexp : AnalyticAt ℂ qexp z := by unfold qexp; fun_prop

lemma qexp_add : qexp (z + w) = qexp z * qexp w := by rw [qexp, mul_add, exp_add]; rfl
lemma qexp_nat_mul (n : ℕ) : qexp (n * z) = qexp z ^ n := by
  rw [qexp, mul_left_comm, exp_nat_mul]; rfl
lemma qexp_int_mul (n : ℤ) : qexp (n * z) = qexp z ^ n := by
  rw [qexp, mul_left_comm, exp_int_mul]; rfl

@[simp] lemma qexp_zero : qexp 0 = 1 := by simp [qexp]
@[simp] lemma qexp_one : qexp 1 = 1 := by simp [qexp]
@[simp] lemma qexp_add_one : qexp (z + 1) = qexp z := by simp [qexp_add]

lemma qexp_ray (x : ℝ) : qexp (x * I) = Real.exp (-(2 * π * x)) := by
  rw [qexp, ofReal_exp]
  congr 1; push_cast
  rw [mul_mul_mul_comm, I_mul_I]; ring

lemma qexp_eq : qexp z = qexp w ↔ ∃ n : ℤ, z = w + n := by
  rw [qexp, qexp, exp_eq_exp_iff_exists_int]
  apply exists_congr; intro n
  rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' two_pi_I_ne_zero]

@[simp] lemma qexp_add_int (n : ℤ) : qexp (z + n) = qexp z := (qexp_eq ..).mpr ⟨n,rfl⟩

def qlog : ℂ → ℂ := invQParam 1

lemma qexp_qlog {x : ℂ} (hx : x ≠ 0) : qexp (qlog x) = x := by
  rw [qexp_eq_qParam]; exact qParam_right_inv one_ne_zero hx

lemma qlog_tendsto : Tendsto qlog (𝓝[≠] 0) high := invQParam_tendsto zero_lt_one

lemma qexp_high : high.map qexp = 𝓝[≠] 0 := by
  refine le_antisymm qexp_tendsto ?_
  have h : Tendsto (qexp ∘ qlog) _ (high.map qexp) :=
    tendsto_map.comp qlog_tendsto
  have h' : Tendsto id (𝓝[≠] 0) (high.map qexp) :=
    h.congr' (eventually_mem_nhdsWithin.mono fun _ => qexp_qlog)
  rwa [tendsto_id'] at h'

/-- Half-plane chart around 0, with selected basepoint. -/
structure Tip (U : Set ℂ) where
  floor : ℝ
  hb : ℝ
  lt : floor < hb
  mem {z : ℂ} (high : floor < z.im) : qexp z ∈ U

namespace Tip
variable {U : Set ℂ} (t : Tip U)

def half : Set ℂ := {z | t.floor < z.im}

lemma open_half : IsOpen t.half := isOpen_lt continuous_const continuous_im

lemma convex_half : Convex ℝ t.half :=
  convex_halfSpace_gt (imCLM.isLinear) _

def zbase : ℂ := t.hb * I

@[simp] lemma im_zbase : t.zbase.im = t.hb := by simp [zbase]
lemma zbase_lt : t.floor < t.zbase.im := t.im_zbase.symm ▸ t.lt
lemma zbase_mem : t.zbase ∈ t.half := t.zbase_lt

def base : U := ⟨qexp t.zbase, t.mem t.zbase_lt⟩

lemma coe_base : (t.base : ℂ) = qexp t.zbase := rfl
lemma coe_base_real : (t.base : ℂ) = Real.exp (-(2 * π * t.hb)) := qexp_ray _

def radius : ℝ := Real.exp (-(2 * π * t.floor))

lemma radius_pos : 0 < t.radius := Real.exp_pos _

lemma lt_radius {z : ℂ} : ‖qexp z‖ < t.radius ↔ t.floor < z.im := norm_qexp_lt ..

lemma base_lt_radius : ‖(t.base : ℂ)‖ < t.radius := t.lt_radius.mpr t.zbase_lt

lemma of_lt_radius {x : ℂ} (h : ‖x‖ < t.radius) (hx : x ≠ 0) : x ∈ U := by
  rw [← qexp_qlog hx] at h ⊢
  exact t.mem (t.lt_radius.mp h)

lemma exists_floor (h : U ∈ 𝓝[≠] 0) (Y : ℝ) : ∃ t : Tip U, Y < t.floor := by
  obtain ⟨y,hy⟩ := eventually_high.mp (qexp_tendsto.eventually h)
  obtain ⟨a,ha⟩ := exists_gt (max Y y)
  obtain ⟨b,hb⟩ := exists_gt a
  obtain ⟨haY,hay⟩ := max_lt_iff.mp ha
  exact ⟨⟨a, b, hb, fun hz => hy _ (hay.trans hz)⟩, haY⟩

lemma mem_punctured [h : Fact Uᶜ.Finite] : U ∈ 𝓝[≠] 0 := by
  have hp : (Uᶜ \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
    h.out.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp, self_mem_nhdsWithin] with _ hx hx'
  exact not_not.mp fun h => hx ⟨h,hx'⟩

instance [Fact Uᶜ.Finite] : Nonempty (Tip U) :=
  ⟨(exists_floor mem_punctured 0).choose⟩

end Tip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
