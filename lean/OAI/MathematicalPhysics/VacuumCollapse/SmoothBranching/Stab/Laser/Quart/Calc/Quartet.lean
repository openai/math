module

public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.MeasureTheory.Measure.ProductOrZero
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc.Calc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
import Mathlib.MeasureTheory.Function.L2Space
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Quartet measure

A measure on pairs of pairs of unit directions, imposing momentum balance. The main
property is a Plancherel identity for bounded pair symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc

set_option autoImplicit false

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real

@[expose] public section

section Bounds

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {f : X → E} {g : X → F}

/-- A bounded symbol. -/
structure Bnd (μ : Measure X) (f : X → E) : Prop where
  meas : AEStronglyMeasurable f μ
  range : ∃ K, IsCompact K ∧ ∀ᵐ x ∂μ, f x ∈ K

namespace Bnd

lemma bound (hf : Bnd μ f) : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ c := by
  obtain ⟨K,h,he⟩ := hf.range
  obtain ⟨b,hb⟩ := h.exists_bound_of_continuousOn continuousOn_id
  exact ⟨max b 1,by positivity,he.mono fun x hx ↦ (hb _ hx).trans (le_max_left ..)⟩

lemma of_bound [ProperSpace E] (hm : AEStronglyMeasurable f μ)
    (c : ℝ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c) : Bnd μ f :=
  ⟨hm,_,isCompact_closedBall (0 : E) c,h.mono fun _ ↦ mem_closedBall_zero_iff.mpr⟩

lemma integrable [IsFiniteMeasure μ] (hf : Bnd μ f) : Integrable f μ := by
  obtain ⟨c,_,h⟩ := hf.bound
  exact .of_bound hf.meas c h

lemma congr {f' : X → E} (hf : Bnd μ f) (e : f =ᵐ[μ] f') : Bnd μ f' := by
  obtain ⟨_,h,h'⟩ := hf.range
  refine ⟨hf.meas.congr e,_,h,?_⟩
  filter_upwards [e,h'] with _ eq using eq ▸ id

lemma const (c : E) : Bnd μ (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const,_,isCompact_singleton,ae_of_all _ fun _ ↦ mem_singleton c⟩

lemma comp {p : Y → X} (hf : Bnd μ f) (hp : Measure.QuasiMeasurePreserving p ν μ) :
    Bnd ν (fun x ↦ f (p x)) := by
  obtain ⟨_,h,h'⟩ := hf.range
  exact ⟨hf.meas.comp_quasiMeasurePreserving hp,_,h,hp.ae h'⟩

lemma ac {ν : Measure X} (hf : Bnd μ f) (h : ν ≪ μ) :
    Bnd ν f := by
  obtain ⟨_,k,k'⟩ := hf.range
  exact ⟨hf.meas.mono_ac h,_,k,h.ae_le k'⟩

lemma fst_productOrZero (hf : Bnd μ f) (ν : Measure Y) :
    Bnd (Extensions.MeasureTheory.Measure.productOrZero μ ν) (fun x ↦ f x.1) :=
  hf.comp (Extensions.MeasureTheory.Measure.quasiMeasurePreserving_fst_productOrZero μ ν)

lemma fst (hf : Bnd μ f) (ν : Measure Y) [SFinite ν] :
    Bnd (μ.prod ν) (fun x ↦ f x.1) :=
  hf.comp Measure.quasiMeasurePreserving_fst

lemma snd [SFinite μ] (hf : Bnd μ f) (ν : Measure Y) :
    Bnd (ν.prod μ) (fun x ↦ f x.2) :=
  hf.comp Measure.quasiMeasurePreserving_snd

lemma map (hf : Bnd μ f) {p : E → F} (hp : Continuous p) :
    Bnd μ (fun x ↦ p (f x)) := by
  obtain ⟨_,h,h'⟩ := hf.range
  exact ⟨hp.comp_aestronglyMeasurable hf.meas,_,h.image hp,h'.mono fun _ ↦ mem_image_of_mem p⟩

lemma prod (hf : Bnd μ f) (hg : Bnd μ g) :
    Bnd μ (fun x ↦ (f x, g x)) := by
  obtain ⟨_,h,h'⟩ := hf.range
  obtain ⟨_,k,k'⟩ := hg.range
  exact ⟨hf.meas.prodMk hg.meas,_,h.prod k,h'.and k'⟩

lemma map₂ (hf : Bnd μ f) (hg : Bnd μ g) {p : E × F → G} (hp : Continuous p) :
    Bnd μ (fun x ↦ p (f x, g x)) :=
  (hf.prod hg).map hp

lemma add {g : X → E} (hf : Bnd μ f) (hg : Bnd μ g) : Bnd μ (fun x ↦ f x + g x) :=
  hf.map₂ hg continuous_add

lemma sub {g : X → E} (hf : Bnd μ f) (hg : Bnd μ g) : Bnd μ (fun x ↦ f x - g x) :=
  hf.map₂ hg continuous_sub

lemma mul {R : Type} [NormedRing R] {f g : X → R}
    (hf : Bnd μ f) (hg : Bnd μ g) : Bnd μ (fun x ↦ f x * g x) :=
  hf.map₂ hg continuous_mul

lemma smul [SMul E F] [ContinuousSMul E F] (hf : Bnd μ f) (hg : Bnd μ g) :
    Bnd μ (fun x ↦ f x • g x) :=
  hf.map₂ hg continuous_smul

lemma star [Star E] [ContinuousStar E] (hf : Bnd μ f) :
    Bnd μ (fun x ↦ star (f x)) :=
  hf.map continuous_star

lemma re {f : X → ℂ} (hf : Bnd μ f) :
    Bnd μ (fun x ↦ (f x).re) :=
  hf.map Complex.continuous_re

lemma complex {f : X → ℝ} (hf : Bnd μ f) :
    Bnd μ (fun x ↦ (f x : ℂ)) :=
  hf.map Complex.continuous_ofReal

variable {I : Type}

lemma sum (s : Finset I) {f : I → X → E} (hf : ∀ i, Bnd μ (f i)) :
    Bnd μ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i _ h ih => simp only [Finset.sum_insert h]; exact (hf i).add ih

lemma coord [Fintype I] {f : X → I → E} (hf : Bnd μ f) (i : I) :
    Bnd μ (fun x ↦ f x i) :=
  hf.map (continuous_apply i)

lemma pi [Fintype I] {f : X → I → E} (hf : ∀ i, Bnd μ (fun x ↦ f x i)) :
    Bnd μ f := by
  classical
  have h (i : I) := (hf i).map (F := I → E) (continuous_single (A := fun _ ↦ E) i)
  simpa [Finset.univ_sum_single] using sum Finset.univ h

lemma continuousOn [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] {s : Set X}
    (hf : ContinuousOn f s) (hs : IsCompact s) (ha : ∀ᵐ x ∂μ, x ∈ s) : Bnd μ f :=
  ⟨by rw [← Measure.restrict_eq_self_of_ae_mem ha]
      exact hf.aestronglyMeasurable hs.measurableSet,
    _,hs.image_of_continuousOn hf,ha.mono fun _ ↦ mem_image_of_mem f⟩

lemma round {f : V 3 → E} (hf : ContinuousOn f {d | rad d = 1}) :
    Bnd (roundArea 3) f :=
  continuousOn hf (isCompact_rad_eq _) Round.ae_unit

end Bnd

end Bounds

abbrev Duo := V 3 × V 3
abbrev Quartet := Duo × Duo
abbrev pairs : Measure Duo := (roundArea 3).prod (roundArea 3)

structure Good (a : Duo) : Prop where
  one : rad a.1 = 1
  two : rad a.2 = 1
  ne : a.1 ≠ a.2
  opp : a.1 ≠ -a.2

lemma Good.pos {a : Duo} (h : Good a) : 0 < rad (a.1 - a.2) :=
  rad_pos_iff.mpr (sub_ne_zero.mpr h.ne)

lemma ae_good : ∀ᵐ a ∂pairs, Good a := by
  have n (p : V 3 → V 3) (hp : Continuous p) :
      ∀ᵐ a ∂pairs, a.2 ≠ p a.1 :=
    (Measure.ae_prod_iff_ae_ae (.compl
        (isClosed_eq continuous_snd (hp.comp continuous_fst)).measurableSet)).mpr <|
      ae_of_all _ fun x ↦ compl_mem_ae_iff.mpr (measure_singleton (μ := roundArea 3) (p x))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae Round.ae_unit,
    Measure.quasiMeasurePreserving_snd.ae Round.ae_unit, n _ continuous_id,
    n _ continuous_neg] with a h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,Ne.symm h₃,fun e ↦ h₄ (by rw [e, neg_neg])⟩

lemma bnd_id_pairs : Bnd pairs id :=
  (Bnd.round continuousOn_id |>.fst _).prod (Bnd.round continuousOn_id |>.snd _)

namespace Channel
variable (s : Channel)

def freq (a : Duo) : V 3 :=
  a.1 + (s.sign : ℝ) • a.2

lemma freq_same (a : Duo) : same.freq a = a.1 + a.2 := by simp [freq, sign_same]
lemma freq_mixed (a : Duo) : mixed.freq a = a.1 - a.2 := by
  simp [freq, sign_mixed, sub_eq_add_neg]

lemma abs_sign : |(s.sign : ℝ)| = 1 := by cases s <;> simp [sign_same, sign_mixed]

lemma continuous_freq : Continuous s.freq :=
  continuous_fst.add (continuous_snd.const_smul (s.sign : ℝ))

lemma freq_pos {a : Duo} (h : Good a) : 0 < rad (s.freq a) := by
  cases s
  · rw [freq_same, rad_pos_iff]
    exact mt eq_neg_of_add_eq_zero_left h.opp
  · rw [freq_mixed]; exact h.pos

def lam (a : Duo) : ℝ :=
  rad (s.freq a) ^ 2 - (s.k : ℝ) ^ 2

lemma continuous_lam : Continuous s.lam :=
  ((continuous_rad.comp s.continuous_freq).pow 2).sub continuous_const

lemma lam_mixed (a : Duo) : mixed.lam a = rad (a.1 - a.2) ^ 2 := by
  simp [lam, k_mixed, freq_mixed]

lemma lam_same {a : Duo} (h : Good a) :
    same.lam a = -(rad (a.1 - a.2) ^ 2) := by
  simp only [lam, k_same, Int.cast_ofNat, freq_same, rad_sq, add_dotProduct, dotProduct_add,
    sub_dotProduct, dotProduct_sub, rad_eq_one.mp h.one, rad_eq_one.mp h.two]
  ring

lemma abs_lam {a : Duo} (h : Good a) : |s.lam a| = rad (a.1 - a.2) ^ 2 := by
  cases s <;> simp [lam_mixed, lam_same h]

lemma lam_ne {a : Duo} (h : Good a) : s.lam a ≠ 0 := by
  rw [← abs_pos, s.abs_lam h]; exact pow_pos h.pos _

structure Resonant (q : Quartet) : Prop where
  fst : Good q.1
  snd : Good q.2
  freq : s.freq q.1 = s.freq q.2

lemma Resonant.lam {s : Channel} {q : Quartet} (h : s.Resonant q) :
    s.lam q.1 = s.lam q.2 := by rw [Channel.lam, Channel.lam, h.freq]

end Channel

def osc (p x : V 3) : ℂ :=
  Complex.exp (-Complex.I * ↑(p ⬝ᵥ x))

lemma osc_add (p q x : V 3) : osc (p + q) x = osc p x * osc q x := by
  simp only [osc, add_dotProduct, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma osc_neg (p x : V 3) : osc (-p) x = star (osc p x) := by
  simp [osc, ← Complex.exp_conj]

lemma norm_osc (p x : V 3) : ‖osc p x‖ = 1 := by
  simp [osc, Complex.norm_exp]

lemma osc_cont {X : Type} [TopologicalSpace X] {p q : X → V 3}
    (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun x ↦ osc (p x) (q x)) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp (hp.dotProduct hq))).cexp

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → V 3} {f : X → ℂ}

lemma Bnd.osc (hp : Bnd μ p) (x : V 3) :
    Bnd μ (fun a ↦ osc (p a) x) :=
  hp.map (osc_cont continuous_id continuous_const)

def synth (μ : Measure X) (p : X → V 3) (f : X → ℂ) (x : V 3) : ℂ :=
  ∫ a, osc (p a) x * f a ∂μ

lemma synth_cont [IsFiniteMeasure μ] (hp : Bnd μ p) (hf : Bnd μ f) :
    Continuous (synth μ p f) := by
  refine continuous_of_dominated (fun x ↦ ((hp.osc x).mul hf).meas) ?_
    hf.integrable.norm (ae_of_all _ fun _ ↦ (osc_cont continuous_const continuous_id).mul
      continuous_const)
  exact fun x ↦ ae_of_all _ fun _ ↦ by simp [norm_osc]
end

lemma Channel.bnd_freq (s : Channel) : Bnd pairs s.freq :=
  bnd_id_pairs.map s.continuous_freq

end -- public

namespace Channel
namespace Gauss

/-! Height estimate. For fixed x, radializing x plus a unit direction costs 2π / |x|
with weight t dt. -/

local notation "ρ" => roundArea 3
local notation "ofR" => ENNReal.ofReal

def low (r : ℝ) := |r - 1|
def high (r : ℝ) := r + 1

lemma endpoints {r : ℝ} (hr : 0 ≤ r) : low r ≤ high r := by
  rw [low, high, abs_le]
  constructor <;> linarith

lemma radial {x : V 3} (hx : 0 < rad x) {b : ℝ} (hb : |b| = 1)
    {f : ℝ → ℝ} (hf : Measurable f)
    (g : ℝ → ℝ) (hc : Continuous g)
    (he : ∀ t : ℝ, 0 < t → t * f t = g t)
    (hp : ∀ t : ℝ, 0 < t → 0 ≤ g t) :
    ∫⁻ d, ofR (f (rad (x + b • d))) ∂ρ ≤
      ofR (2 * π / rad x * ∫ t in low (rad x)..high (rad x), g t) := by
  let r := rad x
  have hr : 0 < r := hx
  let s (u : ℝ) := √(r ^ 2 + 1 + 2 * r * u)
  let n := b • dir x
  have hn : rad n = 1 := by
    simp [n, rad_smul, hb, rad_dir (rad_pos_iff.mp hx)]
  have heq (d : V 3) (hd : rad d = 1) : rad (x + b • d) = s (n ⬝ᵥ d) := by
    have h₁ : x ⬝ᵥ (b • d) = r * (n ⬝ᵥ d) := by
      simpa [n, dotProduct_smul, smul_dotProduct, mul_left_comm] using
        congrArg (fun v ↦ v ⬝ᵥ (b • d)) (show x = r • dir x from (rad_smul_dir _).symm)
    dsimp [s]
    conv => lhs; rw [← Real.sqrt_sq (rad_nonneg _)]
    rw [rad_sq, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm _ x, ← rad_sq, h₁, dotProduct_comm (b • d) x, h₁, ← rad_sq,
      rad_smul, hb, hd]
    dsimp [r]; ring_nf
  let u (t : ℝ) := (t ^ 2 - (r ^ 2 + 1)) / (2 * r)
  have hu : ∀ t ∈ Ioo (low r) (high r), HasDerivWithinAt u (t / r) (Ioo (low r) (high r)) t := by
    intro t _
    apply HasDerivAt.hasDerivWithinAt
    convert! ((hasDerivAt_pow 2 t).sub_const (r ^ 2 + 1)).div_const (2 * r) using 1
    field_simp
    ring
  have hpos : ∀ t ∈ Ioo (low r) (high r), 0 < t :=
    fun _ ht ↦ lt_of_le_of_lt (abs_nonneg _) ht.1
  have hu' (t) (ht : 0 < t) : s (u t) = t := by
    dsimp [s, u]
    rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel, Real.sqrt_sq ht.le]
  have inj : InjOn u (Ioo (low r) (high r)) :=
    LeftInvOn.injOn (f₁' := s) fun t ht ↦ hu' t (hpos t ht)
  have hi : Ioo (-1) 1 ⊆ u '' Ioo (low r) (high r) := by
    have a : u (low r) = -1 := by dsimp [u, low]; rw [sq_abs]; field_simp; ring
    have c : u (high r) = 1 := by dsimp [u, high]; field_simp; ring
    simpa only [a, c] using intermediate_value_Ioo (endpoints hr.le)
      (show Continuous u by unfold u; fun_prop).continuousOn
  have m : Measurable (fun a ↦ ofR (f (s a))) :=
    (hf.comp (show Continuous s by unfold s; fun_prop).measurable).ennreal_ofReal
  calc
    _ = ∫⁻ d, ofR (f (s (n ⬝ᵥ d))) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [Round.ae_unit] with d hd
      rw [heq d hd]
    _ = ofR (2 * π) * ∫⁻ a in Ioo (-1) 1, ofR (f (s a)) := by
      simpa only [lintegral_smul_measure, smul_eq_mul] using
        (Round.height hn).lintegral_comp m
    _ ≤ ofR (2 * π) * ∫⁻ a in u '' Ioo (low r) (high r), ofR (f (s a)) :=
      mul_le_mul_right (lintegral_mono_set hi) _
    _ = ofR (2 * π) * ∫⁻ t in Ioo (low r) (high r), ofR (r⁻¹) * ofR (g t) := by
      congr 1
      rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hu inj]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' := hpos t ht
      rw [abs_of_pos (show 0 < t / r by positivity), hu' t ht', ← he t ht',
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    _ = _ := by
      rw [intervalIntegral.integral_of_le (endpoints hr.le), integral_Ioc_eq_integral_Ioo,
        ENNReal.ofReal_mul (show 0 ≤ 2 * π / rad x by positivity), div_eq_mul_inv,
        ENNReal.ofReal_mul (show 0 ≤ 2 * π by positivity), ofReal_integral_eq_lintegral_ofReal,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
      · exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hp _ (hpos t ht)

def c₀ : ℝ := (2 * √π) ^ 3
def A : ℝ := c₀ * π
def D : ℝ := 2 * π * A * √π

lemma c₀_pos : 0 < c₀ := by unfold c₀; positivity
lemma A_pos : 0 < A := mul_pos c₀_pos Real.pi_pos
lemma D_pos : 0 < D := by have := A_pos; unfold D; positivity

def K (R t : ℝ) := c₀ * R ^ 3 * Real.exp (-(R ^ 2) * t ^ 2)

variable {R : ℝ}

lemma K_cont (R : ℝ) : Continuous (K R) := by unfold K; fun_prop

lemma K_pos (h : 0 < R) (t : ℝ) : 0 < K R t := by
  have := c₀_pos; unfold K; positivity

def W (R t : ℝ) := A * R * Real.exp (-(R ^ 2) * (t - 1) ^ 2)

lemma inner_bound (h : 0 < R) {x : V 3} (hx : 0 < rad x) {b : ℝ} (hb : |b| = 1) :
    ∫⁻ d, ofR (K R (rad (x + b • d))) ∂ρ ≤ ofR (W R (rad x) / rad x) := by
  have hc : Continuous (fun t ↦ t * K R t) := continuous_id.mul (K_cont R)
  refine (radial hx hb (K_cont R).measurable _ hc (fun _ _ ↦ rfl)
    (fun t ht ↦ mul_nonneg ht.le (K_pos h t).le)).trans ?_
  let G (t : ℝ) := c₀ * R / 2 * Real.exp (-(R ^ 2) * t ^ 2)
  have hd (t : ℝ) : HasDerivAt (fun u ↦ -G u) (t * K R t) t := by
    convert! (((hasDerivAt_pow 2 t).const_mul (-(R ^ 2))).exp.const_mul
      (c₀ * R / 2)).neg using 1
    unfold K; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hc.intervalIntegrable ..)]
  apply ENNReal.ofReal_le_ofReal
  have nonneg : 0 ≤ G (high (rad x)) := by have := c₀_pos; unfold G; positivity
  calc
    _ ≤ 2 * π / rad x * G (low (rad x)) :=
      mul_le_mul_of_nonneg_left (by linarith only [nonneg]) (by positivity)
    _ = _ := by dsimp [G, low, W, A]; rw [sq_abs]; ring

lemma integral_W (h : 0 < R) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, W R t ≤ A * √π := by
  have := A_pos
  unfold W
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
    (fun u ↦ Real.exp (-(R ^ 2) * u ^ 2)), intervalIntegral.integral_of_le
      (sub_le_sub_right hab _)]
  refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (integrable_exp_neg_mul_sq (by positivity)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
    (by positivity)).trans ?_
  rw [integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq h.le]
  apply le_of_eq
  field_simp

variable (s : Channel)

lemma marginal_bound (h : 0 < R) {p : V 3} (hp : 0 < rad p) :
    ∫⁻ a, ofR (K R (rad (p - s.freq a))) ∂pairs ≤ ofR (D / rad p) := by
  rw [lintegral_prod]
  case hf => exact ((K_cont R).comp (continuous_rad.comp
    (continuous_const.sub s.continuous_freq))).measurable.ennreal_ofReal.aemeasurable
  have hc : Continuous (W R) := by unfold W; fun_prop
  have H := radial hp (show |(-1 : ℝ)| = 1 by simp) (f := fun t ↦ W R t / t)
    (hc.measurable.div measurable_id) _ hc (fun _ ht ↦ mul_div_cancel₀ _ ht.ne')
    (fun _ _ ↦ by have := A_pos; unfold W; positivity)
  refine le_trans ?_ (H.trans (ENNReal.ofReal_le_ofReal ?_))
  · apply lintegral_mono_ae
    filter_upwards [show ∀ᵐ d ∂ρ, d ≠ p from compl_mem_ae_iff.mpr (measure_singleton _)]
      with d hd
    rw [neg_one_smul, ← sub_eq_add_neg]
    have h' : 0 < rad (p - d) := rad_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hd))
    simpa only [freq, ← sub_sub, neg_smul, ← sub_eq_add_neg] using
      inner_bound h h' (show |-(s.sign : ℝ)| = 1 by rw [abs_neg, abs_sign])
  · refine (mul_le_mul_of_nonneg_left (integral_W h (endpoints hp.le)) (by positivity)).trans ?_
    exact le_of_eq (by unfold D; ring)

def major : Measure Duo := pairs.withDensity (fun a ↦ ofR (D / rad (s.freq a)))

lemma major_ac : major s ≪ pairs := withDensity_absolutelyContinuous ..

instance : IsFiniteMeasure (major s) where
  measure_univ_lt_top := by
    rw [major, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod]
    case hf => exact (measurable_const.div (continuous_rad.comp
        s.continuous_freq).measurable).ennreal_ofReal.aemeasurable
    let c := ofR (2 * π * (2 * D))
    have : ∫⁻ _ : V 3, c ∂ρ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) this
    filter_upwards [Round.ae_unit] with d hd
    have := radial (show 0 < rad d by rw [hd]; exact one_pos) s.abs_sign
      (f := fun t ↦ D / t) (measurable_const.div measurable_id) _ continuous_const
      (fun _ ht ↦ mul_div_cancel₀ _ ht.ne') (fun _ _ ↦ D_pos.le)
    norm_num [hd, low, high, intervalIntegral.integral_const] at this
    exact this

/-! Approximate quartet measure and weak limit. Use a filter refining the natural
numbers at infinity. -/

def scale (n : ℕ) : ℝ := n + 1
lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
lemma scale_mono : Monotone scale := fun _ _ h ↦ by unfold scale; gcongr
lemma scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

local notation "P₂" => pairs.prod pairs
local notation "U" => Ultrafilter.of (atTop (α := ℕ))

def gap (q : Quartet) : ℝ := rad (s.freq q.1 - s.freq q.2)
lemma gap_cont : Continuous (gap s) :=
  continuous_rad.comp ((s.continuous_freq.comp continuous_fst).sub
    (s.continuous_freq.comp continuous_snd))

def den (n : ℕ) (q : Quartet) := K (scale n) (gap s q)
lemma den_cont (n : ℕ) : Continuous (den s n) := (K_cont _).comp (gap_cont s)

def approx (n : ℕ) : Measure Quartet := (P₂).withDensity (fun q ↦ ofR (den s n q))

lemma fst_le_aux {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X × X → ℝ≥0∞} {g : X → ℝ≥0∞} (m : Measurable f)
    (h : ∀ᵐ x ∂μ, ∫⁻ y, f (x,y) ∂μ ≤ g x) :
    ((μ.prod μ).withDensity f).map Prod.fst ≤ μ.withDensity g := by
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  rw [Measure.map_apply measurable_fst ht,
    withDensity_apply _ (ht.preimage measurable_fst), withDensity_apply _ ht,
    show Prod.fst ⁻¹' t = t ×ˢ (univ : Set X) by ext; simp,
    ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ m.aemeasurable]
  exact lintegral_mono_ae (ae_restrict_of_ae h)

lemma approx_le (n : ℕ) : (approx s n).map Prod.fst ≤ major s := by
  refine fst_le_aux (den_cont s n).measurable.ennreal_ofReal ?_
  filter_upwards [ae_good] with a ha
  simp only [den, gap]
  exact marginal_bound s (scale_pos n) (s.freq_pos ha)

lemma mass_le (n : ℕ) : approx s n univ ≤ major s univ := by
  have := approx_le s n univ
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ] at this

instance (n : ℕ) : IsFiniteMeasure (approx s n) :=
  ⟨(mass_le s n).trans_lt (measure_lt_top _ _)⟩

lemma approx_invariant (n : ℕ) {p : Quartet → Quartet} (hp : MeasurePreserving p P₂ P₂)
    (he : ∀ q, gap s (p q) = gap s q) :
    MeasurePreserving p (approx s n) (approx s n) := by
  refine ⟨hp.measurable, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply hp.measurable ht, approx, withDensity_apply _ (ht.preimage hp.measurable),
    withDensity_apply _ ht]
  simpa only [den, he] using hp.setLIntegral_comp_preimage ht
    (den_cont s n).measurable.ennreal_ofReal

lemma approx_swap (n : ℕ) : MeasurePreserving Prod.swap (approx s n) (approx s n) :=
  approx_invariant s n ⟨measurable_swap, Measure.prod_swap⟩ fun _ ↦ rad_sub_comm ..

def approxF (n : ℕ) : FiniteMeasure Quartet := ⟨approx s n, inferInstance⟩

lemma exists_limit : ∃ μ, Tendsto (approxF s) U (𝓝 μ) := by
  obtain ⟨K,hK,he⟩ := ((bnd_id_pairs.fst _).prod (bnd_id_pairs.snd _)).range
  have H (n : ℕ) : (approxF s n).mass ≤ (major s univ).toNNReal ∧ approxF s n Kᶜ = 0 := by
    refine ⟨ENNReal.toNNReal_mono (measure_ne_top _ _) (mass_le s n), ?_⟩
    have h0 : approx s n Kᶜ = 0 :=
      withDensity_absolutelyContinuous _ _ (mem_ae_iff.mp he)
    change (approx s n Kᶜ).toNNReal = 0
    rw [h0]; rfl
  obtain ⟨μ,_,h⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact _ hK).ultrafilter_le_nhds
    ((U).map (approxF s)) (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall H)))
  exact ⟨μ,h⟩

def resF : FiniteMeasure Quartet := (exists_limit s).choose
abbrev res : Measure Quartet := resF s

lemma lim : Tendsto (approxF s) U (𝓝 (resF s)) := (exists_limit s).choose_spec

lemma res_le : (res s).map Prod.fst ≤ major s := by
  let μ := (resF s).map Prod.fst
  change (μ : Measure Duo) ≤ major s
  have hl := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ (lim s) continuous_fst)
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  rw [ht.measure_eq_iSup_isCompact]
  refine iSup_le fun k ↦ iSup_le fun h ↦ iSup_le fun hk ↦ le_trans ?_ (measure_mono h)
  refine le_of_tendsto_of_tendsto'
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hk.isClosed _)
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hk.isClosed _) fun j ↦ ?_
  refine le_of_tendsto' (hl _) fun n ↦ ?_
  exact lintegral_mono' (approx_le s n) le_rfl

lemma res_invariant {p : Quartet → Quartet} (hc : Continuous p)
    (hp : ∀ n, MeasurePreserving p (approx s n) (approx s n)) :
    MeasurePreserving p (res s) (res s) := by
  have he (n) : (approxF s n).map p = approxF s n :=
    Subtype.ext (hp n).map_eq
  have hl := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ (lim s) hc
  simp only [he] at hl
  exact ⟨hc.measurable, congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique hl (lim s))⟩

lemma res_swap : MeasurePreserving Prod.swap (res s) (res s) :=
  res_invariant s continuous_swap (approx_swap s)

open BoundedContinuousFunction

lemma tendsto_res {E : Type} [RCLike E] (f : Quartet →ᵇ E) :
    Tendsto (fun n ↦ ∫ q, f q ∂approx s n) U (𝓝 (∫ q, f q ∂res s)) :=
  (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto E).mp (lim s) f

lemma integral_approx {E : Type} [RCLike E] (f : Quartet → E) (n : ℕ) :
    ∫ q, f q ∂approx s n = ∫ q, den s n q • f q ∂P₂ := by
  rw [approx, integral_withDensity_eq_integral_toReal_smul
    (den_cont s n).measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  have h : 0 ≤ den s n q := (K_pos (scale_pos n) _).le
  simp only [ENNReal.toReal_ofReal h]

lemma K_pow (h : 0 < R) (t : ℝ) : K R t * t ^ 4 ≤ c₀ * 2 / R := by
  have he := Real.pow_div_factorial_le_exp (R ^ 2 * t ^ 2) (by positivity) 2
  norm_num [Nat.factorial] at he
  have := c₀_pos
  rw [K, neg_mul, Real.exp_neg]
  field_simp
  linarith only [he]

lemma balanced : ∀ᵐ q ∂res s, s.freq q.1 = s.freq q.2 := by
  let f := ofNormedAddCommGroup (fun q ↦ min (gap s q ^ 4) 1)
    (((gap_cont s).pow 4).min continuous_const) 1 fun q ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact min_le_right ..
  have hf (q) : 0 ≤ f q := by change 0 ≤ min _ _; positivity
  have hb : Tendsto (fun n ↦ (P₂).real univ * (c₀ * 2 / scale n)) U (𝓝 0) := by
    refine Tendsto.mono_left ?_ (Ultrafilter.of_le _)
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop (a := c₀ * 2) scale_top).const_mul ((P₂).real univ)
  have h : ∫ q, f q ∂res s = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_res s f) hb fun n ↦ ?_)
      (integral_nonneg hf)
    rw [integral_approx, ← smul_eq_mul, ← integral_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ ?_) (integrable_const _)
      (ae_of_all _ fun _ ↦ ?_)
    · exact mul_nonneg (K_pos (scale_pos _) _).le (hf _)
    · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (K_pos (scale_pos _) _).le).trans
        (K_pow (scale_pos n) _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf (f.integrable _)).mp h] with q hq
  by_contra hne
  have hp : 0 < gap s q := rad_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (show 0 < min (gap s q ^ 4) 1 by positivity).ne' hq

/-! Extending convergence to products of bounded pair symbols. -/

structure Dom (μ : Measure Quartet) : Prop where
  le : μ.map Prod.fst ≤ major s
  swap : MeasurePreserving Prod.swap μ μ

lemma dom_approx (n : ℕ) : Dom s (approx s n) :=
  ⟨approx_le s n,approx_swap s n⟩

lemma dom_res : Dom s (res s) :=
  ⟨res_le s,res_swap s⟩

variable {s} {μ : Measure Quartet} {f g : Duo → ℂ}

lemma Dom.fst (h : Dom s μ) : Measure.QuasiMeasurePreserving Prod.fst μ pairs :=
  ⟨measurable_fst, (Measure.absolutelyContinuous_of_le h.le).trans (major_ac s)⟩

lemma Dom.snd (h : Dom s μ) : Measure.QuasiMeasurePreserving Prod.snd μ pairs :=
  h.fst.comp h.swap.quasiMeasurePreserving

def prodInt (μ : Measure Quartet) (f g : Duo → ℂ) : ℂ :=
  ∫ q, f q.1 * g q.2 ∂μ

lemma Dom.symm (h : Dom s μ) (f g : Duo → ℂ) :
    prodInt μ f g = prodInt μ g f := by
  unfold prodInt
  rw [← h.swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]

lemma Dom.dist [IsFiniteMeasure μ] (h : Dom s μ)
    {f' : Duo → ℂ} (hf : Bnd pairs f) (hf' : Bnd pairs f') (hg : Bnd pairs g)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ a ∂pairs, ‖g a‖ ≤ c) :
    dist (prodInt μ f g) (prodInt μ f' g) ≤ (∫ a, ‖f a - f' a‖ ∂major s) * c := by
  have hi := ((hf.sub hf').ac (major_ac s)).integrable.norm
  have hi' := (((hf.sub hf').comp h.fst).integrable.norm).mul_const c
  rw [prodInt, prodInt, dist_eq_norm, ← integral_sub
    ((hf.comp h.fst).mul (hg.comp h.snd)).integrable
    ((hf'.comp h.fst).mul (hg.comp h.snd)).integrable]
  calc
    _ ≤ ∫ q, ‖f q.1 - f' q.1‖ * c ∂μ := by
      refine norm_integral_le_of_norm_le hi' ?_
      filter_upwards [h.snd.ae hb] with q hq
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const, ← integral_map measurable_fst.aemeasurable
        (hi.mono_measure h.le).aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_right
        (integral_mono_measure h.le (ae_of_all _ fun _ ↦ norm_nonneg _) hi) hc

def Converges (s : Channel) (f g : Duo → ℂ) : Prop :=
  Tendsto (fun n ↦ prodInt (approx s n) f g) U (𝓝 (prodInt (res s) f g))

lemma Converges.symm (h : Converges s f g) : Converges s g f := by
  unfold Converges
  simp only [(dom_res s).symm g f, (dom_approx s _).symm g f]
  exact h

lemma extend (hf : Bnd pairs f) (hg : Bnd pairs g)
    (h : ∀ p : Duo →ᵇ ℂ, Converges s p g) : Converges s f g := by
  rw [Converges, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c,hc,hb⟩ := hg.bound
  obtain ⟨p,hp,_⟩ := (hf.ac (major_ac s)).integrable.exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 3 / c by positivity)
  have close (μ : Measure Quartet) [IsFiniteMeasure μ] (hm : Dom s μ) :
      dist (prodInt μ f g) (prodInt μ p g) ≤ ε / 3 :=
    (hm.dist hf (bnd_id_pairs.map p.continuous) hg hc.le hb).trans ((le_div_iff₀ hc).mp hp)
  filter_upwards [Metric.tendsto_nhds.mp (h p) _ (show 0 < ε / 3 by positivity)] with n hn
  refine (dist_triangle4 _ (prodInt (approx s n) p g) (prodInt (res s) p g) _).trans_lt ?_
  rw [dist_comm (prodInt (res s) p g)]
  linarith only [hn, close _ (dom_res s), close _ (dom_approx s n)]

lemma converges (s : Channel) (hf : Bnd pairs f) (hg : Bnd pairs g) :
    Converges s f g := by
  refine extend hf hg fun p ↦ Converges.symm (extend hg (bnd_id_pairs.map p.continuous) fun r ↦ ?_)
  exact tendsto_res s ((r.compContinuous ⟨_,continuous_fst⟩) *
    (p.compContinuous ⟨_,continuous_snd⟩))

/-! Gaussian identity. -/

def b (n : ℕ) := ((2 * scale n) ^ 2)⁻¹

lemma b_pos (n : ℕ) : 0 < b n := by have := scale_pos n; unfold b; positivity

def cut (n : ℕ) (x : V 3) := Real.exp (-b n * rad x ^ 2)

lemma cut_pos (n : ℕ) (x : V 3) : 0 < cut n x := Real.exp_pos _

lemma cut_le (n : ℕ) (x : V 3) : cut n x ≤ 1 :=
  Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (b_pos n).le) (sq_nonneg _)

lemma cut_mono (x : V 3) : Monotone (cut · x) := by
  intro i j hij
  have := scale_pos i
  dsimp [cut,b]
  gcongr
  exact scale_mono hij

lemma cut_tendsto (x : V 3) : Tendsto (cut · x) atTop (𝓝 1) := by
  have t : Tendsto b atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp <|
      scale_top.const_mul_atTop (by norm_num)
  simpa [cut] using (t.neg.mul_const (rad x ^ 2)).rexp

lemma cut_osc (n : ℕ) (p : V 3) :
    ∫ x, (cut n x : ℂ) * osc p x = K (scale n) (rad p) := by
  have hr := scale_pos n
  have hb : 0 < (b n : ℂ).re := b_pos n
  have k : (π / b n) ^ ((3:ℝ) / 2) = c₀ * scale n ^ 3 := by
    rw [show (3:ℝ) / 2 = (1 / 2) * ↑(3:ℕ) by norm_num,
      Real.rpow_mul_natCast (div_nonneg Real.pi_pos.le (b_pos n).le), ← Real.sqrt_eq_rpow,
      b, div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity), c₀]
    ring
  replace k := congrArg Complex.ofReal k
  rw [Complex.ofReal_cpow (div_nonneg Real.pi_pos.le (b_pos n).le)] at k
  push_cast at k
  let c (i : Fin 3) := -Complex.I * ↑(p i)
  have ex (x : V 3) : (cut n x : ℂ) * osc p x =
      Complex.exp (-(b n : ℂ) * ∑ i, (x i : ℂ) ^ 2 + ∑ i, c i * ↑(x i)) := by
    simp only [osc, cut, rad_sq, dotProduct, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    simp only [c, mul_assoc, ← Finset.mul_sum, sq]
  have cs : ∑ i, c i ^ 2 = -↑(rad p ^ 2) := by
    simp only [c, mul_pow, neg_sq, Complex.I_sq, rad_sq, dotProduct]
    push_cast
    simp [sq, Finset.sum_neg_distrib]
  simp only [ex]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb, Fintype.card_fin,
    Nat.cast_ofNat, k, cs, K]
  push_cast
  congr 2
  have : (scale n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold b
  push_cast
  field_simp
  ring

lemma cut_int (n : ℕ) : Integrable (fun x ↦ (cut n x : ℂ)) := by
  have e := cut_osc n 0
  simp [osc] at e
  by_contra h
  rw [integral_undef h] at e
  exact (K_pos (scale_pos n) 0).ne (Complex.ofReal_injective (Complex.ofReal_zero.trans e))

end Gauss
end Channel

public lemma synth_star {X : Type} [MeasurableSpace X]
    (μ : Measure X) (p : X → V 3) (f : X → ℂ) (x : V 3) :
    star (synth μ p f x) = synth μ (fun a ↦ -p a) (fun a ↦ star (f a)) x := by
  simp only [synth, osc_neg, ← starRingEnd_apply, ← map_mul, integral_conj]

public lemma synth_mul {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (p : X → V 3) (q : Y → V 3) (f : X → ℂ) (g : Y → ℂ) (x : V 3) :
    synth μ p f x * synth ν q g x =
      synth (μ.prod ν) (fun a ↦ p a.1 + q a.2) (fun a ↦ f a.1 * g a.2) x := by
  unfold synth
  rw [← integral_prod_mul]
  simp only [osc_add]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_mul_mul_comm ..)

namespace Channel
namespace Gauss

lemma integrate_synth {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → V 3} {f : X → ℂ} (hp : Bnd μ p) (hf : Bnd μ f) (n : ℕ) :
    Integrable (fun x ↦ (cut n x : ℂ) * synth μ p f x) ∧
    ∫ x, (cut n x : ℂ) * synth μ p f x =
      ∫ a, (K (scale n) (rad (p a)) : ℂ) * f a ∂μ := by
  have hi : Integrable (fun z ↦ (cut n z.1 : ℂ) * (osc (p z.2) z.1 * f z.2)) (volume.prod μ) := by
    refine ((cut_int n).mul_prod hf.integrable).mono ?_ (ae_of_all _ fun _ ↦ ?_)
    · refine ((cut_int n).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (AEStronglyMeasurable.mul ?_ (hf.snd _).meas)
      have hh := (osc_cont continuous_fst continuous_snd).comp_aestronglyMeasurable
        ((hp.snd (volume : Measure (V 3))).meas.prodMk measurable_fst.aestronglyMeasurable)
      simpa only [Function.comp_def] using hh
    · simp [norm_osc]
  simp only [synth, ← integral_const_mul]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp only [← mul_assoc, integral_mul_const, cut_osc]

variable (s : Channel) {f g : Duo → ℂ}

def crossFn (f g : Duo → ℂ) (x : V 3) :=
  synth pairs s.freq f x * star (synth pairs s.freq g x)

lemma cut_id (hf : Bnd pairs f) (hg : Bnd pairs g) (n : ℕ) :
    Integrable (fun x ↦ (cut n x : ℂ) * crossFn s f g x) ∧
    ∫ x, (cut n x : ℂ) * crossFn s f g x =
      prodInt (approx s n) f (fun a ↦ star (g a)) := by
  rw [prodInt, integral_approx]
  have h := integrate_synth ((s.bnd_freq.fst _).sub (s.bnd_freq.snd _))
    ((hf.fst _).mul (hg.star.snd _)) n
  simp only [den, gap, crossFn, synth_star, synth_mul, ← sub_eq_add_neg, Complex.real_smul]
  exact h

local notation "U" => Ultrafilter.of (atTop (α := ℕ))

lemma cut_lim (hf : Bnd pairs f) (hg : Bnd pairs g) :
    Tendsto (fun n ↦ ∫ x, (cut n x : ℂ) * crossFn s f g x) U
      (𝓝 (prodInt (res s) f (fun a ↦ star (g a)))) := by
  simp only [(cut_id s hf hg _).2]
  exact converges s hf hg.star

lemma of_cut {v : V 3 → ℝ} (hv : ∀ x, 0 ≤ v x) (hc : Continuous v)
    (hi : ∀ n, Integrable (fun x ↦ cut n x * v x))
    {c : ℝ} (hl : Tendsto (fun n ↦ ∫ x, cut n x * v x) U (𝓝 c)) :
    Integrable v := by
  have t : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (cut n x * v x)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (v x))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hi n).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun x _ _ h ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (cut_mono x h) (hv x)))
      (ae_of_all _ fun x ↦ ?_)
    apply ENNReal.tendsto_ofReal
    simpa using (cut_tendsto x).mul_const (v x)
  have h := ENNReal.tendsto_ofReal hl
  simp only [ofReal_integral_eq_lintegral_ofReal (hi _)
    (ae_of_all _ fun x ↦ mul_nonneg (cut_pos _ x).le (hv x))] at h
  refine ⟨hc.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hv)).mpr ?_⟩
  rw [tendsto_nhds_unique (t.mono_left (Ultrafilter.of_le _)) h]
  exact ENNReal.ofReal_lt_top

lemma l2 (hf : Bnd pairs f) : MemLp (synth pairs s.freq f) 2 := by
  have hc := synth_cont s.bnd_freq hf
  have hi (n) := (cut_id s hf hf n).1
  have e (n x) : RCLike.re ((cut n x : ℂ) * crossFn s f f x) =
      cut n x * ‖synth pairs s.freq f x‖ ^ 2 := by
    rw [crossFn, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul]; rfl
  have h := (RCLike.continuous_re.tendsto _).comp (cut_lim s hf hf)
  simp only [Function.comp_def, ← integral_re (hi _), e] at h
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine of_cut (fun _ ↦ sq_nonneg _) (hc.norm.pow 2) (fun n ↦ ?_) h
  simpa only [e] using (hi n).re

lemma planch (hf : Bnd pairs f) (hg : Bnd pairs g) :
    ∫ x, crossFn s f g x = prodInt (res s) f (fun a ↦ star (g a)) := by
  have hi : Integrable (crossFn s f g) := (l2 s hf).integrable_mul (l2 s hg).star
  refine tendsto_nhds_unique (Tendsto.mono_left ?_ (Ultrafilter.of_le _)) (cut_lim s hf hg)
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (cut_id s hf hg n).1.aestronglyMeasurable)
    hi.norm (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cut_pos n x).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_le n x)
  · simpa using ((Complex.continuous_ofReal.tendsto _).comp (cut_tendsto x)).mul_const
      (crossFn s f g x)

end Gauss

public section
open Gauss

variable (s : Channel)

/-- Positive measure on resonant quartets, including the Fourier normalization. -/
def quart : Measure Quartet := res s

instance : IsFiniteMeasure s.quart := inferInstanceAs (IsFiniteMeasure (res s))

lemma quart_swap : MeasurePreserving Prod.swap s.quart s.quart :=
  res_swap s

lemma integral_swap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Quartet → E) :
    ∫ q, f q.swap ∂s.quart = ∫ q, f q ∂s.quart :=
  s.quart_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f

lemma quart_fst : Measure.QuasiMeasurePreserving Prod.fst s.quart pairs :=
  (dom_res s).fst

lemma quart_snd : Measure.QuasiMeasurePreserving Prod.snd s.quart pairs :=
  (dom_res s).snd

lemma ae_resonant : ∀ᵐ q ∂s.quart, s.Resonant q := by
  have h : ∀ᵐ q ∂s.quart, s.freq q.1 = s.freq q.2 := balanced s
  filter_upwards [s.quart_fst.ae ae_good, s.quart_snd.ae ae_good, h] with q h₁ h₂ he
  exact ⟨h₁,h₂,he⟩

lemma synth_l2 {f : Duo → ℂ} (hf : Bnd pairs f) :
    MemLp (synth pairs s.freq f) 2 :=
  l2 s hf

lemma plancherel {f g : Duo → ℂ} (hf : Bnd pairs f) (hg : Bnd pairs g) :
    ∫ x, synth pairs s.freq f x * star (synth pairs s.freq g x) =
      ∫ q, f q.1 * star (g q.2) ∂s.quart :=
  planch s hf hg

@[expose] def duo (p : V 3 → V 3) : Duo → Duo := Prod.map p p
@[expose] def allFour (p : V 3 → V 3) : Quartet → Quartet := Prod.map (duo p) (duo p)

lemma freq_duo (L : V 3 →ₗ[ℝ] V 3) (a : Duo) :
    s.freq (duo L a) = L (s.freq a) := by
  rw [freq, freq, map_add, map_smul]
  rfl

lemma rotate (L : V 3 →ₗ[ℝ] V 3) (hL : ∀ x, rad (L x) = rad x) :
    MeasurePreserving (allFour L) s.quart s.quart := by
  have hc := L.continuous_of_finiteDimensional
  have hm := Round.orthogonal L hL
  refine res_invariant s ((hc.prodMap hc).prodMap (hc.prodMap hc)) fun n ↦
    approx_invariant s n ((hm.prod hm).prod (hm.prod hm)) fun q ↦ ?_
  change rad (s.freq (duo L q.1) - s.freq (duo L q.2)) = _
  rw [freq_duo, freq_duo, ← map_sub, hL]
  rfl

lemma marginal :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Duo → ℝ, Bnd pairs f →
      (∀ᵐ a ∂pairs, 0 ≤ f a ∧ (f a ≠ 0 → 1 ≤ rad (s.freq a))) →
      ∫ q, f q.1 ∂s.quart ≤ c * ∫ a, f a ∂pairs := by
  refine ⟨D,D_pos,fun f hf h ↦ ?_⟩
  have hi := (hf.ac (major_ac s)).integrable
  have hp : 0 ≤ᵐ[major s] f := (major_ac s).ae_le (h.mono fun _ ↦ And.left)
  have hl : s.quart.map Prod.fst ≤ major s := res_le s
  rw [← integral_map measurable_fst.aemeasurable (hi.mono_measure hl).aestronglyMeasurable]
  refine (integral_mono_measure hl hp hi).trans ?_
  rw [major, integral_withDensity_eq_integral_toReal_smul
    (f := fun a ↦ ENNReal.ofReal (D / rad (s.freq a)))
    (measurable_const.div (continuous_rad.comp s.continuous_freq).measurable).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hf.integrable.const_mul _) ?_
  · filter_upwards [h] with a ha
    exact mul_nonneg ENNReal.toReal_nonneg ha.1
  · filter_upwards [h] with a ha
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg D_pos.le (rad_nonneg _))]
    by_cases he : f a = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_right (div_le_self D_pos.le (ha.2 he)) ha.1

end

end Channel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc
