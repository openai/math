module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.FrameRot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.SteerLayer
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# From beam moments to frame stresses; direct radiation fields

Both probes will give their steering effect by estimates of a 3-by-3
"beam" moment (integration along a positive ray in momentum;
angle fixed). This file:

* Synthesis of the zeroth and first angular modes into profiles.
* Layer bounds after averaging an E packet (Ab1.3 localization).
* Layer bounds after averaging a positive-weight beam on the I side.
* Trajectory propagation and attainment of the layer stresses.

The angular variable is the momentum direction in the tangent plane,
read by the orthonormal frame `g`. Beam stresses read their third
component on that direction itself, so we include a directional
cosine for each angular index in synthesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section
open SmoothBranching.Extensions

section

open _root_.Set _root_.Filter Matrix
open MeasureTheory (volume)
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Steer Steer.Layer
open Real (sin cos)
open scoped Real

abbrev Bundle := SO → Fin 3 → Fin 3 → ℝ

def rawIndex : Fin 4 → Fin 3 := ![0, 1, 2, 2]

def fan (θ : ℝ) : Fin 4 → ℝ := ![1, 1, cos θ, sin θ]

def readout (W : Bundle) (g : SO) (i j : Fin 4) (θ : ℝ) : ℝ :=
  fan θ i * fan θ j * W (g * SO.phase θ) (rawIndex i) (rawIndex j)

structure Projects (F : SO → Mat 4 4) (W : Bundle) : Prop where
  int : ∀ g i j, IntervalIntegrable (readout W g i j) volume (-π) π
  eqn : ∀ g i j, F g i j = ∫ θ in -π..π, readout W g i j θ

variable {F : SO → Mat 4 4} {W : Bundle}

lemma raw_idx (i) : rawIndex (idx i) = 2 := by fin_cases i <;> rfl

lemma fan_bound (θ i) : |fan θ i| ≤ 1 := by
  fin_cases i
  · exact abs_one.le
  · exact abs_one.le
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

lemma le_of_multiplier {x y r : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ r) : |x*y| ≤ r := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

lemma angular_bound {f : ℝ → ℝ} {C : ℝ} (h : ∀ θ, |f θ| ≤ C) :
    |∫ θ in -π..π, f θ| ≤ 2*π * C := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (fun θ _ => h θ)).trans ?_
  rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity), mul_comm]

lemma Projects.bound (h : Projects F W) (g i j) {B}
    (hb : ∀ g, |W g (rawIndex i) (rawIndex j)| ≤ B) : |F g i j| ≤ 2*π * B := by
  rw [h.eqn]
  exact angular_bound fun _ => le_of_multiplier (le_of_multiplier (fan_bound ..) (fan_bound ..)) (hb _)

lemma Projects.norm (h : Projects F W) {B} (hB : 0 ≤ B)
    (hb : ∀ g i j, |W g i j| ≤ B) (g) : ‖F g‖ ≤ 2*π * B :=
  (Matrix.norm_le_iff (by positivity : 0 ≤ 2*π * B)).mpr fun i j => h.bound _ i j (fun _ => hb ..)

/-! ## Target properties and mode averaging -/

variable {m : ℕ} {A : SO → ℝ} {b : SO → V 2}

def b0 (b : SO → V 2) (g : SO) := b g 0

lemma poly_A (h : Target m A b) : APoly m A :=
  (mem_good.mp h).1.map (LinearMap.fst ..)

lemma poly_b0 (h : Target m A b) : APoly m (b0 b) :=
  (((mem_good.mp h).1.map (LinearMap.snd ..)).map (LinearMap.snd ..)).apply 0

lemma phase_A (h : Target m A b) (g : SO) (θ) : A (g * SO.phase θ) = A g := by
  obtain ⟨v, hv⟩ := (mem_good.mp h).2
  have ha (g) : A g = (v (SO.ang g)).1 := congrArg Prod.fst (congrFun hv.symm g)
  rw [ha, SO.phase_ang, ← ha]

lemma phase_b0 (h : Target m A b) (g : SO) (θ) :
    b0 b (g * SO.phase θ) = cos θ * b g 0 + sin θ * b g 1 := by
  obtain ⟨v, hv⟩ := (mem_good.mp h).2
  have hb (g) : b g = (SO.up g)ᵀ *ᵥ (v (SO.ang g)).2.2 :=
    congrArg Prod.snd (congrArg Prod.snd (congrFun hv.symm g))

  rw [b0, hb, SO.phase_up, SO.phase_ang, transpose_mul, ← mulVec_mulVec, ← hb]
  rw [mulVec, dotProduct, Fin.sum_univ_two]
  rfl

private def wave (p q r θ : ℝ) := p + (cos θ * q + sin θ * r)

private lemma wave_cont (p q r) : Continuous (wave p q r) := by unfold wave; fun_prop

section
open intervalIntegral

private lemma wave_mean (p q r) : (∫ θ in -π..π, wave p q r θ) = 2*π*p := by
  unfold wave
  rw [integral_add, integral_const, integral_add, integral_mul_const,
    integral_mul_const, integral_cos, integral_sin, Real.sin_neg, Real.sin_pi,
    Real.cos_neg, smul_eq_mul]
  · ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private lemma wave_cos (p q r) : (∫ θ in -π..π, cos θ * wave p q r θ) = π*q := by
  have e (θ) : cos θ * wave p q r θ =
      cos θ*p + (cos θ^2*q + sin θ*cos θ*r) := by unfold wave; ring
  simp_rw [e]
  rw [integral_add, integral_add, integral_mul_const, integral_mul_const,
    integral_mul_const, integral_cos, integral_cos_sq, integral_sin_mul_cos₁,
    Real.sin_neg, Real.sin_pi]
  · ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private lemma wave_sin (p q r) : (∫ θ in -π..π, sin θ * wave p q r θ) = π*r := by
  have e (θ) : sin θ * wave p q r θ =
      sin θ*p + (sin θ*cos θ*q + sin θ^2*r) := by unfold wave; ring
  simp_rw [e]
  rw [integral_add, integral_add, integral_mul_const, integral_mul_const,
    integral_mul_const, integral_sin, integral_sin_mul_cos₁, integral_sin_sq,
    Real.sin_neg, Real.sin_pi, Real.cos_neg]
  · ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma fan_cont (i) : Continuous (fun θ => fan θ i) := by
  fin_cases i
  · exact continuous_const (y := (1:ℝ))
  · exact continuous_const (y := (1:ℝ))
  · exact Real.continuous_cos
  · exact Real.continuous_sin

namespace Projects

variable {p q C : ℝ}

private lemma error (h : Projects F W) (ht : Target m A b) (g j)
    (hw : ∀ g, |W g 1 (rawIndex j) - (p * A g + q * b0 b g)| ≤ C) :
    |F g 1 j - ∫ θ in -π..π, fan θ j * wave (p*A g) (q*b g 0) (q*b g 1) θ|
      ≤ 2*π*C := by
  rw [h.eqn, ← integral_sub (h.int ..)]
  swap; · exact ((fan_cont j).mul (wave_cont ..)).intervalIntegrable ..
  refine angular_bound fun θ => ?_
  rw [readout, show fan θ 1 = 1 from rfl, one_mul, ← mul_sub]
  refine le_of_multiplier (fan_bound ..) ?_
  have h' := hw (g * SO.phase θ)
  rw [phase_A ht, phase_b0 ht] at h'
  rw [wave, mul_left_comm (cos θ), mul_left_comm (sin θ), ← mul_add]
  exact h'

lemma scalar (h : Projects F W) (ht : Target m A b) (g j)
    (hj : ∀ θ, fan θ j = 1)
    (hw : ∀ g, |W g 1 (rawIndex j) - (p * A g + q * b0 b g)| ≤ C) :
    |F g 1 j - (2*π*p) * A g| ≤ 2*π*C := by
  simpa only [hj, one_mul, wave_mean, ← mul_assoc] using h.error ht g j hw

lemma vector (h : Projects F W) (ht : Target m A b) (g i)
    (hw : ∀ g, |W g 1 2 - (p * A g + q * b0 b g)| ≤ C) :
    |F g 1 (idx i) - (π*q) * b g i| ≤ 2*π*C := by
  rw [mul_assoc]
  have h' := h.error (p := p) (q := q) (C := C) ht g (idx i) (by rwa [raw_idx])
  fin_cases i
  · erw [wave_cos] at h'
    exact h'
  · erw [wave_sin] at h'
    exact h'

end Projects
end

/-! ## Layer criterion -/

/-- Sufficient beam estimates **before** averaging. At depth `z`.
Three drives `u, v, w` with three arbitrary nuisances `p, q, r`. -/
def Strong (σ z t C : ℝ) (A : SO → ℝ) (b : SO → V 2) (W : Bundle) : Prop :=
  (∀ g, |W g 2 2| ≤ C*t^20) ∧
  ∃ u ∈ Icc 0 C, ∃ v ∈ Icc 0 (C*t^10), ∃ w ∈ Icc 0 (C*t^20),
    (z ≤ t^20/C → t^10/C ≤ v ∧ t^20/C ≤ w) ∧ ∃ p q r : ℝ, ∀ g,
      |W g 1 1 - (u * A g + p * b0 b g)| ≤ C*t^5 ∧
      |W g 1 2 - (q * A g + 2*v * b0 b g)| ≤ C*t^15 ∧
      |W g 1 0 - (-σ*w * A g + r * b0 b g)| ≤ C*t^25

variable {t C : ℝ}

lemma one_circle : 1 ≤ 2*π := by linarith only [Real.two_le_pi]

theorem profile {σ x0 : ℝ} {T : Layer.Field} (h : Target m A b) (hC : 0 < C)
    (hw : ∀ x ∈ strip σ x0 (t^19), ∃ W, Projects (T x) W ∧ Strong σ (σ*(x-x0)) t C A b W) :
    Profile σ x0 t (2*π*C) A b T where
  ang x hx g i j := by
    obtain ⟨W, hp, ha, -⟩ := hw x hx
    rw [mul_assoc (2*π)]
    exact hp.bound g _ _ (by rwa [raw_idx, raw_idx])

  force x hx := by
    obtain ⟨W, hp, -, u, hu, v, hv, w, hw, hl, p, q, r, ha⟩ := hw x hx
    have aux {a b : ℝ} (ha : a ∈ Icc 0 b) : (2*π)*a ∈ Icc 0 (2*π*b) :=
      ⟨mul_nonneg (by positivity) ha.1, mul_le_mul_of_nonneg_left ha.2 (by positivity)⟩
    simp only [mul_assoc (2*π)]
    refine ⟨_, aux hu, _, aux hv, _, aux hw, fun hz => ?_, fun g => ⟨?_, fun i => ?_, ?_⟩⟩
    · have hc {a} (ha : 0 ≤ a) : a/(2*π*C) ≤ a/C :=
        div_le_div_of_nonneg_left ha hC (le_mul_of_one_le_left hC.le one_circle)
      obtain ⟨hv', hw'⟩ := hl (hz.trans (hc (by positivity)))
      exact ⟨(hc (by positivity)).trans (hv'.trans (le_mul_of_one_le_left hv.1 one_circle)),
        (hc (by positivity)).trans (hw'.trans (le_mul_of_one_le_left hw.1 one_circle))⟩
    · exact hp.scalar h g _ (fun _ => rfl) (fun g => (ha g).1)
    · rw [show 2*π*v = π*(2*v) by ring]
      exact hp.vector h g _ (fun g => (ha g).2.1)
    · rw [show ∀ a b, a + σ*(2*π*w)*b = a - (2*π*(-σ*w))*b from fun a b => by ring]
      exact hp.scalar h g _ (fun _ => rfl) (fun g => (ha g).2.2)

/-! ## Packet criterion for the E layer -/

theorem packet_strong {G : Radial} {L : ℝ} {B : Set ℝ} {γ : ℝ → SO → SO} {f : ℝ → SO → ℝ}
    (h : Packet.Good G m L B γ A (b0 b) C t f)
    (ht : 0 < t) {x : ℝ} (hx : x ∈ Icc 0 (t^19)) :
    Strong 1 x t (max 2 C) A b (Packet.W G B γ f x) := by
  let u := Real.exp (-x / t^20)
  let D := max 2 C
  have hD : 2 ≤ D := le_max_left ..
  have hD1 : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2).trans hD
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hu : u ∈ Icc 0 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) (by positivity))⟩
  have hs (n : ℕ) : 2*t^n*u ∈ Icc 0 (D*t^n) :=
    ⟨mul_nonneg (by positivity) hu.1, (mul_le_of_le_one_right (by positivity) hu.2).trans
      (mul_le_mul_of_nonneg_right hD (by positivity))⟩
  refine ⟨fun g => (h.near x hx g).2.2.2.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)),
    u, ⟨hu.1, hu.2.trans hD1⟩, _, hs 10, _, hs 20, fun hz => ?_, 0, 0, 0, fun g => ?_⟩
  · have hz' : x ≤ t^20/2 := hz.trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hD)
    have hl : 1/2 ≤ u := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      linarith only [hz']
    have hh (n : ℕ) : t^n/D ≤ 2*t^n*u := by
      refine (div_le_self (by positivity) hD1).trans ?_
      nth_rw 1 [show t^n = 2*t^n*(1/2) by ring]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    exact ⟨hh _, hh _⟩
  · obtain ⟨a, b, c, -⟩ := h.near x hx g
    rw [zero_mul, add_zero, zero_mul, zero_add, add_zero,
      show 2*(2*t^10*u) = 4*t^10*u by ring, neg_one_mul, neg_mul, sub_neg_eq_add]
    have hh (n : ℕ) : t^n ≤ D*t^n := le_mul_of_one_le_left (by positivity) hD1
    exact ⟨a.trans (hh _), b.trans (hh _), c.trans (hh _)⟩

/-! ## Positive-weight criterion for the I layer -/

open MeasureTheory

def cov (q z : ℝ) : V 3 := ![-(z^2/2-q), -1, z]

def monoBeam (q : ℝ) (d : ℝ → ℝ) (i j : Fin 3) (z : ℝ) :=
  d z * cov q z i * cov q z j

def moment (q : ℝ) (d : ℝ → ℝ) (i j : Fin 3) :=
  ∫ z in Ioi (0:ℝ), monoBeam q d i j z

def beam (q : ℝ) (d : SO → ℝ → ℝ) : Bundle :=
  fun g => moment q (d g)

def HasMoments (q : ℝ) (d : ℝ → ℝ) : Prop :=
  ∀ i j, IntegrableOn (monoBeam q d i j) (Ioi (0:ℝ))

lemma HasMoments.scale {q d} (h : HasMoments q d) (c : ℝ) :
    HasMoments q (fun z => d z / c) := by
  intro i j
  have e : monoBeam q (fun z => d z / c) i j =
      fun z => monoBeam q d i j z / c := by
    funext z; unfold monoBeam; ring
  rw [e]
  exact (h i j).div_const _

/-- Angular target in a single beam. -/
def style (A : SO → ℝ) (b : SO → V 2) (g : SO) := A g - 2*b0 b g

lemma poly_style (h : Target m A b) : APoly m (style A b) :=
  (poly_A h).sub ((poly_b0 h).const_mul 2)

/-- Inner sub-band of z for momentum lower bounds. -/
def shaft (δ : ℝ) := Icc ((14/5)*δ) (3*δ)

structure Envelope (q δ B depth : ℝ) (d : ℝ → ℝ) : Prop where
  δpos : 0 < δ
  nonpos : q ≤ 0
  large : 1 ≤ B
  has : HasMoments q d
  bound : ∀ z, 0 < z → d z ∈ Icc 0 (B/δ)
  clip : ∀ z, 0 < z → d z ≠ 0 → z ≤ 4*δ ∧ z^2/2-q ≤ 8*δ^2
  thick : depth ≤ δ^2/B → ∀ z ∈ shaft δ, 1/(B*δ) ≤ d z

/-- Positive design, with angular pattern up to a small error in
units of the envelope. -/
structure Pattern (q δ B depth K : ℝ) (d : ℝ → ℝ)
    (A : SO → ℝ) (b : SO → V 2) (w : SO → ℝ → ℝ) : Prop
    extends Envelope q δ B depth d where
  one_le : 1 ≤ K
  moments : ∀ g, HasMoments q (w g)
  upper : ∀ g z, 0 < z → |w g z| ≤ K * d z
  error : ∀ g z, 0 < z → |w g z - style A b g * d z| ≤ (K*δ) * d z

namespace Pattern

variable {q δ B depth K : ℝ} {d : ℝ → ℝ} {w : SO → ℝ → ℝ}

private lemma shaft_z (hd : 0 < δ) {z} (hz : z ∈ shaft δ) : δ ≤ z :=
  le_trans (by linarith) hz.1

private structure Test (q δ : ℝ) (d : ℝ → ℝ) (i j : Fin 3) (sg r : ℝ) : Prop where
  sign : sg = 1 ∨ sg = -1
  rad : 0 < r

  nonneg : ∀ z, 0 < z → 0 ≤ sg * (cov q z i * cov q z j)
  small : ∀ z, 0 < z → d z ≠ 0 → sg * (cov q z i * cov q z j) ≤ 16*r
  big : ∀ z ∈ shaft δ, r ≤ sg * (cov q z i * cov q z j)

section Tests
variable (h : Envelope q δ B depth d)

private lemma t11 : Test q δ d 1 1 1 1 :=
  ⟨Or.inl rfl, one_pos, fun _ _ => show 0 ≤ (1:ℝ)*(-1*(-1)) by norm_num,
    fun _ _ _ => show 1*((-1:ℝ)*(-1)) ≤ 16*1 by norm_num,
    fun _ _ => show 1 ≤ (1:ℝ)*(-1*(-1)) by norm_num⟩

include h

private lemma t12 : Test q δ d 1 2 (-1) δ := by
  have e (z) : -1 * (cov q z 1 * cov q z 2) = z := by change -1 * (-1*z) = _; ring
  have hd := h.δpos
  refine ⟨Or.inr rfl, hd, fun z hz => by rw [e]; exact hz.le, fun z hz hne => ?_,
    fun z hz => by rw [e]; exact shaft_z hd hz⟩
  rw [e]
  linarith only [hd, (h.clip z hz hne).1]

private lemma t10 : Test q δ d 1 0 1 (δ^2) := by
  have e (z) : 1 * (cov q z 1 * cov q z 0) = z^2/2-q := by
    change 1 * (-1 * -(_-q)) = _; ring
  have hd := h.δpos
  refine ⟨Or.inl rfl, by positivity, fun z _ => ?_, fun z hz hne => ?_, fun z hz => ?_⟩
  · rw [e]
    exact sub_nonneg.mpr (h.nonpos.trans (by positivity))
  · rw [e]
    exact (h.clip z hz hne).2.trans (by gcongr; norm_num)
  · rw [e]
    linarith only [h.nonpos, pow_le_pow_left₀ (by positivity) hz.1 2, sq_nonneg δ]

private lemma t22 : Test q δ d 2 2 1 (δ^2) := by
  have e (z) : 1 * (cov q z 2 * cov q z 2) = z^2 := by change 1 * (z*z) = _; ring
  have hd := h.δpos
  refine ⟨Or.inl rfl, by positivity, fun z _ => by rw [e]; positivity,
    fun z hz hne => ?_, fun z hz => ?_⟩
  · rw [e]
    exact (pow_le_pow_left₀ hz.le (h.clip z hz hne).1 2).trans (by ring_nf; exact le_rfl)
  · rw [e]
    exact pow_le_pow_left₀ hd.le (shaft_z hd hz) _

end Tests

namespace Test
variable {i j : Fin 3} {sg r : ℝ}

private lemma eqn (z : ℝ) :
    sg * monoBeam q d i j z = d z * (sg * (cov q z i * cov q z j)) := by
  unfold monoBeam; ring

private lemma moment_bounds (ht : Test q δ d i j sg r)
    (h : Envelope q δ B depth d) :
    sg * moment q d i j ∈ Icc 0 (64*B*r) ∧
    (depth ≤ δ^2/B → r/(5*B) ≤ sg * moment q d i j) := by
  have hint : IntegrableOn (fun z => sg * monoBeam q d i j z) (Ioi 0) :=
    (h.has i j).const_mul sg
  have hd := h.δpos
  have hb : 0 < B := zero_lt_one.trans_le h.large
  have hr := ht.rad
  have h0 : ∀ᵐ z ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ sg * monoBeam q d i j z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [eqn]
    exact mul_nonneg (h.bound z hz).1 (ht.nonneg z hz)
  rw [moment, ← integral_const_mul]
  refine ⟨⟨integral_nonneg_of_ae h0, ?_⟩, fun hdepth => ?_⟩
  · have hs : Ioc 0 (4*δ) ⊆ Ioi 0 := fun _ hz => hz.1
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs]
    swap
    · rintro z ⟨hz, hz'⟩
      have hv : d z = 0 := by_contra fun hn => hz' ⟨hz, (h.clip z hz hn).1⟩
      exact (eqn z).trans (by rw [hv, zero_mul])
    refine (setIntegral_mono_on (hint.mono_set hs)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (B/δ)*(16*r))) measurableSet_Ioc ?_).trans ?_
    swap
    · rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity),
        smul_eq_mul]
      field_simp
      norm_num
    · intro z hz
      change sg*_ ≤ _
      rw [eqn]
      by_cases hv : d z = 0
      · rw [hv, zero_mul]
        positivity
      · exact mul_le_mul (h.bound z hz.1).2 (ht.small z hz.1 hv)
          (ht.nonneg z hz.1) (by positivity)
  · have hs : shaft δ ⊆ Ioi 0 := fun _ hz => hd.trans_le (shaft_z hd hz)
    refine le_trans ?_ (setIntegral_mono_set (s := shaft δ) hint h0 (Eventually.of_forall hs))
    refine le_trans ?_ (setIntegral_mono_on
      (integrableOn_const (hs := isCompact_Icc.measure_ne_top) (C := (1/(B*δ))*r)) (hint.mono_set hs) measurableSet_Icc ?_)
    · rw [setIntegral_const, shaft, Real.volume_real_Icc, max_eq_left (by linarith only [hd]),
        smul_eq_mul, show 3*δ - 14/5*δ = δ/5 by ring]
      field_simp
      exact le_rfl
    · intro z hz
      change _ ≤ sg*_
      rw [eqn]
      exact mul_le_mul (h.thick hdepth z hz) (ht.big z hz) hr.le (h.bound z (hs hz)).1

private lemma deviation (ht : Test q δ d i j sg r)
    (h : Pattern q δ B depth K d A b w) (g : SO)
    {L a : ℝ} (hL : 0 ≤ L)
    (he : ∀ z, 0 < z → |w g z - a * d z| ≤ L * d z) :
    |beam q w g i j - a * moment q d i j| ≤ L * (64*B*r) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.moment_bounds h.toEnvelope).1.2 hL)
  rw [beam, moment, moment, ← integral_const_mul, ← integral_sub,
    ← integral_const_mul, ← integral_const_mul]
  · rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((h.has i j).const_mul sg).const_mul L) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hn := ht.nonneg z hz
    have ha : |cov q z i * cov q z j| = sg * (cov q z i * cov q z j) := by
      refine Eq.trans ?_ (abs_of_nonneg hn)
      rw [abs_mul sg]
      rcases ht.sign with h|h <;> simp [h]
    rw [eqn (sg := sg), ← mul_assoc,
      show monoBeam q (w g) i j z - a * monoBeam q d i j z =
        (w g z - a * d z) * (cov q z i * cov q z j) by unfold monoBeam; ring,
      Real.norm_eq_abs, abs_mul, ha]
    exact mul_le_mul_of_nonneg_right (he z hz) hn
  · exact h.moments g i j
  · exact (h.has i j).const_mul a

end Test

/-- The I layer before angular synthesis. The z-weighted moment gives
the vector drive, and the z-times-energy-weighted one gives the
time/index 0 drive with the desired sign for σ = −1. -/
theorem strong (h : Pattern q (t^10) B depth K d A b w) (ht : t ∈ Ioc 0 1) :
    Strong (-1) depth t (64*B*K) A b (beam q w) := by
  have hb : 0 < B := zero_lt_one.trans_le h.large
  have hk : 0 < K := zero_lt_one.trans_le h.one_le
  have hC : 64*B ≤ 64*B*K := le_mul_of_one_le_right (by positivity) h.one_le
  have ht0 := ht.1
  have hp : (t^10)^2 = t^20 := by ring
  have h11 := t11 (q := q) (δ := t^10) (d := d)
  have h12 := t12 h.toEnvelope
  have h10 := t10 h.toEnvelope
  have h22 := t22 h.toEnvelope
  rw [hp] at h10 h22
  constructor
  · intro g
    have ha := h22.deviation h g (a := 0) hk.le
      (fun z hz => by rw [zero_mul, sub_zero]; exact h.upper g z hz)
    rw [zero_mul, sub_zero, ← mul_assoc, mul_comm K] at ha
    exact ha
  obtain ⟨hu, -⟩ := h11.moment_bounds h.toEnvelope
  obtain ⟨hv, hv'⟩ := h12.moment_bounds h.toEnvelope
  obtain ⟨hx, hx'⟩ := h10.moment_bounds h.toEnvelope
  rw [one_mul, mul_one] at hu
  rw [one_mul] at hx hx'
  rw [neg_one_mul] at hv hv'
  refine ⟨_, ⟨hu.1, hu.2.trans hC⟩, _,
    ⟨hv.1, hv.2.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩, _,
    ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩, fun hz => ?_,
    -2 * moment q d 1 1, moment q d 1 2, -2 * moment q d 1 0, fun g => ?_⟩
  · have h5 : 5*B ≤ 64*B*K := (by gcongr; norm_num : 5*B ≤ 64*B).trans hC
    have hB : B ≤ 64*B*K := by linarith only [hC, hb]
    have hd : depth ≤ (t^10)^2/B := by
      rw [hp]
      exact hz.trans (div_le_div_of_nonneg_left (by positivity) hb hB)
    exact ⟨(div_le_div_of_nonneg_left (by positivity) (by positivity) h5).trans (hv' hd),
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h5).trans (hx' hd)⟩
  have he {i j sg r} (hh : Test q (t^10) d i j sg r) :
      |beam q w g i j - (moment q d i j * A g + -2 * moment q d i j * b0 b g)| ≤
        64*B*K * (t^5 * r) := by
    rw [show moment q d i j * A g + -2 * moment q d i j * b0 b g =
      style A b g * moment q d i j by unfold style; ring]
    refine (hh.deviation h g (by positivity) (h.error g)).trans ?_
    rw [show K*t^10*(64*B*r) = 64*B*K*(t^10*r) by ring]

    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ht.1.le ht.2 (by norm_num)) hh.rad.le) (by positivity)
  rw [neg_neg, one_mul, ← neg_mul_eq_mul_neg, ← neg_mul, show t^15 = t^5*t^10 by ring,
    show t^25 = t^5*t^20 by ring]
  exact ⟨by simpa only [mul_one] using he h11, he h12, he h10⟩

end Pattern

/-! ## Change of variable to wave-packet energy -/

open Radial

/-- Density for beam moments of radiation with reduced brightness `H`,
on a cut of area radius `1/R`. (The measure and normalization
contribute a hidden z, already included.) -/
def density (R : ℝ) (H : SO → ℝ → ℝ) (g : SO) (z : ℝ) : ℝ :=
  R^2 * H g z / z^3

private lemma cov_packet {G : Radial} {e x : ℝ} (he : 0 < e)
    (h : 0 ≤ e^2+2*G.q x) (i) :
    cov (G.q x) (plus (G.q x) e) i =
      plus (G.q x) e * Packet.P G e x i := by
  let z := plus (G.q x) e
  have hz : 0 < z := plus_pos _ he
  fin_cases i
  · change -(z^2/2-G.q x) = z * (-e)
    rw [← energy_mul _ hz.ne', energy_plus he h]
    ring
  · change -1 = z * (-1/z)
    field_simp
  · exact (mul_one _).symm

theorem beam_packet {G : Radial} {γ : ℝ → SO → SO}
    {f : ℝ → SO → ℝ} {B : Set ℝ} {x : ℝ} {H : SO → ℝ → ℝ}
    (hq : 0 ≤ G.q x)
    (hm : MeasurableSet B) (hp : ∀ e ∈ B, 0 < e)
    (hv : ∀ e, e ∉ B → ∀ g, f e g = 0)
    (hh : ∀ g z, 0 < z →
        H g z = Packet.amplitude G γ f (Radial.energy (G.q x) z) x g) :
    beam (G.q x) (density (G.R x) H) = Packet.W G B γ f x := by
  funext g i j
  have hd (e) (he : e ∈ B) : 0 < e^2 + 2*G.q x := by have := hp _ he; positivity
  have hl : LeftInvOn (Radial.energy (G.q x)) (plus (G.q x)) B :=
    fun _ he => energy_plus (hp _ he) (hd _ he).le
  have hs : plus (G.q x) '' B ⊆ Ioi 0 := by
    rintro _ ⟨e, he, rfl⟩
    exact plus_pos _ (hp _ he)
  rw [Packet.W, beam, moment,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs]
  · rw [integral_image_eq_integral_abs_deriv_smul hm
      (fun e he => (deriv_plus_const (hd e he)).hasDerivWithinAt) hl.injOn,
      ← integral_const_mul]
    apply setIntegral_congr_fun hm
    intro e he
    have hz := plus_pos (G.q x) (hp e he)
    have hd' := disc_pos (hd e he)
    dsimp only
    rw [abs_of_pos (div_pos hz hd'), monoBeam, density, hh _ _ hz, hl he,
      cov_packet (hp e he) (hd e he).le, cov_packet (hp e he) (hd e he).le, smul_eq_mul]
    field_simp
  · rintro z ⟨(hz : 0 < z), hn⟩
    have he : Radial.energy (G.q x) z ∉ B := fun he =>
      hn ⟨_, he, plus_energy hz.ne' (energy_lt hq hz).le⟩
    rw [monoBeam, density, hh _ _ hz, Packet.amplitude, hv _ he]
    simp only [mul_zero, zero_div, zero_mul]

/-! ## Producing envelope estimates for the I layer -/

structure Loose (style : SO → ℝ) (M : ℝ) : Prop where
  large : 1 ≤ M
  bound : ∀ g, |style g| < M
  drift : ∀ g θ, |style (g * SO.arc θ) - style g| ≤ M * |θ|

lemma loose {f : SO → ℝ} (h : APoly m f) : ∃ M, Loose f M := by
  let path (g : SO) (θ : ℝ) := f (g * SO.arc θ)
  have hd (g) (θ) : DifferentiableAt ℝ (path g) θ :=
    ContDiffAt.differentiableAt (n := 1) (h.contDiffAt (g := fun θ => g * SO.arc θ)
      (fun i => ((contDiffAt_const (c := g.val)).matrix_mul SO.contDiff_arc.contDiffAt).matrix_elem
        i.1 i.2)) one_ne_zero
  have hp : APoly m (fun g => fderiv ℝ (path g) 0) :=
    IsPoly.fderiv (a := fun θ g => path g θ)
      (Eventually.of_forall fun _ => h.rot_right _) (fun g => hd g _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (h.continuous rotCoord_continuous).continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hp.continuous rotCoord_continuous).continuousOn
  refine ⟨max (max (C+1) D) 1, le_max_right ..,
    fun g => (hC _ (mem_univ g)).trans_lt ((lt_add_one _).trans_le
      ((le_max_left ..).trans (le_max_left ..))), fun g θ => ?_⟩
  have hb (s) : ‖deriv (path g) s‖ ≤ D := by
    have e : (fun x => path g (s+x)) = path (g * SO.arc s) := by
      funext x; unfold path; rw [SO.arc_add, mul_assoc]
    rw [← add_zero s, ← deriv_comp_const_add, e, norm_deriv_eq_norm_fderiv]
    exact hD _ (mem_univ _)
  have hLip := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hd g s) (fun s _ => hb s) (mem_univ 0) (mem_univ θ)
  unfold path at hLip
  rw [SO.arc_zero, mul_one, sub_zero] at hLip
  exact hLip.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..))
    (abs_nonneg θ))

open Real (smoothTransition)
open Real.smoothTransition
open scoped _root_.ContDiff

/-- The square root of the basic horizon amplitude. -/
def bump (δ e : ℝ) : ℝ :=
  δ * (smoothTransition (4*(e/δ)-4) * smoothTransition (8-4*(e/δ)))

lemma bump_reg (δ) : ContDiff ℝ ∞ (bump δ) :=
  let h : ContDiff ℝ ∞ (fun e => 4*(e/δ)) := contDiff_const.mul (contDiff_id.div_const _)
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp (h.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub h)))

lemma bump_off {δ e : ℝ} (hd : 0 < δ) (he : e ∉ Icc δ (2*δ)) : bump δ e = 0 := by
  have h : e < δ ∨ 2*δ < e := by
    by_contra! hi; exact he hi
  rcases h with h|h
  · have h' : e/δ < 1 := (div_lt_one hd).mpr h
    rw [bump, zero_of_nonpos (by linarith), zero_mul, mul_zero]
  · have h' : 2 < e/δ := (lt_div_iff₀ hd).mpr h
    rw [bump, zero_of_nonpos (show 8-4*(e/δ) ≤ 0 by linarith), mul_zero, mul_zero]

lemma bump_bounds {δ : ℝ} (hd : 0 < δ) (e) : bump δ e ∈ Icc 0 δ :=
  ⟨mul_nonneg hd.le (mul_nonneg (nonneg _) (nonneg _)),
    mul_le_of_le_one_right hd.le ((mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _))⟩

lemma bump_full {δ e : ℝ} (hd : 0 < δ) (he : e ∈ Icc ((5/4)*δ) ((7/4)*δ)) :
    bump δ e = δ := by
  have h₁ := (le_div_iff₀ hd).mpr he.1
  have h₂ := (div_le_iff₀ hd).mpr he.2
  rw [bump, one_of_one_le (by linarith), one_of_one_le (by linarith), mul_one, mul_one]

/-- Geometric attenuation and drift bounds, only needed on the
small positive energy band. -/
def Flight (C δ z e D θ : ℝ) : Prop :=
  0 ≤ D ∧ (e ∈ Icc δ (2*δ) →
    D ≤ (z/δ)^3 ∧ (δ ≤ z → 1/C ≤ D) ∧ |θ| ≤ C*δ)

/-- The two transported reduced brightnesses from the I horizon. -/
structure Pairing (q R δ depth C M : ℝ) (A : SO → ℝ) (b : SO → V 2)
    (H₀ H : SO → ℝ → ℝ) : Prop where
  δpos : 0 < δ
  nonpos : q ≤ 0
  low : -q ≤ depth
  large : 1 ≤ C
  size : R ∈ Icc (1/C) C
  loose : Loose (style A b) M
  dataAt : ∀ z, 0 < z → let e := Radial.energy q z
    ∃ D θ, Flight C δ z e D θ ∧
      H₀ 1 z = D * ((bump δ e)^2 * M) ∧
      ∀ g, H g z = D * ((bump δ e)^2 * style A b (g * SO.arc θ))

/-- Cost in the envelope bounds. -/
def cost (C : ℝ) := 27*C^3

lemma cost_lower {C : ℝ} (hc : 1 ≤ C) : 27 ≤ cost C :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hc)

lemma one_le_cost {C : ℝ} (hc : 1 ≤ C) : 1 ≤ cost C :=
  (by norm_num : (1:ℝ) ≤ 27).trans (cost_lower hc)

namespace Pairing

variable {q R δ depth M : ℝ} {H₀ H : SO → ℝ → ℝ}
variable (h : Pairing q R δ depth C M A b H₀ H)
include h

private lemma shaft_full {z} (hd : depth ≤ δ^2 / cost C) (hz : z ∈ shaft δ) :
    Radial.energy q z ∈ Icc δ (2*δ) ∧ bump δ (Radial.energy q z) = δ := by
  have hd0 := h.δpos
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz.1
  have hz' : δ ≤ z := le_trans (by linarith only [hd0]) hz.1
  have hq : -q ≤ δ*z / 27 :=
    calc -q ≤ δ^2 / cost C := h.low.trans hd
         _ ≤ δ^2 / 27 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (cost_lower h.large)
         _ ≤ _ := by rw [sq]; gcongr
  have hl : 5/4*δ ≤ Radial.energy q z := (le_div_iff₀ hz0).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hz.1 hz0.le, h.nonpos, mul_pos hd0 hz0])
  have hu : Radial.energy q z ≤ 7/4*δ := (div_le_iff₀ hz0).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hz.2 hz0.le, hq, mul_pos hd0 hz0])
  exact ⟨⟨by linarith only [hd0, hl], by linarith only [hd0, hu]⟩, bump_full hd0 ⟨hl, hu⟩⟩

private lemma sample {z} (hz : 0 < z) :
    let d := density R H₀ 1 z / M
    let w := fun g => density R H g z
    d ∈ Icc 0 (cost C/δ) ∧
      (d ≠ 0 → z ≤ 4*δ ∧ z^2/2-q ≤ 8*δ^2) ∧

      (depth ≤ δ^2/cost C → z ∈ shaft δ → 1/(cost C*δ) ≤ d) ∧
      ∀ g, |w g| ≤ M*C * d ∧ |w g - style A b g * d| ≤ M*C*δ * d := by
  intro d w
  let e := Radial.energy q z
  have hd0 := h.δpos
  have hc := h.large
  have hc0 := zero_lt_one.trans_le hc
  have hb := zero_lt_one.trans_le (one_le_cost hc)
  have hr : 0 < R := lt_of_lt_of_le (by positivity) h.size.1
  have hm := zero_lt_one.trans_le h.loose.large
  obtain ⟨D, θ, hF, h₀, hH⟩ := h.dataAt z hz
  have hD := hF.1
  have eq : d = R^2 * D * (bump δ e)^2 / z^3 := by
    unfold d density e
    rw [h₀]
    field_simp
  have hw (g) : w g = style A b (g * SO.arc θ) * d := by
    unfold w density
    rw [eq, hH]
    unfold e
    ring
  by_cases he : e ∈ Icc δ (2*δ)
  case neg =>
    have hd : d = 0 := by rw [eq, bump_off hd0 he]; ring
    refine ⟨by rw [hd]; exact ⟨le_rfl, by positivity⟩, fun hn => (hn hd).elim,
      fun h₁ h₂ => (he (h.shaft_full h₁ h₂).1).elim, fun g => ?_⟩
    rw [hw, hd]
    simp
  obtain ⟨hDu, hDl, hθ⟩ := hF.2 he
  obtain ⟨hl, hu⟩ := bump_bounds hd0 e
  have dn : 0 ≤ d := by rw [eq]; positivity

  refine ⟨⟨dn, ?_⟩, fun _ => ?_, fun h₁ h₂ => ?_, fun g => ?_⟩
  · calc d ≤ C^2 * (z/δ)^3 * δ^2 / z^3 := by
                rw [eq]
                have := h.size.2
                gcongr
         _ = C^2 / δ := by field_simp
         _ ≤ cost C / δ := div_le_div_of_nonneg_right
          ((pow_le_pow_right₀ hc (by decide : 2 ≤ 3)).trans
            (le_mul_of_one_le_left (by positivity) (by norm_num))) hd0.le
  · have h₁ : z^2/2-q ≤ 2*δ*z := (div_le_iff₀ hz).mp he.2
    have h₂ : z ≤ 4*δ := le_of_mul_le_mul_right (by linarith only [h₁, h.nonpos]) hz
    exact ⟨h₂, h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      (by ring_nf; exact le_rfl))⟩
  · rw [eq, (h.shaft_full h₁ h₂).2]
    calc
      _ = (1/C)^2 * (1/C) * δ^2 / (3*δ)^3 := by
        unfold cost; field_simp; norm_num
      _ ≤ _ := by
        have := h.size.1
        have := h₂.2
        have := hDl (le_trans (by linarith only [hd0]) h₂.1)
        gcongr
  · rw [hw, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg dn, mul_assoc M C δ]
    exact ⟨mul_le_mul_of_nonneg_right ((h.loose.bound _).le.trans
      (le_mul_of_one_le_right hm.le hc)) dn, mul_le_mul_of_nonneg_right
        ((h.loose.drift ..).trans (mul_le_mul_of_nonneg_left hθ hm.le)) dn⟩

lemma pattern (h₀ : HasMoments q (density R H₀ 1))
    (hw : ∀ g, HasMoments q (density R H g)) :
    Pattern q δ (cost C) depth (M*C) (fun z => density R H₀ 1 z / M) A b (density R H) where
  δpos := h.δpos
  nonpos := h.nonpos
  large := one_le_cost h.large
  has := h₀.scale M
  bound _ hz := (h.sample hz).1
  clip _ hz := (h.sample hz).2.1
  thick hd z hz := (h.sample (lt_of_lt_of_le (mul_pos (by norm_num) h.δpos) hz.1)).2.2.1 hd hz
  one_le := one_le_mul_of_one_le_of_one_le h.loose.large h.large
  moments := hw
  upper g _ hz := ((h.sample hz).2.2.2 g).1
  error g _ hz := ((h.sample hz).2.2.2 g).2

end Pairing

end

/-!
# Following a direct radiation field

Reduced brightness `H` satisfies a scalar propagation law
along nonradial null rays in a spherical similarity profile.
Use that law on both sides of a horizon:

* overlap/transverse quadrant: integrate in the radial coordinate,
  solving for momentum z explicitly;
* incoming side of the first horizon: integrate in momentum z
  to cross the turn, solving for radius explicitly by strict
  monotonicity of q.

Transfer launch expressions to the layer stresses needed for
steering. On the I side, estimate the short drift and near-tail
attenuation for a small-energy band.
-/

open _root_.Set _root_.Filter Matrix
open Real (exp log)
open scoped Real
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Steer Steer.Layer
open Radial

/-! ## Flight equation -/

abbrev Glow := ℝ → SO → ℝ → ℝ

structure Beams (G : Radial) (H : Glow) (T : Layer.Field) (U : Set ℝ) : Prop where
  has : ∀ y ∈ U, ∀ g, HasMoments (G.q y) (density (G.R y) (H y) g)
  projects : ∀ y ∈ U, Projects (T y) (beam (G.q y) (density (G.R y) (H y)))

variable {G : Radial} {H : Glow} {T : Layer.Field} {U : Set ℝ}
  {a b c y z e L Y : ℝ}

lemma Beams.black (h : Beams G H T U) (hy : y ∈ U)
    (h0 : ∀ g z, 0 < z → H y g z = 0) (g : SO) : ‖T y g‖ ≤ 0 := by
  refine ((h.projects y hy).norm (le_refl 0) ?_ g).trans (by rw [mul_zero])
  intro g i j
  rw [beam, Probe.moment,
    MeasureTheory.setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi,
    MeasureTheory.integral_zero, abs_zero]
  intro z hz
  rw [monoBeam, density, h0 g z hz, mul_zero, zero_div, zero_mul, zero_mul]

def Rides (G : Radial) (H : Glow) (U : Set ℝ) : Prop :=
  ∀ (x θ z : ℝ → ℝ) (t d : ℝ), x t ∈ U → 0 < z t →
    HasDerivAt x (d*(G.q (x t) + (z t)^2/2)) t →
    HasDerivAt θ (d*z t) t →
    HasDerivAt z (d*(-G.k (x t))*z t) t →
    ∀ g, HasDerivAt (fun s => H (x s) (g * SO.arc (θ s)) (z s))
      (d * (2 * H (x t) (g * SO.arc (θ t)) (z t))) t

lemma Rides.mono {V} (h : Rides G H V) (hu : U ⊆ V) : Rides G H U :=
  fun x θ z t d hx => h x θ z t d (hu hx)

private lemma primitive {f : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b)) :
    ∃ p : ℝ → ℝ, p a = 0 ∧ p b = ∫ t in a..b, f t ∧
      ∀ t ∈ uIcc a b, HasDerivAt p (f t) t := by
  let F := fun t => f (projIcc _ _ (inf_le_sup (a := a) (b := b)) t)
  have hc : Continuous F :=
    hf.comp_continuous continuous_projIcc.subtype_val (fun _ => Subtype.prop _)
  have he : EqOn F f (uIcc a b) := by intro t ht; unfold F; rw [projIcc_of_mem _ ht]
  refine ⟨fun s => ∫ t in a..s, F t, intervalIntegral.integral_same,
    intervalIntegral.integral_congr he, fun t ht => ?_⟩
  rw [← he ht]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    (hc.stronglyMeasurableAtFilter ..) hc.continuousAt

private structure Leg (G : Radial) (U : Set ℝ) (x z f j : ℝ → ℝ) (t : ℝ) : Prop where
  mem : x t ∈ U
  pos : 0 < z t
  cont : ContinuousAt f t
  drift : ContinuousAt j t
  solves : ∃ d, f t = 2*d ∧ j t = d*z t ∧
    HasDerivAt x (d*(G.q (x t)+(z t)^2/2)) t ∧ HasDerivAt z (d*(-G.k (x t))*z t) t

private lemma follow (h : Rides G H U) {x z f j : ℝ → ℝ}
    (hl : ∀ t ∈ uIcc a b, Leg G U x z f j t) (g : SO) :
    H (x a) g (z a) =
      exp (-(∫ t in a..b, f t)) * H (x b) (g * SO.arc (∫ t in a..b, j t)) (z b) := by
  obtain ⟨p, hpa, hpb, hp⟩ := primitive (fun _ ht => (hl _ ht).cont.continuousWithinAt)
  obtain ⟨θ, hta, htb, hθ⟩ := primitive (fun _ ht => (hl _ ht).drift.continuousWithinAt)
  let F := fun t => exp (-p t) * H (x t) (g * SO.arc (θ t)) (z t)
  have hd (t) (ht : t ∈ uIcc a b) : HasDerivAt F 0 t := by
    obtain ⟨d, hf, hj, hx, hz⟩ := (hl t ht).solves
    have hh := h x θ z t d (hl t ht).mem (hl t ht).pos hx (by rw [← hj]; exact hθ t ht) hz g
    have ha := (hp t ht).neg.exp.mul hh
    rw [hf] at ha
    exact ha.congr_deriv (by ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) hd
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hi
  unfold F at hi
  rw [hpa, hta, hpb, htb, neg_zero, Real.exp_zero, one_mul, SO.arc_zero, mul_one] at hi
  exact (sub_eq_zero.mp hi.symm).symm

/-! ## Transverse quadrant -/

def driftD (G : Radial) (e y : ℝ) := 1 / disc (G.q y) e

def gainD (G : Radial) (e y : ℝ) := 2 / (disc (G.q y) e * plus (G.q y) e)

def drift (G : Radial) (a b e : ℝ) := ∫ y in a..b, driftD G e y

def gain (G : Radial) (a b e : ℝ) := ∫ y in a..b, gainD G e y

abbrev Ink := ℝ → SO → ℝ

/-- Transport reduced brightness from one cut to another at fixed energy. -/
def shoot (G : Radial) (a b : ℝ) (f : Ink) (e : ℝ) (g : SO) :=
  exp (gain G a b e) * f e (g * SO.arc (-drift G a b e))

/-- Read reduced brightness as a function of energy. -/
def page (G : Radial) (H : Glow) (y : ℝ) (e : ℝ) (g : SO) :=
  H y g (plus (G.q y) e)

lemma shoot_off {f : Ink} (hf : f e = 0) : shoot G a b f e = 0 := by
  funext g; rw [shoot, hf, Pi.zero_apply, mul_zero]; rfl

structure OpenSide (G : Radial) (c Y : ℝ) : Prop where
  zero : G.q c = 0
  pos : ∀ y ∈ Ioo c Y, 0 < G.q y
  deriv : ∀ y ∈ Ico c Y, HasDerivAt G.q (-G.k y) y

namespace OpenSide

variable (h : OpenSide G c Y)
include h

lemma nonneg (hy : y ∈ Ico c Y) : 0 ≤ G.q y := by
  rcases hy.1.eq_or_lt with rfl|hl
  · rw [h.zero]
  exact (h.pos _ ⟨hl, hy.2⟩).le

private lemma leg (hy : y ∈ Ico c Y) (he : 0 < e ∨ c < y) :
    Leg G (Ico c Y) id (fun x => plus (G.q x) e) (gainD G e) (driftD G e) y := by
  obtain ⟨hr, hz⟩ : 0 < e^2 + 2*G.q y ∧ 0 < plus (G.q y) e := by
    rcases he with he|hy'
    · have := h.nonneg hy
      exact ⟨by positivity, plus_pos _ he⟩
    · have := h.pos _ ⟨hy', hy.2⟩
      exact ⟨by positivity, plus_pos_of_pos this _⟩
  have hd := disc_pos hr
  have hh := h.deriv y hy
  have hdisc := deriv_disc hh (hasDerivAt_const _ e) hr
  have hplus := deriv_plus hh (hasDerivAt_const _ e) hr
  have hm := mul_pos hd hz
  refine ⟨hy, hz,
    continuousAt_const.div (hdisc.continuousAt.mul hplus.continuousAt) hm.ne',
    continuousAt_const.div hdisc.continuousAt hd.ne',
    1/(disc (G.q y) e * plus (G.q y) e), ?_, ?_, ?_, ?_⟩
  · unfold gainD; ring
  · unfold driftD; field_simp
  · refine (hasDerivAt_id y).congr_deriv ?_
    simp only [id_eq]
    field_simp
    unfold plus
    linarith only [disc_sq hr.le]
  · exact hplus.congr_deriv (by field_simp; rw [mul_zero, zero_add, id_eq])

lemma map (hr : Rides G H (Ico c Y))
    (ha : a ∈ Ico c Y) (hb : b ∈ Ico c Y) (he : 0 < e ∨ (c < a ∧ c < b)) :
    page G H b e = shoot G a b (page G H a) e := by
  funext g
  have hl (t) (ht : t ∈ uIcc b a) := h.leg (ordConnected_Ico.uIcc_subset hb ha ht)
    (he.imp_right (fun h => lt_of_lt_of_le (lt_min h.2 h.1) ht.1))
  unfold shoot gain drift
  rw [intervalIntegral.integral_symm b, intervalIntegral.integral_symm b, neg_neg]
  exact follow hr hl g

lemma horizon (hr : Rides G H (Ico c Y))
    (hL : L ∈ Ioo c Y) {f : Ink} (he : 0 < e)
    (hf : page G H L e = shoot G c L f e) :
    page G H c e = f e := by
  rw [h.map hr ⟨le_rfl, hL.1.trans hL.2⟩ ⟨hL.1.le, hL.2⟩ (Or.inl he)] at hf
  funext g
  have h1 := congrFun hf (g * SO.arc (drift G c L e))
  rw [shoot, shoot, mul_assoc g, SO.arc_neg, mul_inv_cancel, mul_one] at h1
  exact mul_left_cancel₀ (Real.exp_pos _).ne' h1

lemma escape (hr : Rides G H (Ico c Y))
    (hL : L ∈ Ioo c Y) {f : Ink} (hf : page G H L = shoot G c L f)
    (hv : ∀ e, ¬0 < e → f e = 0) (hy : y ∈ Ico c Y) (hz : 0 < z) (g) :
    H y g z = shoot G c y f (Radial.energy (G.q y) z) g := by
  let e := Radial.energy (G.q y) z
  have e1 : page G H y e g = H y g z := by
    unfold page e; rw [plus_energy hz.ne' (energy_lt (h.nonneg hy) hz).le]
  rw [← e1]
  change _ = shoot G c y f e g
  by_cases he : 0 < e
  · rw [h.map hr ⟨le_rfl, hy.1.trans_lt hy.2⟩ hy (Or.inl he), shoot,
      h.horizon hr hL he (congrFun hf _)]
    rfl
  · have hcy : c < y := lt_of_le_of_ne hy.1 (fun h' =>
      he (energy_pos (by rw [← h', h.zero]) hz))
    rw [h.map hr ⟨hL.1.le, hL.2⟩ hy (Or.inr ⟨hL.1, hcy⟩), hf,
      shoot_off (shoot_off (hv e he)), shoot_off (hv e he)]

/-- Regularity for the fixed-amplitude launch. -/
lemma shoot_cd {n : ℕ} (hq : ∀ y ∈ Ico c Y, ContDiffAt ℝ n G.q y)
    (hL : L ∈ Ioo c Y) (he : 0 < e) :
    ContDiffAt ℝ n (gain G c L) e ∧ ContDiffAt ℝ n (drift G c L) e := by

  have hh (t) (ht : t ∈ uIcc c L) : ContDiffAt ℝ n (Function.uncurry (gainD G)) (e, t) ∧
      ContDiffAt ℝ n (Function.uncurry (driftD G)) (e, t) := by
    rw [uIcc_of_le hL.1.le] at ht
    have ht' := show t ∈ Ico c Y from ⟨ht.1, ht.2.trans_lt hL.2⟩
    have hr : 0 < e^2+2*G.q t := by have := h.nonneg ht'; positivity
    have hc := (hq t ht').comp (e, t) contDiffAt_snd
    have hd := contDiffAt_disc hc contDiffAt_fst hr
    have hz := contDiffAt_plus hc contDiffAt_fst hr
    exact ⟨contDiffAt_const.div (hd.mul hz) (mul_pos (disc_pos hr) (plus_pos _ he)).ne',
      contDiffAt_const.div hd (disc_pos hr).ne'⟩
  have hn : (n : ℕ∞ω) ≠ ω := WithTop.coe_ne_top
  exact ⟨ContDiffAt.integral contDiffAt_const contDiffAt_const (fun t ht => (hh t ht).1) hn,
    ContDiffAt.integral contDiffAt_const contDiffAt_const (fun t ht => (hh t ht).2) hn⟩

end OpenSide

def geodesic (t : ℝ) (g : SO) := g * SO.arc t

lemma geodesic_flow : Packet.IsFlow geodesic where
  ang t g i := congrFun (SO.arc_ang g t) i
  dir t g i := congrFun (SO.arc_dir g t) i
  perp t g i := congrFun (SO.arc_perp g t) i

variable {m : ℕ} {t C : ℝ} {A : SO → ℝ} {v : SO → V 2}

lemma packet_reached (h : OpenSide G 0 Y)
    (hr : Rides G H (Ico 0 Y)) (hb : Beams G H T (Ico 0 Y))
    (hL : L ∈ Ioo 0 Y) {f : Ink} (hf : page G H L = shoot G 0 L f)
    (hA : Target m A v) (ha : 0 < a) (ht : 0 < t) (htY : t^19 < Y)
    (hp : Packet.Good G m Y (Icc a b) geodesic A (b0 v) C t f) :
    Profile 1 0 t (2*π*max 2 C) A v T ∧
      ∀ y ∈ Ico (t^19) Y, ∀ g,
        (1+((G.q y)^2)⁻¹) * ‖T y g‖ ≤ 2*π*t^110 := by
  have pos (e) (he : e ∈ Icc a b) := ha.trans_le he.1
  have van (e) (he : ¬0 < e) : f e = 0 := funext (hp.van e (fun hb => he (pos e hb)))
  have pw (y) (hy : y ∈ Ico 0 Y) :
      Projects (T y) (Packet.W G (Icc a b) geodesic f y) := by
    rw [← beam_packet (h.nonneg hy) measurableSet_Icc pos hp.van
      (fun g _ hz => h.escape hr hL hf van hy hz g)]
    exact hb.projects y hy
  constructor
  · refine profile hA (lt_of_lt_of_le (by norm_num) (le_max_left ..)) (fun y hy => ?_)
    have hy' : y ∈ Icc 0 (t^19) := by simpa [strip] using hy
    rw [sub_zero, one_mul]
    exact ⟨_, pw y ⟨hy'.1, hy'.2.trans_lt htY⟩, packet_strong hp ht hy'⟩
  · intro y hy g
    have hm : 0 < 1+((G.q y)^2)⁻¹ := by positivity
    rw [mul_comm, ← le_div_iff₀ hm, mul_div_assoc]
    refine (pw y ⟨le_trans (by positivity) hy.1, hy.2⟩).norm (by positivity) ?_ g
    intro g i j; rw [le_div_iff₀ hm, mul_comm]; exact hp.far y hy g i j

/-! ## Behind a first horizon -/

structure Incoming (G : Radial) (c Y : ℝ) : Prop extends OpenSide G c Y where
  end_lt : c < Y
  center : -4 < c
  core : ∀ y, y ≤ -4 → G.CoreAt y
  geo : ∀ y, y < Y → G.FrozenAt y
  neg : ∀ y, y ≤ c → G.k y < 0
  small : -G.k c < 1/2

lemma incoming {s : Shot} {lo} (h : s.Frozen lo) (hk : s.κ < 1/2) :
    Incoming s.I s.c (s.Y-s.h) where
  zero := h.qI_c
  pos _ hy := h.qI_pos _ hy.1 hy.2
  deriv _ hy := (h.frozenI _ hy.2).dq
  end_lt := h.c_lt
  center := h.c_lower
  core := h.core
  geo := h.frozenI
  neg := h.kI_neg
  small := hk

lemma tiny_pow (n : ℕ) (hn : n ≠ 0) : Tendsto (fun t : ℝ => t^n) (𝓝[>] 0) (𝓝 0) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  simpa [hn] using! (continuous_id.pow n |>.tendsto (0:ℝ))

namespace Incoming

variable (h : Incoming G c Y)
include h

lemma before (hy : y ≤ c) : y < Y := hy.trans_lt h.end_lt

private lemma collar : ∃ r, c < r ∧ StrictMonoOn G.q (Iio r) := by
  obtain ⟨_, r, ⟨hl, hr⟩, hk⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Iio_mem_nhds h.end_lt)
      ((h.geo _ h.end_lt).dk.continuousAt.eventually (gt_mem_nhds (h.neg c le_rfl))))

  have ha {y} (hy : y ∈ Iio r) : y < Y ∧ G.k y < 0 := by
    rcases le_or_gt y c with h'|h'
    · exact ⟨h.before h', h.neg y h'⟩
    · exact hk ⟨hl.trans h', hy⟩
  exact ⟨r, hr, strictMonoOn_of_hasDerivWithinAt_pos (convex_Iio _)
    (fun y hy => (h.geo y (ha hy).1).dq.continuousAt.continuousWithinAt)
    (f' := fun y => -G.k y)
    (fun y hy => (h.geo y (ha (interior_subset hy)).1).dq.hasDerivWithinAt)
    (fun _ hy => neg_pos.mpr (ha (interior_subset hy)).2)⟩

lemma mono : StrictMonoOn G.q (Iic c) :=
  h.collar.choose_spec.2.mono (fun _ hy =>
    lt_of_le_of_lt hy h.collar.choose_spec.1)

lemma nonpos (hy : y ≤ c) : G.q y ≤ 0 :=
  (h.mono.monotoneOn hy (mem_Iic.mpr le_rfl) hy).trans h.zero.le

private def back := Function.invFunOn G.q (Iio h.collar.choose)

private lemma left : LeftInvOn h.back G.q (Iio h.collar.choose) :=
  h.collar.choose_spec.2.injOn.leftInvOn_invFunOn

private lemma left' (hy : y ≤ c) : h.back (G.q y) = y :=
  h.left (hy.trans_lt h.collar.choose_spec.1)

private lemma back_zero : h.back 0 = c := by rw [← h.zero, h.left' le_rfl]

private lemma invert (ha : a ≤ 0) :
    h.back a ≤ c ∧ G.q (h.back a) = a ∧
      HasDerivAt h.back (-G.k (h.back a))⁻¹ a := by
  obtain ⟨y, hy, rfl⟩ : ∃ y, y ≤ c ∧ G.q y = a := by
    have hl : a-4 ≤ -4 := by linarith
    have hm : G.q (a-4) ≤ a := by
      rw [(h.core _ hl).q]; linarith [sq_nonneg a]
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc (hl.trans h.center.le)
      (fun y hy => (h.geo y (h.before hy.2)).dq.continuousAt.continuousWithinAt)
      ⟨hm, ha.trans h.zero.ge⟩
    exact ⟨y, hy.2, he⟩
  have hk := (neg_pos.mpr (h.neg y hy)).ne'
  have hg := h.geo _ (h.before hy)
  have hstrict : HasStrictDerivAt G.q (-G.k y) y :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun y => -G.k y)
      ((gt_mem_nhds (h.before hy)).mono (fun _ h' => (h.geo _ h').dq))
      hg.dk.continuousAt.neg
  have hl : h.back ∘ G.q =ᶠ[𝓝 y] id :=
    (gt_mem_nhds (hy.trans_lt h.collar.choose_spec.1)).mono (fun _ hx => h.left hx)
  rw [h.left' hy]
  refine ⟨hy, rfl, HasDerivAt.of_local_left_inverse ?_ (by rw [h.left' hy]; exact hg.dq) hk ?_⟩
  · rw [ContinuousAt, h.left' hy, ← hstrict.map_nhds_eq hk, tendsto_map'_iff]
    exact tendsto_id.congr' hl.symm
  · rw [← hstrict.map_nhds_eq hk, eventually_map]
    exact hl.mono (fun _ hx => congrArg G.q hx)

/-! ### Momentum-parametrized return to the horizon -/

private def loc (e t : ℝ) := h.back (t^2/2 - e*t)

private def slope (e t : ℝ) := -G.k (h.loc e t)

private def fee (e t : ℝ) := 2 / (t * h.slope e t)

private def twist (e t : ℝ) := 1 / h.slope e t

private def survival (z e : ℝ) := exp (-(∫ t in z..2*e, h.fee e t))

private def angle (z e : ℝ) := ∫ t in z..2*e, h.twist e t

private lemma leg (ht : 0 < t) (hle : t ≤ 2*e) :
    Leg G (Iio Y) (h.loc e) id (h.fee e) (h.twist e) t := by
  have hu : t^2/2-e*t ≤ 0 := by linarith [mul_le_mul_of_nonneg_right hle ht.le]
  obtain ⟨hy, hq, hb⟩ := h.invert hu
  have hk : 0 < h.slope e t := neg_pos.mpr (h.neg _ hy)
  have hx : HasDerivAt (fun t => t^2/2-e*t) (t-e) t :=
    ((((hasDerivAt_id' t).pow 2).div_const 2).sub
      ((hasDerivAt_id' t).const_mul e)).congr_deriv (by ring)
  have hd : HasDerivAt (h.loc e) ((h.slope e t)⁻¹ * (t-e)) t := hb.comp t hx
  have hc : ContinuousAt (h.slope e) t :=
    ((h.geo (h.loc e t) (h.before hy)).dk.continuousAt.comp hd.continuousAt).neg
  refine ⟨h.before hy, ht,
    continuousAt_const.div (continuousAt_id.mul hc) (mul_pos ht hk).ne',
    continuousAt_const.div hc hk.ne',
    1/(t*h.slope e t), ?_, ?_, ?_, ?_⟩
  · unfold fee; ring
  · unfold twist; rw [id_eq]; field_simp
  · refine hd.congr_deriv ?_
    change G.q (h.loc e t) = _ at hq
    rw [id_eq, hq]; field_simp; ring
  · refine (hasDerivAt_id t).congr_deriv ?_
    change 1 = _ * h.slope e t * t
    field_simp

lemma short (hy : y ≤ c) (hz : 0 < z) :
    z ≤ 2 * Radial.energy (G.q y) z := by
  apply le_of_mul_le_mul_right _ hz
  rw [mul_assoc, energy_mul _ hz.ne']
  linarith [h.nonpos hy]

private lemma reached (hr : Rides G H (Iio Y))
    (hy : y ≤ c) (hz : 0 < z) (he : Radial.energy (G.q y) z = e) (g) :
    H y g z = h.survival z e * page G H c e (g * SO.arc (h.angle z e)) := by
  have hs : z ≤ 2*e := he ▸ h.short hy hz
  have hl (t) (ht : t ∈ uIcc z (2*e)) :=
    let h' : t ∈ Icc z (2*e) := uIcc_of_le hs ▸ ht
    h.leg (hz.trans_le h'.1) h'.2
  have h1 : h.loc e z = y := by
    rw [← he, loc, energy_mul _ hz.ne', sub_sub_cancel, h.left' hy]
  have h2 : h.loc e (2*e) = c := by
    rw [loc, show (2*e)^2/2-e*(2*e) = 0 by ring, h.back_zero]
  have h3 : plus (G.q c) e = 2*e := by
    rw [h.zero, plus, disc, mul_zero, add_zero, Real.sqrt_sq (by linarith), two_mul]
  have r := follow hr hl g
  rw [h1, h2] at r
  rw [page, h3]
  exact r

private lemma transfer (hr : Rides G H (Iio Y))
    (hL : L ∈ Ioo c Y) (hy : y ≤ c) (hz : 0 < z)
    (he : Radial.energy (G.q y) z = e)
    {f : Ink} (hf : page G H L e = shoot G c L f e) (g) :
    H y g z = h.survival z e * f e (g * SO.arc (h.angle z e)) := by
  have he0 : 0 < e := he ▸ energy_pos (h.nonpos hy) hz
  rw [h.reached hr hy hz he, h.toOpenSide.horizon (hr.mono (fun _ hr => hr.2)) hL he0 hf]

lemma black (hr : Rides G H (Iio Y)) (hb : Beams G H T (Iio Y))
    (hL : L ∈ Ioo c Y) (ha : a ≤ c)
    (hv : ∀ e, 0 < e → 0 ≤ e^2 + 2*G.q a → page G H L e = 0)
    (hy : y ≤ a) (g) : ‖T y g‖ ≤ 0 := by
  have hy' := hy.trans ha
  refine hb.black (h.before hy') (fun g z hz => ?_) g
  let e := Radial.energy (G.q y) z
  have he : 0 < e := energy_pos (h.nonpos hy') hz
  have hm := h.mono.monotoneOn hy' ha hy
  have hg : 0 ≤ e^2 + 2*G.q y := (energy_sq _ hz.ne').symm ▸ sq_nonneg _
  have hoff : page G H L e = shoot G c L 0 e := by
    rw [hv e he (by linarith only [hm, hg]), shoot_off (by rfl : (0:Ink) e = 0)]
  rw [h.transfer hr hL hy' hz rfl hoff, Pi.zero_apply, Pi.zero_apply, mul_zero]

/-! ### Short-band estimates -/

variable {B δ : ℝ}

open MeasureTheory (volume)

private lemma flight (hz : 0 < z) (hle : z ≤ 2*e)
    (hd : 0 < δ)
    (hb : 0 < B) (hc : 4*B ≤ C) (hx : exp (2*B*log 4) ≤ C)
    (ht : e ∈ Icc δ (2*δ) → ∀ t ∈ Icc z (2*e), h.twist e t ∈ Icc 2 B) :
    Flight C δ z e (h.survival z e) (h.angle z e) := by
  refine ⟨(Real.exp_pos _).le, fun he => ?_⟩
  have he0 := hz.trans_le hle
  have divp := div_pos he0 hz
  have hi : IntervalIntegrable (h.fee e) volume z (2*e) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hle]
      exact fun t ht => (h.leg (hz.trans_le ht.1) ht.2).cont.continuousWithinAt)
  have hl (r : ℝ) : IntervalIntegrable (fun t => r*t⁻¹) volume z (2*e) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hle]
      exact continuousOn_const.mul (continuousOn_id.inv₀ (fun _ ht => (hz.trans_le ht.1).ne')))
  have eq (t) : h.fee e t = (2*h.twist e t)*t⁻¹ := by
    simp only [fee, twist, div_eq_mul_inv, _root_.mul_inv_rev, one_mul, mul_assoc]
  refine ⟨?_, fun hz' => ?_, ?_⟩
  · have hu := intervalIntegral.integral_mono_on hle (hl 3) hi (by
      intro s hs; rw [eq]
      exact mul_le_mul_of_nonneg_right (by linarith only [(ht he s hs).1])
        (inv_nonneg.mpr (hz.trans_le hs.1).le))
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hz he0] at hu
    refine (Real.exp_le_exp.mpr (neg_le_neg hu)).trans ?_
    rw [← mul_neg, show exp (3 * _) = _ from Real.exp_nat_mul _ 3, Real.exp_neg,
      Real.exp_log divp, inv_div]
    gcongr
    linarith only [hd, he.1]
  · refine (one_div_le_one_div_of_le (Real.exp_pos _) hx).trans ?_
    rw [one_div, ← Real.exp_neg, survival, Real.exp_le_exp, neg_le_neg_iff]
    refine (intervalIntegral.integral_mono_on hle hi (hl (2*B)) ?_).trans ?_
    · intro s hs; rw [eq]; have := hz.trans_le hs.1; gcongr
      exact (ht he s hs).2
    · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hz he0]
      gcongr
      rw [div_le_iff₀ hz]; linarith only [he.2, hz']
  · have ha := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := z) (b := 2*e) (f := h.twist e) (C := B) (by
        rw [uIoc_of_le hle]
        intro s hs
        obtain ⟨hl, hu⟩ := ht he s ⟨hs.1.le, hs.2⟩
        exact abs_le.mpr ⟨by linarith only [hl, hb], hu⟩)
    refine ha.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hd.le))
    rw [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm 4, mul_assoc]
    gcongr; linarith only [he.2, hz]

private lemma twists :
    ∃ B > 0, ∃ r > 0, ∀ e ∈ Ioo (0:ℝ) r, ∀ s ∈ Ioo (0:ℝ) r,
      h.twist e s ∈ Icc 2 B := by
  have hs : h.slope 0 0 = -G.k c := by simp only [slope, loc, mul_zero, sub_zero,
    show (0:ℝ)^2/2 = 0 by norm_num, h.back_zero]
  have hk : 0 < h.slope 0 0 := hs.symm ▸ (neg_pos.mpr (h.neg c le_rfl))
  have ht : 2 < h.twist 0 0 := (lt_div_iff₀ hk).mpr (by rw [hs]; linarith only [h.small])
  have hb : Tendsto h.back (𝓝 0) (𝓝 c) := by
    simpa only [h.back_zero] using (h.invert le_rfl).2.2.continuousAt.tendsto
  have hu : Tendsto (fun p : ℝ × ℝ => p.2^2/2-p.1*p.2) (𝓝 (0, 0)) (𝓝 0) := by
    simpa using! (((continuous_snd.pow 2).div_const 2).sub
      (continuous_fst.mul continuous_snd)).tendsto ((0, 0):ℝ×ℝ)
  have hv : Tendsto (Function.uncurry h.slope) (𝓝 (0, 0)) (𝓝 (h.slope 0 0)) := by
    rw [hs]; exact (h.geo c h.end_lt).dk.continuousAt.neg.tendsto.comp (hb.comp hu)
  have hw : Tendsto (Function.uncurry h.twist) (𝓝 (0, 0)) (𝓝 (h.twist 0 0)) :=
    tendsto_const_nhds.div hv hk.ne'

  obtain ⟨r, hr, ha⟩ := Metric.eventually_nhds_iff.mp
    (hw.eventually (Icc_mem_nhds ht (lt_add_one _)))
  refine ⟨h.twist 0 0+1, by linarith only [ht], r, hr,
    fun e he s hs => @ha (e, s) ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos he.1, abs_of_pos hs.1]
  exact max_lt he.2 hs.2

private lemma near_q :
    ∃ d > 0, ∀ᶠ y in 𝓝 c, y ≤ c → -G.q y ∈ Icc (d*(c-y)) (c-y) := by
  obtain ⟨d, hd, hdk⟩ := exists_between (neg_pos.mpr (h.neg c le_rfl))
  have hs := (h.geo _ h.end_lt).dq.tendsto_slope.eventually
    (Icc_mem_nhds hdk (by linarith only [h.small] : -G.k c < 1))
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hs] with y hs hy
  rcases hy.eq_or_lt with rfl|hy
  · simp [h.zero]
  specialize hs hy.ne
  rw [slope_def_field, h.zero, sub_zero] at hs
  obtain ⟨hl, hu⟩ := hs
  rw [le_div_iff_of_neg (sub_neg.mpr hy)] at hl
  rw [div_le_iff_of_neg (sub_neg.mpr hy)] at hu
  constructor <;> linarith only [hl, hu]

private structure Brief (h : Incoming G c Y) (t C : ℝ) : Prop where
  tiny : t ∈ Ioc 0 1
  large : 1 ≤ C
  cut : 2*(t^10)^2 < -G.q (c-t^19)
  shell : ∀ y ∈ Icc (c-t^19) c, -G.q y ≤ c-y ∧ G.R y ∈ Icc (1/C) C
  short : ∀ z e : ℝ, 0 < z → z ≤ 2*e →
    Flight C (t^10) z e (h.survival z e) (h.angle z e)

private lemma brief :
    ∃ C ≥ (1:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), Brief h t C := by
  obtain ⟨B, hb, r, hr, tw⟩ := h.twists
  obtain ⟨d, hd, hq⟩ := h.near_q
  obtain ⟨C, hC, hC1, hC2, hC3, hC4⟩ :
      ∃ C : ℝ, 1 ≤ C ∧ 4*B ≤ C ∧ exp (2*B*log 4) ≤ C ∧ G.R c < C ∧ 1/G.R c < C := by
    exact (eventually_ge_atTop _ |>.and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and (eventually_gt_atTop _))))).exists
  have hR := h.geo c h.end_lt
  have hC5 : 1/C < G.R c := by
    rw [div_lt_iff₀ (zero_lt_one.trans_le hC), mul_comm]
    exact (div_lt_iff₀ hR.R_pos).mp hC4
  obtain ⟨l, u, ⟨hl, hu⟩, shell⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hq.and (hR.dR.continuousAt.eventually (Icc_mem_nhds hC5 hC3)))
  refine ⟨C, hC, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      Ioo_mem_nhdsGT (half_pos hd),
      (tiny_pow 19 (by decide)).eventually (gt_mem_nhds (sub_pos.mpr hl)),
      (tiny_pow 10 (by decide)).eventually (gt_mem_nhds (show 0 < r/4 by positivity))]
    with t ht ht' htL htR
  have ht0 := ht.1
  have hl' : l < c - t^19 := by linarith only [htL]
  refine ⟨ht, hC, ?_, fun y hy => ?_, fun z e hz he => ?_⟩
  · have hc : c - t^19 ≤ c := sub_le_self _ (by positivity)
    refine lt_of_lt_of_le ?_ ((shell ⟨hl', hc.trans_lt hu⟩).1 hc).1
    rw [sub_sub_cancel, show 2*(t^10)^2 = 2*t*t^19 by ring]
    gcongr
    linarith only [ht'.2]
  · obtain ⟨h1, h2⟩ := shell ⟨hl'.trans_le hy.1, hy.2.trans_lt hu⟩
    exact ⟨(h1 hy.2).2, h2⟩
  · refine h.flight hz he (by positivity) hb hC1 hC2 (fun he' s hs =>
      tw _ ⟨by linarith only [hz, he], ?_⟩ _ ⟨hz.trans_le hs.1, ?_⟩)
    all_goals linarith only [htR, hr, he'.2, hs.2]

end Incoming

/-! ## I layer from a prescribed horizon amplitude -/

def flash (t : ℝ) (s : SO → ℝ) : Ink :=
  fun e g => (bump (t^10) e)^2 * s g

lemma flash_off (ht : 0 < t) (s : SO → ℝ)
    (he : e ∉ Icc (t^10) (2*t^10)) : flash t s e = 0 := by
  funext; rw [flash, bump_off (by positivity) he, sq, zero_mul, zero_mul]; rfl

structure Radiates (G : Radial) (H : Glow) (T : Layer.Field) (U : Set ℝ) : Prop
    extends Beams G H T U where
  rides : Rides G H U

namespace Incoming

lemma blackout (h : Incoming G c Y)
    (hr : Radiates G H T (Iio Y)) (hL : L ∈ Ioo c Y) {δ : ℝ}
    (ha : a ≤ c) (hq : 2*δ^2 < -G.q a)
    (hoff : ∀ e, 2*δ < e → page G H L e = 0) (hy : y ≤ a) (g) :
    ‖T y g‖ ≤ 0 := by
  refine h.black hr.rides hr.toBeams hL ha (fun e he he' => hoff e ?_) hy g
  by_contra! hb
  linarith only [hq, he', pow_le_pow_left₀ he.le hb 2]

theorem flash_layer (h : Incoming G c Y) (hL : L ∈ Ioo c Y)
    (hA : Target m A v) {M} (hl : Loose (style A v) M) :
    ∃ D ≥ (1:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ {H₀ T₀ H T}, Radiates G H₀ T₀ (Iio Y) → Radiates G H T (Iio Y) →
        page G H₀ L = shoot G c L (flash t (fun _ => M)) →
        page G H L = shoot G c L (flash t (style A v)) →
        (∀ y ≤ c - t^19, ∀ g, ‖T y g‖ ≤ 0) ∧ Profile (-1) c t D A v T := by
  obtain ⟨C, hC, he⟩ := h.brief
  have hx : 1 ≤ 64*cost C*(M*C) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_cost hC))
    (one_le_mul_of_one_le_of_one_le hl.large hC)
  refine ⟨_, one_le_mul_of_one_le_of_one_le one_circle hx, ?_⟩
  filter_upwards [he] with t ht H₀ T₀ H T hr₀ hr hf₀ hf
  have ht0 := ht.tiny.1
  constructor
  · intro y hy g
    refine h.blackout hr hL (sub_le_self _ (by positivity)) ht.cut ?_ hy g
    intro e he; rw [hf]; exact shoot_off (flash_off ht0 _ (fun h => he.not_ge h.2))
  refine profile hA (zero_lt_one.trans_le hx) (fun y hy => ?_)

  obtain ⟨hy1, hy2⟩ := hy
  have hyle : y ≤ c := by linarith only [hy1]
  have hyG := h.before hyle
  obtain ⟨ha, hb⟩ := ht.shell y ⟨by linarith only [hy2], hyle⟩
  have hp : Pairing (G.q y) (G.R y) (t^10) (c-y) C M A v (H₀ y) (H y) := by
    refine ⟨by positivity, h.nonpos hyle, ha, hC, hb, hl, fun z hz => ?_⟩
    exact ⟨_, _, ht.short z _ hz (h.short hyle hz),
      h.transfer hr₀.rides hL hyle hz rfl (congrFun hf₀ _) 1,
      h.transfer hr.rides hL hyle hz rfl (congrFun hf _)⟩
  rw [neg_one_mul, neg_sub]
  exact ⟨_, hr.projects y hyG,
    (hp.pattern (hr₀.has y hyG 1) (hr.has y hyG)).strong ht.tiny⟩

end Incoming

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe
