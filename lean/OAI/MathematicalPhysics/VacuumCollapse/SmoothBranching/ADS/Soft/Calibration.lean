module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBalanced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Comb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.BlueGram
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Read
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Calibration of launch knobs

The auxiliary forces need specific mode targets (`Beacons`). We give them via
* the right inverse to the ultra coordinates,
* compact-column duals from the quantitative independence at the pump.

We also give the change of variables for probing the ultra coordinates (`Key`),
using angular visibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

public section
noncomputable section
section

open Ultra Years WGeo Wave Wave.WStable MeasureTheory
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped InnerProductSpace Real Years.TimePrice Bay

section

theorem even_neg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (h : x = -x) : x = 0 := by
  rw [← add_eq_zero_iff_eq_neg, ← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-! ### Launch targets -/

namespace CompassRose

private theorem coprod_bound {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E →L[ℝ] G} {v : F →L[ℝ] G} {r : ℝ} (hr : 2 ≤ r)
    (hu : ‖u‖ ≤ r) (hv : ∀ x, ‖v x‖ ≤ ‖x‖) :
    ‖u.coprod v‖ ≤ r ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) (fun a => ?_)
  change ‖u a.1 + v a.2‖ ≤ _
  apply (norm_add_le ..).trans
  calc
    _ ≤ r * ‖a‖ + ‖a‖ := by
      apply add_le_add _ ((hv a.2).trans (le_max_right ..))
      exact (u.le_opNorm _).trans
        (mul_le_mul hu (le_max_left ..) (norm_nonneg _) (by linarith))
    _ ≤ _ := by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-- Scaled compact-column duals in the span of the columns. -/
private theorem duals
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (u : E →ₗ[ℝ] F) (T : E →L[ℝ] G) (a b : ℝ)
    (hu : ∀ x, ‖x‖ ≤ a * ‖u x‖) (hc : ‖b‖ * (‖T‖ * a) ≤ 1) :
    ∃ B : G →L[ℝ] F, (∀ y, ‖B y‖ ≤ ‖y‖) ∧
      (∀ y, ∃ x, u x = B y) ∧ (∀ x y, ⟪u x, B y⟫_ℝ = b * ⟪T x, y⟫_ℝ) := by
  have hi : Function.Injective u := by
    refine (injective_iff_map_eq_zero u).mpr fun x h => ?_
    simpa [h] using hu x
  let P := LinearEquiv.ofInjective u hi
  let A := b • (T ∘L P.symm.toLinearMap.toContinuousLinearMap)
  have ha : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro z
    obtain ⟨x, rfl⟩ := P.surjective z
    change ‖b • T (P.symm (P x))‖ ≤ 1 * ‖u x‖
    rw [P.symm_apply_apply, norm_smul]
    price [hc, T.le_opNorm x, hu x]
  refine ⟨u.range.subtypeL ∘L A.adjoint, fun y => ?_, fun y => (A.adjoint y).property, fun x y => ?_⟩
  · calc
      _ ≤ ‖A.adjoint‖ * ‖y‖ := A.adjoint.le_opNorm _
      _ ≤ ‖y‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_of_le_one_left (norm_nonneg _) ha
  · change ⟪P x, A.adjoint y⟫_ℝ = _
    rw [A.adjoint_inner_right]
    change ⟪b • T (P.symm (P x)), y⟫_ℝ = _
    rw [P.symm_apply_apply, real_inner_smul_left]

abbrev Q := EuclideanSpace ℝ (Fin 4)

def T : (ℝ × V 3) →L[ℝ] Q :=
  (EuclideanSpace.equiv _ _).symm.toContinuousLinearMap ∘L (txCLE 3).toContinuousLinearMap

variable [Request] [Design] [Scene] [Dial] [Signal] [Rack]

section
variable [UIdx]

def u : (ℝ × V 3) →ₗ[ℝ] Tune where
  toFun x := -Tune.J (Tune.cardLie x.1 x.2 signal)
  map_add' x y := by
    rw [Prod.fst_add, Prod.snd_add, Tune.cardLie_add,
      add_apply, map_add, neg_add]
  map_smul' r x := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Tune.cardLie_smul,
      smul_apply, Tune.J.map_smul_of_tower, RingHom.id_apply, smul_neg]

def k : ℝ := (c 160 : ℝ) + 1

structure Good (F : Launch.Axle →L[ℝ] Tune) : Prop where
  price : ‖F‖ ≤ cost ^ 2
  real a : Tune.real (F a)
  cut a : Tune.cut low (F a) = F a
  lift a : spool.L 0 (F a) = a.1
  dual a t x :
    (⟪Tune.cardLie t x signal, Tune.J (F a)⟫_ℂ).re = d ^ k * (tx t x ⬝ᵥ a.2.ofLp)

def choices : Launch.Axle →L[ℝ] Tune := Classical.epsilon Good

omit [Dial] [Rack] in
private theorem u_inner (x) (y : Tune) :
    (⟪Tune.cardLie x.1 x.2 signal, Tune.J y⟫_ℂ).re = ⟪u x, y⟫_ℝ := by
  rw [← neg_neg ⟪_, Tune.J y⟫_ℂ, ← Tune.J_inner, ← inner_neg_left]
  change (⟪u x, y⟫_ℂ).re = _
  simp only [PiLp.inner_apply, Complex.inner, RCLike.inner_apply, Complex.re_sum]

end

private theorem good [SecMetric] [Puffer] [Pace]
    [SignalOK] [BlueGram] [RackOK] :
    Ev (Good choices) := by
  have hc : Ev (‖d ^ k‖ * (‖T‖ * d ^ (-(c 160 : ℝ))) ≤ 1) := by
    unfold k
    price []
  filter_upwards [SignalOK.echoes, BlueGram.blue, RackOK.fits, hc,
    show Ev (2 ≤ cost) from by price []] with i signalOK blue fit hc hc'
  have hu x : ‖x‖ ≤ d ^ (-(c 160 : ℝ)) * ‖u x‖ := by
    simpa [u] using blue.lower x.1 x.2
  obtain ⟨B, hb, hb', dual⟩ := duals u T _ _ hu hc
  have even_ x : Tune.inv (u x) = u x := by
    simp only [u, LinearMap.coe_mk, AddHom.coe_mk, map_neg, Tune.inv_J,
      ← Tune.cardLie_inv, signalOK.inv]
  apply Classical.epsilon_spec
  refine ⟨spool.seed.coprod B, ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun a t x => ?_⟩
  · exact coprod_bound hc' fit.norm_seed hb
  · obtain ⟨x, hx⟩ := hb' a.2
    change Tune.rev (spool.seed a.1 + B a.2) = spool.seed a.1 + B a.2
    rw [map_add, fit.real_seed, ← hx]
    simp [u, Tune.rev_J, ← Tune.cardLie_rev, show Tune.rev signal = signal from signalOK.real]
  · obtain ⟨x, hx⟩ := hb' a.2
    change Tune.cut low (spool.seed a.1 + B a.2) = spool.seed a.1 + B a.2
    rw [map_add, fit.low_seed, ← hx]
    simp [u, ← Tune.J_cut, ← Tune.cardLie_cut, signalOK.cut]
  · obtain ⟨x, hx⟩ := hb' a.2
    have h := (fit.point (t := 0) (by rw [abs_zero]; exact inv_nonneg.mpr m_pos.le)).odd_L (u x)
    rw [even_] at h
    change spool.L 0 (spool.seed a.1 + B a.2) = _
    rw [map_add, fit.right_inv, ← hx, even_neg_zero h, add_zero]
  · change (⟪_, Tune.J (spool.seed a.1 + B a.2)⟫_ℂ).re = _
    have h := Tune.inv_inner (Tune.cardLie t x signal) (Tune.J (spool.seed a.1))
    rw [← Tune.cardLie_inv, signalOK.inv, Tune.inv_J, fit.odd_seed, map_neg, inner_neg_right] at h
    rw [map_add, inner_add_right, neg_eq_self.mp h.symm, zero_add,
      u_inner (t,x), dual, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl

end CompassRose

variable [Request] [Design] [Scene] [Dial]

variable [Signal] [Rack]

@[instance_reducible, expose] def makeBeacons : Beacons := ⟨CompassRose.choices⟩

attribute [local instance] makeBeacons

variable [SecMetric] [Puffer] [Pace] [SignalOK] [BlueGram] [RackOK]

theorem makeBeaconsOK : BeaconsOK :=
  ⟨CompassRose.good.mono fun g => g.price, CompassRose.good.mono fun g => g.real,
    CompassRose.good.mono fun g => g.cut⟩

theorem makeBalanced : Balanced :=
  ⟨CompassRose.good.mono fun g => g.lift,
    CompassRose.k, CompassRose.good.mono fun g => g.dual⟩

end

private theorem cont_antipode : Continuous (fun n : S2 => -n) :=
  continuous_induced_rng.mpr (continuous_subtype_val.neg)

variable [Request] [Design] [Scene] [Pace]

/-! ### Listening band and sampled response -/

section
variable [timing : Timing] [Sparse]
include timing

omit [Sparse] in
theorem rates_sigma :
    Ev (M ^ (1.0001 : ℝ) ≤ sigma ∧ sigma ≤ M ^ (0.9999 : ℝ)) :=
  Timing.rates.mono fun h => ⟨h.1, h.2.1⟩

omit [Sparse] in
theorem sigma_pos : Ev (0 < sigma) := by price [rates_sigma]

private theorem pulse_bounds :
    Ev (chi * Real.log N ≤ 2 * π * sigma * pulseDay ∧
      2 * π * sigma * pulseDay ≤ 2 * chi * Real.log N) := by
  have h : Ev (2 * π * sigma ≤ chi * Real.log N) :=
    ((show Ev (2 * π * sigma ≤ 1) from by price [rates_sigma, Real.pi_le_four]).and
      (show Ev (1 ≤ chi * Real.log N) from by price [])).mono fun p => p.1.trans p.2
  filter_upwards [sigma_pos, h] with i hs h
  have hp : 0 < 2 * π * sigma := by positivity
  constructor
  · rw [← div_le_iff₀' hp]
    exact Nat.le_ceil _
  · have k := Nat.ceil_lt_add_one
      (div_nonneg (hp.le.trans h) hp.le : 0 ≤ chi * Real.log N / (2 * π * sigma))
    rw [← sub_lt_iff_lt_add, lt_div_iff₀' hp] at k
    unfold pulseDay
    linarith only [k, h]

theorem pulseDay_span : Ev (sigma * pulseDay ≤ cost) := by
  price [pulse_bounds, Real.two_le_pi]

theorem listening_span :
    Ev (startListening ≤ pulseDay ∧ (pulseDay : ℝ) ≤ endListening) := by
  have hlo : Ev (startListening ≤ pulseDay) := by
    unfold startListening
    have t : Ev (2 * π * (c 196 * Real.log d⁻¹) ≤ chi * Real.log N) := by
      price [Real.two_le_pi, Real.pi_le_four]
    filter_upwards [sigma_pos, pulse_bounds, t] with i hs h t
    rw [div_le_iff₀' hs, ← mul_le_mul_iff_right₀ (show 0 < 2 * π by positivity),
        ← mul_assoc (2 * π) sigma]
    exact t.trans h.1
  refine hlo.and ?_
  unfold endListening
  price [pulseDay_span, rates_sigma]

theorem pulseDay_early : Ev (2 * π * pulseDay < fullT / 2) := by
  unfold fullT
  have t : Ev (2 * (2 * chi * Real.log N) < (1 - gam) * (-Real.log m)) := by price []
  filter_upwards [sigma_pos, pulse_bounds, t] with i hs h t
  rw [lt_div_iff₀ zero_lt_two, lt_div_iff₀ hs]
  linarith only [h.2, t]

end

/-- Time samples used for the probe density. -/
@[expose] def days [UIdx] := Finset.Ico 10 pulseDay

theorem days_card [UIdx] : days.card ≤ pulseDay := by simp [days]

@[expose] def shade [Dial] [Paint] [UIdx] (p : Dial.V) : Dens :=
  fun n => palette.mix p (n.val 2 / belt)

variable [Lumen] [Yard]

@[expose] def sound [UIdx] (ρ : Dens) (j : ℕ) : Tune :=
  ∫ n, ρ n • loupe.read (date j) n ∂area2

@[expose] def bill [Dial] [Rack] [UIdx] (ρ : Dens) : Dial.V :=
  spool.listen (sound ρ) pulseDay

@[expose] def hueOdd (ρ : Dens) : Dens :=
  fun n => (ρ n - ρ (-n)) / 2

omit [Request] [Design] [Scene] [Pace] [Lumen] [Yard] in
theorem continuous_hueOdd {ρ : Dens} (h : Continuous ρ) : Continuous (hueOdd ρ) :=
  (h.sub (h.comp cont_antipode)).div_const _

variable [Dial] [Paint] [Rack]

section
variable [UIdx]

/-- Properties in the listening band; quantitative visibility is `detect`. -/
structure Listening : Prop where
  speed : 0 < sigma
  duration : (days.card : ℝ) * sigma ≤ cost
  area : area2.real Set.univ ≤ cost
  clear (j : ℕ) (hj : j ∈ days) : loupe.ClearSound (date j)
  continuous (p : Dial.V) : Continuous (shade p)
  small (p : Dial.V) (n : S2) : |shade p n| ≤ cost / 2 * ‖p‖
  detect (p : Dial.V) : ‖p‖ ≤ cost * ‖bill (shade p)‖

section
omit [Pace] [Lumen] [Yard] [Rack]

theorem shade_sub (p q : Dial.V) : shade (p - q) = shade p - shade q := by
  funext n
  simp [shade, Palette.mix, sub_mul, Finset.sum_sub_distrib]

theorem shade_smul (a : ℝ) (p : Dial.V) : shade (a • p) = a • shade p := by
  funext n
  simp [shade, Palette.mix, Finset.mul_sum, mul_assoc]

end
section
omit [Pace] [Dial] [Paint] [Rack]

theorem sound_zero (j : ℕ) : sound 0 j = 0 := by simp [sound]

theorem sound_smul (a : ℝ) (ρ : Dens) (j : ℕ) :
    sound (a • ρ) j = a • sound ρ j := by
  simp [sound, mul_smul, integral_smul]

end
section
omit [Paint]

theorem bill_formula (ρ : Dens) :
    bill ρ = √sigma • ∑ j ∈ days, spool.discount (date j)
      (spool.L (date j) (-Tune.J (sound ρ j))) := rfl

theorem bill_zero : bill 0 = 0 := by
  simp only [bill_formula, sound_zero, map_zero, neg_zero, Finset.sum_const_zero, smul_zero]

theorem bill_smul (a : ℝ) (ρ : Dens) : bill (a • ρ) = a • bill ρ := by
  rw [bill_formula, bill_formula, smul_comm a, Finset.smul_sum (r := a)]
  simp only [sound_smul, Tune.J.map_smul_of_tower, ← smul_neg, map_smul]

end

namespace Listening
variable (h : Listening)
include h

variable {ρ r : Dens} {j : ℕ}

private theorem integrable (hj : j ∈ days) (hc : Continuous ρ) :
    Integrable (fun n => ρ n • loupe.read (date j) n) area2 :=
  (hc.smul (h.clear j hj).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sound_sub (hj : j ∈ days) (hc : Continuous ρ) (hr : Continuous r) :
    sound (ρ - r) j = sound ρ j - sound r j := by
  rw [sound, sound, sound, ← integral_sub (h.integrable hj hc) (h.integrable hj hr)]
  simp only [Pi.sub_apply, sub_smul]

theorem bill_sub (hc : Continuous ρ) (hr : Continuous r) :
    bill (ρ - r) = bill ρ - bill r := by
  rw [bill_formula, bill_formula, bill_formula, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun _ hj => ?_
  rw [h.sound_sub hj hc hr, map_sub, neg_sub', map_sub, map_sub]

theorem sound_inv (hj : j ∈ days) (hc : Continuous ρ) :
    Tune.inv (sound ρ j) = sound (fun n => ρ (-n)) j := by
  have mp : MeasurePreserving (fun q : S2 => -q) area2 area2 :=
    sph.mp_orthogonal (-LinearMap.id) (fun x => rad_neg x) (fun _ => rfl)
  have hinv : ∀ n : S2, - -n = n := fun n => Subtype.ext (neg_neg n.val)
  have me := cont_antipode.isClosedEmbedding ((show Function.Involutive _ from hinv).injective)
  unfold sound
  conv => rhs; rw [← mp.integral_comp me.measurableEmbedding]
  rw [← Tune.inv.integral_comp_comm (h.integrable hj hc)]
  simp only [Tune.inv.map_smul_of_tower, (h.clear j hj).inv, hinv]

theorem sound_hueOdd (hj : j ∈ days) (hc : Continuous ρ) :
    sound (hueOdd ρ) j = (2 : ℝ)⁻¹ • (sound ρ j - Tune.inv (sound ρ j)) := by
  have hr : Continuous (fun n => ρ (-n)) := hc.comp cont_antipode
  rw [h.sound_inv hj hc, ← h.sound_sub hj hc hr, ← sound_smul]
  congr 2
  funext n
  simp [hueOdd, div_eq_inv_mul]

theorem sound_norm (hj : j ∈ days) {A : ℝ} (ha : 0 ≤ A) (hb : ∀ n, |ρ n| ≤ A) :
    ‖sound ρ j‖ ≤ cost ^ 2 * √sigma * A := by
  have cp := cost_pos
  calc
    _ ≤ A * (cost * √sigma) * area2.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards with n
      rw [norm_smul]
      exact mul_le_mul (hb n) ((h.clear j hj).small n) (norm_nonneg _) ha
    _ ≤ A * (cost * √sigma) * cost :=
      mul_le_mul_of_nonneg_left h.area (by positivity)
    _ = _ := by ring

theorem bill_norm
    (hdisc : ∀ j ∈ days, ‖spool.discount (date j)‖ ≤ 1 ∧ ‖spool.L (date j)‖ ≤ cost)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ n, |ρ n| ≤ A) :
    ‖bill ρ‖ ≤ cost ^ 4 * A := by
  have cp := cost_pos
  rw [bill_formula, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ √sigma * (∑ _j ∈ days, cost * (cost ^ 2 * √sigma * A)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      refine norm_sum_le_of_le _ fun j hj => ?_
      obtain ⟨hd, hl⟩ := hdisc j hj
      apply ((spool.discount _).le_of_opNorm_le hd _).trans
      rw [one_mul]
      apply ((spool.L _).le_of_opNorm_le hl _).trans
      rw [norm_neg, Tune.norm_J]
      exact mul_le_mul_of_nonneg_left (h.sound_norm hj ha hb) cp.le
    _ = (days.card * sigma) * (cost ^ 3 * A) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      nth_rw 3 [← Real.sq_sqrt h.speed.le]
      ring
    _ ≤ cost * (cost ^ 3 * A) := mul_le_mul_of_nonneg_right h.duration (by positivity)
    _ = _ := by ring

end Listening
end

theorem listening [ReadOK] [PaintOK] [Timing] [Sparse] : Ev Listening := by
  have hcost : Ev (Dial.size * d ^ (-1 : ℝ) ≤ cost / 2) := by price []
  have harea : Ev (area2.real Set.univ ≤ cost) := by price []
  filter_upwards [ReadOK.observes, listening_span, sigma_pos, pulseDay_span, harea,
    hcost, PaintOK.smooth, PaintOK.tame 1 zero_lt_one 0] with
      k obs span hs hd ha hc sm bd
  refine ⟨hs, ?_, ha, fun j hj => ?_, fun p => ?_, fun p n => ?_,
    fun p => obs.detects p _ span.1 span.2⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr days_card) hs.le).trans hd
  · apply obs.windows
    exact (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le).trans span.2
  · unfold shade Palette.mix
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (sm i).1.continuous.comp
      (((continuous_apply 2).comp continuous_subtype_val).div_const _)
  · calc
      _ ≤ ∑ _ : Fin Dial.size, ‖p‖ * (d ^ (-1 : ℝ)) := by
        rw [← Real.norm_eq_abs, shade, Palette.mix]
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul]
        refine mul_le_mul (PiLp.norm_apply_le p i) ?_ (norm_nonneg _) (norm_nonneg _)
        simp only [iteratedDeriv_zero] at bd
        exact bd i _
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          mul_comm ‖p‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

/-! ### Change of variables -/

/-- Scale of a density perturbation's effect on the ultra coordinates. -/
@[expose] def rainScale [UIdx] := m / √sigma

variable [Indicator]

@[expose] def Keys [UIdx] (F : Dial.V →L[ℝ] Dial.V) : Prop :=
  ∀ a, ((2 * rainScale) * scaleReading) • bill (shade (F a)) =
    (-(m / M)) • a

class Keyed [Key] : Prop where
  keys : Ev (Keys aimKey)

private theorem keys_exists [UIdx] (h : Listening) (hs : scaleReading ≠ 0) :
    ∃ F, Keys F := by
  let B : Dial.V →ₗ[ℝ] Dial.V :=
    { toFun := fun p => bill (shade p)
      map_add' := fun p q => by
        rw [← sub_eq_iff_eq_add, ← h.bill_sub (h.continuous _) (h.continuous _),
          ← shade_sub, add_sub_cancel_right]
      map_smul' := fun c p => by rw [shade_smul, bill_smul, RingHom.id_apply] }
  have hi : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun p hp => ?_
    change bill (shade p) = 0 at hp
    simpa [hp] using h.detect p
  let E := LinearEquiv.ofBijective B ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩
  let b := (2 * rainScale) * scaleReading
  refine ⟨((-(m / M)) / b) • E.symm.toLinearMap.toContinuousLinearMap, fun a => ?_⟩
  have hb : b ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (div_pos m_pos (Real.sqrt_pos.2 h.speed)).ne') hs
  change b • E ((-(m / M) / b) • E.symm a) = _
  rw [map_smul, E.apply_symm_apply, smul_smul, mul_div_cancel₀ _ hb]

@[instance_reducible, expose] def makeKey : Key :=
  ⟨Classical.epsilon Keys⟩

attribute [local instance] makeKey in
theorem makeKeyed [ReadOK] [PaintOK] [Timing] [Sparse] [IndicatorOK] : Keyed := by
  constructor
  have hs : Ev (scaleReading ≠ 0) := by price [IndicatorOK.lower]
  filter_upwards [listening, hs] with i h hs
  exact Classical.epsilon_spec (keys_exists h hs)

theorem makeKeyOK [Key] [Keyed] : KeyOK := by
  constructor
  filter_upwards [Keyed.keys] with i hk
  intro p q he
  have hz : (-(m / M)) • (p - q) = 0 := by rw [smul_sub, ← hk, ← hk, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
    (neg_ne_zero.mpr (div_pos m_pos M_pos).ne'))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Soft.makeBeacons
  SmoothBranching.ADS.Soft.makeBeaconsOK
  SmoothBranching.ADS.Soft.makeBalanced
  SmoothBranching.ADS.Soft.makeKey
  SmoothBranching.ADS.Soft.makeKeyed
  SmoothBranching.ADS.Soft.makeKeyOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
