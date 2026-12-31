module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsBasic

-- internal

/-!
# The scale channel

Properties of the slow negative-feedback channel on one block or the
whole axis; see `Hum` for setup.

* Timing `scaleStamp_window`, `onSensor_before`, `hitsScale.before`:
  stay in block and sensor — stamp — actuation have gaps ≥ .25.
* `scaleZ_integral`: recover input coefficients (any endpoints in quiet regions).
* `scaleAux_sym`, `scaleCoeff_dom`: pointwise estimates.
  Also linearities (under local continuity hypotheses where needed)
  and equivariance for echo shift.
* `scaleCh_good`: plug-compatible with scale-setting API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Price Tactic.Generic
open ER Set Filter Topology MeasureTheory

section
variable [Epoch]

/-! ## A single step -/

theorem scaleNegStep_left {t : ℝ} (ht : t ≤ Δ - 0.5) : scaleNegStep t = 0 := /-impl-/ by
  rw [scaleNegStep, Real.smoothTransition.zero_of_nonpos (by price), neg_zero]

theorem scaleNegStep_right {t : ℝ} (ht : Δ - 0.4 ≤ t) : scaleNegStep t = -1 := /-impl-/ by
  rw [scaleNegStep, Real.smoothTransition.one_of_one_le (by price)]

theorem scaleNegStep_smooth : ContDiff ℝ (⊤ : ℕ∞) scaleNegStep := /-impl-/ by
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).add contDiff_const))).neg

private lemma stepDer (t : ℝ) : HasDerivAt scaleNegStep (deriv scaleNegStep t) t := /-impl-/
  (scaleNegStep_smooth.differentiable (by simp) t).hasDerivAt

private lemma stepDer_left {t : ℝ} (ht : t ≤ Δ - 0.5) : deriv scaleNegStep t = 0 := /-impl-/
  (uniqueDiffWithinAt_Iic t).eq_deriv _ (stepDer t).hasDerivWithinAt
    ((hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ h => scaleNegStep_left (le_trans h ht)) (scaleNegStep_left ht))

private lemma stepDer_right {t : ℝ} (ht : Δ - 0.4 ≤ t) : deriv scaleNegStep t = 0 := /-impl-/
  (uniqueDiffWithinAt_Ici t).eq_deriv _ (stepDer t).hasDerivWithinAt
    ((hasDerivAt_const t (-1 : ℝ)).hasDerivWithinAt.congr
      (fun _ h => scaleNegStep_right (le_trans ht h)) (scaleNegStep_right ht))

theorem scaleNegStep_act {t : ℝ} (ht : t ∈ tsupport (deriv scaleNegStep)) :
    t ∈ Icc (Δ - 0.5) (Δ - 0.4) := /-impl-/ by
  refine closure_minimal ?_ isClosed_Icc ht
  intro x hx
  exact ⟨le_of_not_ge (fun h => hx (stepDer_left h)),
    le_of_not_ge (fun h => hx (stepDer_right h))⟩

omit [Epoch] in
lemma scaleTime_grad {f : ℝ → ℝ} {x : X 4} {a : ℝ} (hf : HasDerivAt f a (x 0)) :
    grad4 (fun y => f (y 0)) x = X.cons a 0 := /-impl-/ by
  funext i
  change fderiv ℝ (f ∘ Axes.coord (0 : Fin 4)) x (axis (X 4) i) = _
  rw [(hf.comp_hasFDerivAt x (Axes.coord _).hasFDerivAt).fderiv]
  rw [smul_apply, Axes.coord_axis, smul_eq_mul]
  induction i using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl, mul_one]; rfl
  | succ i =>
    rw [ite_eq_right (Ne.symm i.succ_ne_zero), mul_zero]
    rfl

theorem scaleNegStep_grad (x : X 4) :
    grad4 (fun y => scaleNegStep (y 0)) x =
      X.cons (deriv scaleNegStep (x 0)) 0 := /-impl-/ by
  exact scaleTime_grad (stepDer _)

/-! ## Stream of actuations -/

private lemma markNext (i : ℤ) : mark (i+1) = mark i + Δ := /-impl-/ by simp [mark, add_mul]

theorem scaleStamp_window (i : ℤ) : scaleStamp i ∈ Icc (mark i+0.25) (mark (i+1)-0.75) := /-impl-/ by
  rw [markNext, scaleStamp]
  constructor <;> price [one_le_Δ]

/-- Over a block, including both adjacent quiet intervals. -/
private lemma scale_window {t : ℝ} {i : ℤ}
    (ht : t ∈ Icc (mark i - 0.4) (mark (i+2) - 0.5)) :
    (∀ M, scaleZ M t = M i * deriv scaleNegStep (t - mark i)) ∧
    (∀ c, scaleBias c t = c * (i - scaleNegStep (t - mark i))) := /-impl-/ by
  have hd := one_le_Δ
  have floorEq (j : ℤ) (ha : mark j ≤ t) (hb : t < mark j + Δ) : ⌊t / Δ⌋ = j :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ Δ_pos).mpr ha, (div_lt_iff₀ Δ_pos).mpr (by
      rwa [add_mul, one_mul])⟩
  simp only [scaleZ, scaleBias]
  rcases ht with ⟨hl, hr⟩
  rcases lt_or_ge t (mark i) with h | h
  · have he := markNext (i-1)
    rw [sub_add_cancel] at he
    have hp : Δ - 0.4 ≤ t - mark (i-1) := by price
    have hn : t - mark i ≤ Δ - 0.5 := by price
    rw [floorEq (i-1) (by price) (by price),
      scaleNegStep_right hp, stepDer_right hp, scaleNegStep_left hn, stepDer_left hn]
    simp
  rcases lt_or_ge t (mark i + Δ) with h' | h'
  · rw [floorEq i h h']
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [show i + 2 = i + 1 + 1 from (add_assoc i 1 1).symm, markNext] at hr
    have hp : Δ - 0.4 ≤ t - mark i := by price
    have hn : t - mark (i+1) ≤ Δ - 0.5 := by price
    rw [floorEq (i+1) (by rwa [markNext]) (by price),
      scaleNegStep_right hp, stepDer_right hp, scaleNegStep_left hn, stepDer_left hn]
    simp

private lemma around {t : ℝ} {i : ℤ} (ht : t ∈ Icc (mark i) (mark (i+1))) :
    Icc (mark i - 0.4) (mark (i+2) - 0.5) ∈ 𝓝 t := /-impl-/ by
  rw [show i + 2 = i + 1 + 1 from (add_assoc i 1 1).symm, markNext]
  exact Icc_mem_nhds (by price [ht.1]) (by price [ht.2, one_le_Δ])

private lemma time_cover (t : ℝ) :
    t ∈ Icc (mark ⌊t/Δ⌋) (mark (⌊t/Δ⌋+1)) := /-impl-/ by
  have h := Int.floor_eq_iff.mp (show ⌊t/Δ⌋ = _ from rfl)
  exact ⟨(le_div_iff₀ Δ_pos).mp h.1, by
    simpa [mark] using ((div_lt_iff₀ Δ_pos).mp h.2).le⟩

private lemma floorMove (t : ℝ) (i : ℤ) :
    ⌊(t+mark i)/Δ⌋ = ⌊t/Δ⌋ + i := /-impl-/ by
  rw [add_div, mark, mul_div_cancel_right₀ _ Δ_pos.ne', Int.floor_add_intCast]

theorem scaleZ_germ (M : ℤ → ℝ) {i : ℤ} {t : ℝ} (ht : t ∈ Icc (mark i) (mark (i+1))) :
    scaleZ M =ᶠ[𝓝 t] fun s => M i * deriv scaleNegStep (s - mark i) := /-impl-/ by
  filter_upwards [around ht] with s hs using (scale_window hs).1 M

theorem scaleZ_shift (M : ℤ → ℝ) (i : ℤ) (t : ℝ) :
    scaleZ (M <| · + i) t = scaleZ M (t + mark i) := /-impl-/ by
  simp [scaleZ, floorMove]

private lemma step_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv scaleNegStep) := /-impl-/
  ContDiff.deriv' (by simpa using scaleNegStep_smooth)

theorem scaleZ_smooth (M : ℤ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaleZ M) := /-impl-/ by
  rw [contDiff_iff_contDiffAt]
  intro t
  apply ContDiffAt.congr_of_eventuallyEq _ (scaleZ_germ M (time_cover t))
  exact (contDiff_const.mul (step_smooth.comp (contDiff_id.sub contDiff_const))).contDiffAt

theorem scaleZ_add (M N : ℤ → ℝ) : scaleZ (M+N) = scaleZ M + scaleZ N := /-impl-/ by
  ext; simp [scaleZ, add_mul]

theorem scaleZ_smul (r : ℝ) (M : ℤ → ℝ) : scaleZ (r • M) = r • scaleZ M := /-impl-/ by
  ext; simp [scaleZ, mul_assoc]

theorem scaleZ_zero : scaleZ 0 = 0 := /-impl-/ by
  ext; simp [scaleZ]

theorem scaleZ_integral (M : ℤ → ℝ) (i : ℤ) {a b : ℝ}
    (ha : a ∈ Icc (mark i - 0.4) (mark (i+1) - 0.5))
    (hb : b ∈ Icc (mark (i+1) - 0.4) (mark (i+2) - 0.5)) :
    (∫ t in a..b, scaleZ M t) = -M i := /-impl-/ by
  rcases ha with ⟨ha, ha'⟩
  rcases hb with ⟨hb', hb⟩
  have hab : a ≤ b := by price
  have h (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun r => M i * scaleNegStep (r - mark i)) (scaleZ M t) t := by
    rw [uIcc_of_le hab] at ht
    rw [(scale_window ⟨ha.trans ht.1, ht.2.trans hb⟩).1]
    exact ((stepDer _).comp_sub_const t (mark i)).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((scaleZ_smooth M).continuous.intervalIntegrable a b)]
  rw [markNext] at ha' hb'
  rw [scaleNegStep_right (by price : Δ - 0.4 ≤ b - mark i),
    scaleNegStep_left (by price : a - mark i ≤ Δ - 0.5)]
  simp

private lemma bias_germ (c : ℝ) {i : ℤ} {t : ℝ}
    (ht : t ∈ Icc (mark i) (mark (i+1))) :
    scaleBias c =ᶠ[𝓝 t] fun s => c * (i - scaleNegStep (s - mark i)) := /-impl-/ by
  filter_upwards [around ht] with s hs using (scale_window hs).2 c

theorem scaleBias_shift (c : ℝ) (i : ℤ) (t : ℝ) :
    scaleBias c (t + mark i) = scaleBias c t + c * i := /-impl-/ by
  simp only [scaleBias, floorMove, Int.cast_add, mark_add, add_sub_add_right_eq_sub]
  ring

theorem scaleBias_smooth (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaleBias c) := /-impl-/ by
  rw [contDiff_iff_contDiffAt]
  intro t
  apply ContDiffAt.congr_of_eventuallyEq _ (bias_germ c (time_cover t))
  exact (contDiff_const.mul (contDiff_const.sub
    (scaleNegStep_smooth.comp (contDiff_id.sub contDiff_const)))).contDiffAt

theorem scaleBias_deriv (c t : ℝ) : deriv (scaleBias c) t = -scaleZ (fun _ => c) t := /-impl-/ by
  rw [(bias_germ c (time_cover t)).deriv_eq]
  rw [(((stepDer _).comp_sub_const t _).const_sub _ |>.const_mul c).deriv]
  simp [scaleZ]

theorem scaleBias_grad (c : ℝ) (x : X 4) :
    grad4 (fun y => scaleBias c (y 0)) x =
      X.cons (-scaleZ (fun _ => c) (x 0)) 0 := /-impl-/ by
  rw [← scaleBias_deriv]
  exact scaleTime_grad (((scaleBias_smooth c).differentiable (by simp) _).hasDerivAt)

/-! ## As auxiliary field; symbol estimate -/

omit [Epoch] in
private def beat : Aux ℝ := Raw.aux (X.cons 1 0) 0 0 0

private lemma aux_eq (M : ℤ → ℝ) : scaleAux M = fun x => scaleZ M (x 0) • beat := /-impl-/ by
  funext x i
  cases i <;> simp only [scaleAux, Raw.aux, Pi.zero_apply, beat, Pi.smul_apply, smul_eq_mul, mul_zero]
  rename_i i
  induction i using Fin.cases <;> simp [X.cons]

theorem scaleAux_smooth (M : ℤ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaleAux M) := /-impl-/ by
  rw [aux_eq]
  exact ((scaleZ_smooth M).comp (contDiff_apply ℝ ℝ (0 : Fin 4))).smul contDiff_const

theorem scaleAux_add (M N : ℤ → ℝ) : scaleAux (M+N) = scaleAux M + scaleAux N := /-impl-/ by
  funext x
  simp [aux_eq, scaleZ_add, add_smul]

theorem scaleAux_smul (r : ℝ) (M : ℤ → ℝ) : scaleAux (r • M) = r • scaleAux M := /-impl-/ by
  funext x
  simp [aux_eq, scaleZ_smul, mul_smul]

theorem scaleAux_zero : scaleAux 0 = 0 := /-impl-/ by
  funext x
  simp [aux_eq, scaleZ_zero]

theorem scaleAux_shift (M : ℤ → ℝ) (i : ℤ) :
    scaleAux (M <| · + i) = shift (mark i) (scaleAux M) := /-impl-/ by
  funext x
  simp [aux_eq, scaleZ_shift, shift, X.cons]

/-- Input index affecting time t. -/
@[expose] def hitsScale (t : ℝ) (i : ℤ) : Prop :=
  t ∈ Icc (mark (i+1)-0.5) (mark (i+1)-0.4)

theorem hitsScale.window {t : ℝ} {i : ℤ} (hi : hitsScale t i) :
    t ∈ Icc (mark i) (mark i + Δ) := /-impl-/ by
  rw [hitsScale, markNext] at hi
  constructor <;> price [hi.1, hi.2, one_le_Δ]

theorem hitsScale.before {t : ℝ} {i : ℤ} (hi : hitsScale t i) :
    scaleStamp i ≤ t - 0.25 := /-impl-/ by
  rw [hitsScale, markNext] at hi
  unfold scaleStamp
  price [hi.1]

private lemma z_quiet (M : ℤ → ℝ) {i : ℤ} {t : ℝ}
    (ht : t ∈ Icc (mark i) (mark (i+1))) (hi : ¬ hitsScale t i) :
    scaleZ M =ᶠ[𝓝 t] 0 := /-impl-/ by
  have h : t - mark i ∉ tsupport (deriv scaleNegStep) := by
    intro he
    obtain ⟨ha, hb⟩ := scaleNegStep_act he
    apply hi
    rw [hitsScale, markNext]
    constructor <;> price
  have he := (continuousAt_id.sub continuousAt_const).eventually
    (notMem_tsupport_iff_eventuallyEq.mp h)
  filter_upwards [he, scaleZ_germ M ht] with s hs he
  change deriv scaleNegStep (s - mark i) = 0 at hs
  simp [he, hs]

theorem scaleZ_sym {M : ℋ (ℤ → ℝ)} {t b : ℋ ℝ}
    (h : ∀ i : ℋ ℤ, Ev (hitsScale t i) → K.g.Dom (M i) b) :
    K.g.Sym ⊤ (scaleZ M) t 1 b := /-impl-/ by
  let i : ℋ ℤ := ⌊t / Δ⌋
  have ht : Ev (t ∈ Icc (mark i) (mark (i+1))) := Ev.all (time_cover t)
  by_cases hi : Ev (hitsScale t i)
  · have hs : K.g.Safe (Icc 0 Δ) (t - mark i) := by
      apply Gauge.Safe.of_compact isCompact_Icc
      evt [ht]
      rw [markNext] at ht
      constructor <;> price [ht.1, ht.2]
    have hd : K.g.Drift ⊤ id t 1 1 :=
      Gauge.Drift.of_linear (.id ℝ ℝ) fun _ => by rw [Pi.one_apply, mul_one]; exact .const _
    have hz : K.g.Sym ⊤ (fun s => deriv scaleNegStep (s - mark i)) t 1 1 :=
      (hs.sym (fun _ _ => step_smooth.contDiffAt)).comp (x := t) (f := fun s => s - mark i)
        (hd.sub (.const _)).fits_one
    have hp := (Gauge.Sym.const (h i hi)).mul hz
    simp only [mul_one] at hp
    exact hp.congr (ht.mono fun h => scaleZ_germ _ h)
  refine Gauge.Sym.zero.congr ?_
  evt [ht, Ev.not_iff.mpr hi] with ht hi
  exact z_quiet _ ht hi

/-- Symbol bound for auxiliary input from bounds on coefficients affecting x. -/
theorem scaleAux_sym {M : ℋ (ℤ → ℝ)} {x : ℋ (X 4)} {b : ℋ ℝ}
    (h : ∀ i : ℋ ℤ, Ev (hitsScale (x 0) i) → K.g.Dom (M i) b) :
    K.g.Sym ⊤ (scaleAux M) x 1 b := /-impl-/ by
  have hd : K.g.Drift ⊤ (fun y => y 0) x 1 1 :=
    Gauge.Drift.of_linear (Axes.coord 0) fun _ => by rw [Pi.one_apply, mul_one]; exact .const _
  have hz := (scaleZ_sym h).comp (x := x) (f := fun y => y 0) hd.fits_one
  simp only [aux_eq]
  simpa using hz.smul (Gauge.Sym.const (.const beat))

/-! ## Sensor and channel -/

/-- Sensor patch used at echo i. -/
@[expose] def onSensor (i : ℤ) : Set (X 4) :=
  {x | x - X.cons (mark i) 0 ∈ tsupport ampSensor}

private lemma sensor_add {x : X 4} (hx : x ∈ tsupport ampSensor) (i : ℤ) :
    x + X.cons (mark i) 0 ∈ onSensor i := /-impl-/ by
  simpa [onSensor] using hx

variable [Cur]

theorem scaleCh_sensor : tsupport scaleCh.sensor ⊆ tsupport ampSensor := /-impl-/ by
  exact tsupport_smul_subset_right (fun _ => -scaleFee) _

theorem scaleCh_act_left {x : X 4} (h : x 0 ≤ Δ - 0.5) : scaleCh.act x = 0 := /-impl-/ by
  exact scaleNegStep_left h

theorem scaleCh_act_right {x : X 4} (h : Δ - 0.4 ≤ x 0) : scaleCh.act x = -1 := /-impl-/ by
  exact scaleNegStep_right h

theorem scaleCoeff_eq (g : TenF) (i : ℤ) :
    scaleCoeff g i =
    -scaleFee * ∫ x, ∑ j, ampSensor x j * shift (mark i) g x j := /-impl-/ by
  rw [← integral_const_mul]
  unfold scaleCoeff Channel.read
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [scaleCh, Finset.mul_sum, mul_assoc]

theorem scaleCoeff_congr {g h : TenF} {i : ℤ} (e : EqOn g h (onSensor i)) :
    scaleCoeff g i = scaleCoeff h i := /-impl-/ by
  exact scaleCh.read_congr fun _ hx => e (sensor_add (scaleCh_sensor hx) i)

theorem scaleCoeff_zero : scaleCoeff 0 = 0 := /-impl-/ by
  exact funext fun _ => scaleCh.read_zero

theorem scaleCoeff_smul (r : ℝ) (g : TenF) : scaleCoeff (r • g) = r • scaleCoeff g := /-impl-/ by
  exact funext fun i => scaleCh.read_smul r (shift (mark i) g)

theorem scaleCoeff_shift (g : TenF) (i : ℤ) :
    scaleCoeff (shift (mark i) g) = (scaleCoeff g <| · + i) := /-impl-/ by
  funext j
  unfold scaleCoeff
  congr 1
  funext x
  have he : (X.cons (mark (j+i)) 0 : X 4) =
      X.cons (mark j) 0 + X.cons (mark i) 0 := by
    funext a
    induction a using Fin.cases <;> simp [X.cons]
  simp only [shift, he, add_assoc]

end

/-- Properties of the amp sensor needed here. -/
class ScaleOK [Epoch] : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ampSensor
  compact : HasCompactSupport ampSensor
  interval : ∀ x ∈ tsupport ampSensor, x 0 ∈ Ioo 0 (Δ - 1)

theorem scaleOK : Usually ScaleOK := /-impl-/ by
  generic e =>
    exact ⟨demand% ampSensor_smooth, demand% ampSensor_compact, demand% ampSensor_interval⟩

variable [Epoch] [ScaleOK]

theorem scaleCh_good [Cur] {k : ℕ∞} {W : Set (X 4)} {d : ℝ}
    (hW : tsupport ampSensor ⊆ W) (hd : d ≤ 0.5) :
    scaleCh.GoodScale k W d := /-impl-/ by
  have hs : ContDiff ℝ (⊤ : ℕ∞) scaleCh.sensor :=
    contDiff_const.smul ScaleOK.smooth
  have ha : ContDiff ℝ (⊤ : ℕ∞) scaleCh.act :=
    scaleNegStep_smooth.comp (contDiff_apply ℝ ℝ (0 : Fin 4))
  refine ⟨hs.of_le (WithTop.coe_le_coe.mpr le_top),
    ha.of_le (WithTop.coe_le_coe.mpr le_top), ?_, scaleCh_sensor.trans hW, ?_⟩
  · exact IsCompact.of_isClosed_subset ScaleOK.compact (isClosed_tsupport _) scaleCh_sensor
  · intro x hx y hy
    have hu := (ScaleOK.interval x (scaleCh_sensor hx)).2
    have hl : Δ - 0.5 ≤ y 0 := by
      by_contra! h
      apply notMem_tsupport_iff_eventuallyEq.mpr _ hy
      filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)]
        with z hz using scaleCh_act_left hz.le
    price

private lemma sensor_interval {i : ℤ} {x : X 4} (hx : x ∈ onSensor i) :
    x 0 - mark i ∈ Ioo 0 (Δ - 1) := /-impl-/
  ScaleOK.interval (x - X.cons (mark i) 0) hx

theorem onSensor_window {i : ℤ} {x : X 4} (hx : x ∈ onSensor i) :
    x 0 ∈ Icc (mark i) (mark i + Δ) := /-impl-/ by
  rcases sensor_interval hx with ⟨hu, hl⟩
  constructor <;> price

theorem onSensor_before {i : ℤ} {x : X 4} (hx : x ∈ onSensor i) :
    x 0 ≤ scaleStamp i - 0.25 := /-impl-/ by
  unfold scaleStamp
  price [(sensor_interval hx).2]

-- begin internal

/-- Sensor as its own channel before applying the fee. -/
private def pickup : Channel IdS ℝ := { sensor := ampSensor, act := 0 }

omit [ScaleOK] in
private lemma pickup_eq [Cur] (g : TenF) (i : ℤ) :
    scaleCoeff g i = -scaleFee * pickup.read (shift (mark i) g) :=
  scaleCoeff_eq g i

-- end internal

theorem scaleCoeff_add [Cur] {g h : TenF} {i : ℤ}
    (hg : ContinuousOn g (onSensor i)) (hh : ContinuousOn h (onSensor i)) :
    scaleCoeff (g+h) i = scaleCoeff g i + scaleCoeff h i := /-impl-/ by
  have hread {v : TenF} (hv : ContinuousOn v (onSensor i)) :
      Integrable (pickup.test (shift (mark i) v)) :=
    pickup.integrable_test ScaleOK.smooth.continuous ScaleOK.compact
      (hv.comp (continuous_id.add continuous_const).continuousOn fun _ h => sensor_add h i)
  rw [pickup_eq, pickup_eq, pickup_eq, ← mul_add, ← pickup.read_add (hread hg) (hread hh)]
  rfl

/-- Coefficient bound from field bound on the sensor. -/
theorem scaleCoeff_dom {g : ℋ TenF} {i : ℋ ℤ} {b : ℋ ℝ}
    (h : ∀ x : ℋ (X 4), Ev (x ∈ onSensor i) → K.g.Dom (g x) b) :
    K.g.Dom (scaleCoeff g i) (scaleFee * b) := /-impl-/ by
  simp only [pickup_eq]
  refine (Gauge.Dom.refl.neg).mul ?_
  obtain ⟨c, hc, he⟩ := Gauge.Dom.uniform (x := g) (a := fun _ => b) h
  have hm : K.g.Dom (pickup.mass * c) 1 := by simpa using (Gauge.Dom.const pickup.mass).mul hc
  apply hm.apply
  evt [he]
  rw [mul_assoc]
  exact pickup.norm_read_le ScaleOK.smooth.continuous ScaleOK.compact
    fun x hx => he.2 _ (sensor_add hx i)

theorem scaleCoeff_diff {g h : ℋ TenF} {i : ℋ ℤ} {b : ℋ ℝ}
    (hg : Ev (ContinuousOn g (onSensor i)))
    (hh : Ev (ContinuousOn h (onSensor i)))
    (he : ∀ x : ℋ (X 4), Ev (x ∈ onSensor i) → K.g.Dom (g x - h x) b) :
    K.g.Dom (scaleCoeff g i - scaleCoeff h i) (scaleFee * b) := /-impl-/ by
  refine (scaleCoeff_dom (g := g-h) he).congr ?_
  evt [hg, hh]
  have he' := scaleCoeff_add (hg.sub hh) hh
  rw [sub_add_cancel] at he'
  exact (sub_eq_of_eq_add he').symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
