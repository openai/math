module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.RayLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Bounds for the transported observables

This file completes our geometry and symbol bounds for the front.
We show the transported observables `J`, `Y`, `Z` satisfy the scalar
criterion of `Optic.RayLaw`. Hence the sign-diagonal symbols have
all our required properties (the `LensAPI` contract).

In the spirit of ADS. Here we specifically need to
keep track of the germ of the map sending a current phase point to
its seed. This takes the end time, position and momentum as variables
and is taken on a tube in *seed* coordinates. To identify a safe
intermediate position near a marked return, we use forward
stability. To control the germ, we work backwards: the short leg
may only give a one-sided germ; it ends near a marked return
where we have high order control of the remaining map back to
launch. The momentum variable is normalized to an annulus.

At an exact return the vanishing observable has a tighter
bound, reflecting that only its offset part remains there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Exposure

set_option autoImplicit false

noncomputable section

section

open Set Filter Ultra Years WGeo
open Cups Lamp
open WGeo.Yard (time)
open WGeo.Ray (FlowTheory height EarlyMark Args Space frame)
open scoped Topology ContDiff FastInstances FastInstances.Normed

open scoped RealArith Ultra.Auction

lemma kfact [Request] [Design] [Moment] [Tempo] [Bright] :
    0 < (K.factorial : ℝ) ∧ (K.factorial : ℝ) ≤ height :=
  Toll.factorial K (Nat.le_add_right ..)

variable [Request] [Design]

/-! ## The seed map -/

section
variable [Moment] [Tempo]

/-- Range of the estimates in the criterion. -/
structure Good (w : Desk) : Prop where
  lit : Lit w.1.1
  q : rad w.1.2 ∈ Icc (1/2) 2
  belt : Belt w.2

variable [Bright]

lemma Good.ne {w} (h : Good w) : w.2 ≠ 0 :=
  rad_pos_iff.mp <| by toll [h.belt.1]

lemma Good.eventually {w} (h : Good w) : ∀ᶠ v : Desk in 𝓝 w, v.2 ≠ 0 :=
  continuous_snd.continuousAt.eventually_ne h.ne

def slot (s : ℝ) (w : Desk) : Args := (w.1.1, s, w.1.2, w.2)

lemma Good.slot {w} (h : Good w) (s : ℝ) (hs : |s| ≤ height) :
    Stamp K (slot s) w height := by
  have hw : Stamp K (fun y => y) w height := by
    have ht : |w.1.1| ≤ height := by
      rw [abs_le]
      constructor
      · rarith [h.lit.1, Bright.big]
      · apply le_of_mul_le_mul_left _ Bright.slow.1
        rarith [h.lit.2, Bright.period, Bright.count]
    apply (Stamp.self w).mono
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
    toll [ht, h.q.2, h.belt.2]
  have hv := hw.fst
  exact (hv.fst.prod ((Stamp.const s).prod (hv.snd.prod hw.snd))).mono (by
    rw [Real.norm_eq_abs]
    toll [hs])

end

section
variable [Scene] [Pace] [Yard] [UIdx]

def visit (s : ℝ) (w : Desk) := jointTrip (slot s w)
/-- Ambient seed map. -/
abbrev stem := visit 0

def loc (w : Desk) := Ray.unit w.1.2

structure Center (a : Bool) (w : Desk) : Prop extends Good w where
  tube : inTube a w.1.1 (loc w) w.2

abbrev light := extend energy
def angle (w : Desk) := aim w.1.1 (loc w) w.2

variable [FlowTheory] [Sunny] [Bright] {w : Desk}

lemma Good.cont (h : Good w) : ContinuousAt stem w :=
  (Sunny.good.cd_joint .pos w.1.1 0 (x := (w.1.2, w.2))
    ⟨rad_pos_iff.mp (by dsimp; toll [h.q.1]), h.ne⟩).continuousAt.comp (f := Exposure.slot 0)
      (h.slot 0 (by rw [abs_zero]; toll [])).cd.continuousAt

namespace Center

variable {a : Bool} (h : Center a w)
include h

/-- Light comparable to one for a normalized phase in the tube. -/
lemma range : light w ∈ Icc (height ^ 4)⁻¹ (height ^ 4) := by
  have hn := aim_unit w.1.1 (loc w) h.toGood.ne
  have hp : 0 < energy w.1.1 (loc w) w.2 := energy_pos _ _ h.toGood.ne
  have hh := (near_energy h.lit h.tube.near hn).1
  have he := without_expected_type congrArg rad (seed_self w.1.1 (loc w) h.toGood.ne).2
  rw [rad_smul, abs_of_pos hp] at he
  change energy w.1.1 (loc w) w.2 ∈ _
  exact ⟨by toll [he, hh, h.belt.1, hp], by toll [he, hh, h.belt.2, hp]⟩

variable {j : ℤ}

lemma near (hj : EarlyMark j) :
    rad ((visit (time j) w).1 - (turn 0 j (pole a)).1) ≤ (bill 4)⁻¹ := by
  have hn := aim_unit w.1.1 (loc w) h.toGood.ne
  change rad ((trip w.1.1 (time j) (loc w, w.2)).1.1 - _) ≤ _
  rw [(seed_trip w.1.1 (time j) (loc w) h.toGood.ne).1]
  refine (near_pass hj h.tube.near hn).1.trans ?_
  have h' := h.tube.near
  unfold Near at h'
  toll [h']

lemma leg (hj : EarlyMark j) (hd : |time j - w.1.1| ≤ 4) :
    PW 2 K (side w.1.2) (visit (time j)) w (bill 2) := by
  have hs := h.toGood.slot (time j) (by
    rw [abs_of_nonneg (early_nonneg hj)]
    exact le_of_mul_le_mul_left (hj.2.trans Bright.count) Bright.slow.1)
  have hw := ((vertex_pole a).turn 0 j).away (visit (time j) w).1
  have hb : (bill 4)⁻¹ ≤ 1/2 := by toll []
  have he : 1/4 ≤ |reQ (visit (time j) w).1| := by rarith [hb, hw, h.near hj]
  obtain ⟨hc, F, hF, hf⟩ := short_fill (slot (time j) w) hd
    ⟨le_trans (by norm_num) h.q.1, h.q.2.trans (by norm_num)⟩
    ⟨le_trans (by toll []) h.belt.1, h.belt.2.trans (by toll [])⟩ he
  refine ⟨hc.comp w (hs.cd.of_le (WithTop.coe_le_coe.mpr le_top)), _,
    ((hF.lower (Nat.le_add_right ..)).comp hs).mono (by toll [kfact]),
    hf.self_of_nhds ?_, ?_⟩
  · exact fun e => e.ge
  · filter_upwards [(hs.cd.continuousAt.eventually hf).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hv hv'
    exact hv hv'

lemma seed_pw : PW 2 K (side w.1.2) stem w (bill 6) := by
  obtain ⟨j, hj, hj'⟩ := h.lit.step
  have hd : |time j - w.1.1| ≤ 4 := (abs_sub_comm ..).le.trans (hj'.trans (by norm_num))
  have e : 9/10 * rad w.2 ≤ rad (visit (time j) w).2 ∧
      rad (visit (time j) w).2 ≤ 11/10 * rad w.2 :=
    short_ratio hd (z := (loc w, w.2)) h.toGood.ne
  have hg := long_return hj early_zero (visit (time j) w) ((vertex_pole a).turn 0 j)
    ((norm_le_rad _).trans (h.near hj))
    ⟨by toll [e, h.belt.1], by toll [e, h.belt.2]⟩
  rw [time_zero] at hg
  refine (((h.leg hj hd).comp hg).mono (by toll [kfact])).congr ?_
  exact h.toGood.eventually.mono fun v hv =>
    (Sunny.good.liftFlow_comp .pos v.1.1 (time j) 0 (x := (v.1.2, v.2)) hv).symm

lemma polar [IrisBudget] :
    PW 2 K (side w.1.2) (fun v => (light v, angle v, Real.sqrt (light v))) w (bill 7) :=
  (h.seed_pw.snd.comp (polar_stamp _ ⟨le_trans (by toll []) h.range.1,
    h.range.2.trans (by toll [])⟩)).mono (by toll [kfact])

end Center

end

/-! ## Cutoffs

Compose each transition profile with its argument at points in
a fixed compact set. The scales for the two transitions in
frequency can be very different; we use a germ argument where
only the higher transition matters.
-/

def lo (u : ℝ) := Ramp.step (32*u - 1)
def hi (u : ℝ) := Ramp.step (2-u/16)
def aperture (x : V 4) := Ramp.step (2 - rad x ^ 2)

class Budget [Moment] : Prop where
  lower (u : ℝ) (hu : u ∈ Icc 0 32) : Stamp K lo u height
  upper (u : ℝ) (hu : u ∈ Icc 0 32) : Stamp K hi u height
  cut (x : V 4) (hx : rad x ≤ 10) : Stamp K aperture x height
  high : m * weHigh true ≤ nu

variable [Scene]

attribute [local price_def] b N alpha nu tau angleRate binRate

lemma ev_budget [Sparse] : Ev Budget := by
  have hl : ContDiff ℝ ∞ lo :=
    Ramp.step_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hu : ContDiff ℝ ∞ hi :=
    Ramp.step_smooth.comp (contDiff_const.sub (contDiff_id.div_const _))
  have hc : ContDiff ℝ ∞ aperture := by
    refine Ramp.step_smooth.comp (contDiff_const.sub ?_)
    simp only [rad_sq, dotProduct]
    fun_prop
  have hh : Ev (m * weHigh true ≤ nu) := by simp [weHigh]; price []
  filter_upwards [compact_stamp (isCompact_Icc (a := 0) (b := 32)) (fun _ _ => hl.contDiffAt),
    compact_stamp (isCompact_Icc (a := 0) (b := 32)) (fun _ _ => hu.contDiffAt),
    compact_stamp (isCompact_rad_le 10) (fun _ _ => hc.contDiffAt), hh] with _ h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

variable [Pace] [Yard]

section
variable [UIdx]

structure Active (hot a : Bool) (p : ℝ) (w : Desk) : Prop extends Center a w where
  pos : 0 < p
  high : p * light w ≤ 32 * weHigh hot

def blank (hot a : Bool) (p : ℝ) (w : Desk) :=
  ∀ᶠ v : Desk in 𝓝 w, base hot a v.1.1 (loc v) (p • v.2) = 0

variable [Sunny] [Bright] [FlowTheory] {w : Desk} {hot a : Bool} {p : ℝ}

lemma Good.split (h : Good w) (hot a : Bool) (hp : 0 < p) :
    blank hot a p w ∨ Active hot a p w := by
  refine or_iff_not_imp_left.mpr fun hb => ?_
  have hc : ContinuousAt (fun v : Desk => radius a v.1.1 (loc v) v.2) w :=
    continuous_rad.continuousAt.comp (h.cont.fst.sub continuousAt_const)
  have hd : ContinuousAt light w :=
    continuous_rad.continuousAt.comp h.cont.snd
  have hf := (not_eventually.mp hb).and_eventually h.eventually
  refine ⟨⟨h, h.ne, le_of_tendsto_of_tendsto_of_frequently hc tendsto_const_nhds ?_⟩, hp,
    le_of_tendsto_of_tendsto_of_frequently (continuousAt_const.mul hd) tendsto_const_nhds ?_⟩
  · apply hf.mono
    rintro v ⟨hv, hv'⟩
    exact (radius_smul a _ _ hv' hp).ge.trans (base_tube hv).2
  · apply hf.mono
    rintro v ⟨hv, hv'⟩
    exact (energy_smul _ _ hv' hp).ge.trans
      (band_support (right_ne_zero_of_mul hv)).2.le

namespace Active

variable [Budget] (h : Active hot a p w)
include h

lemma iris_pw : PW 2 K (side w.1.2) (printAt (iris a) p) w (nu ^ 200000) := by
  have hr : rad ((stem w).1 - (pole a).1) ≤ 10*rho := h.tube.2
  have hs := h.toCenter.seed_pw.fst.sub (Stamp.const (pole a).1).pw
  refine (((hs.scale nu).comp (Budget.cut _ ?_)).mono ?_).congr ?_
  · rw [rad_smul, abs_of_pos nu_pos]
    toll [hr]
  · rw [abs_of_pos nu_pos]
    have hn : ‖(pole a).1‖ ≤ 1 := (norm_le_rad _).trans (sph (pole a)).le
    toll [kfact, hn]
  · refine h.toGood.eventually.mono fun v hv => ?_
    change iris _ _ _ _ = aperture (nu • ((stem v).1 - (pole a).1))
    rw [aperture, rad_smul, abs_of_pos nu_pos, iris_smul _ _ _ hv h.pos, iris, ite_eq_right hv,
      rho, div_inv_eq_mul, mul_comm nu]
    rfl

variable [IrisBudget]

omit [Budget] in
lemma transition (f : ℝ → ℝ) (hf : ∀ u ∈ Icc 0 32, Stamp K f u height)
    {b : ℝ} (hb : 0 < b) (hm : p * light w ≤ 32 * b) :
    PW 2 K (side w.1.2) (fun v => f (p * light v / b)) w (bill 8) := by
  have hp := h.pos
  have hr := h.toCenter.range.1
  refine (((h.toCenter.polar.fst.scale (p/b)).comp
    (hf ((p/b) * light w) ⟨by toll [hp, hb, hr], by toll [hp, hb, hr, hm]⟩)).mono ?_).congr ?_
  · rw [abs_of_pos (div_pos hp hb)]
    toll [hp, hb, hr, hm, kfact]
  · exact Eventually.of_forall fun v => by dsimp only; rw [smul_eq_mul, div_mul_eq_mul_div]

lemma lower_pw :
    PW 2 K (side w.1.2) (fun v => lo (p * light v / weLow hot)) w (bill 8) := by
  by_cases hm : p * light w ≤ 32 * weLow hot
  · exact h.transition _ Budget.lower (weLow_pos hot) hm
  have hc : ContinuousAt (fun v => p * light v) w :=
    continuousAt_const.mul h.toCenter.polar.fst.cd.continuousAt
  refine ((Stamp.const 1).pw.mono (by rw [norm_one]; toll [])).congr ?_
  filter_upwards [hc.eventually (lt_mem_nhds (not_le.mp hm))] with v hv
  have hb := (lt_div_iff₀ (weLow_pos hot)).mpr hv
  exact Ramp.step_one (by rarith [hb])

lemma base_pw :
    PW 2 K (side w.1.2) (printAt (base hot a) p) w (nu ^ 300000) := by
  have hu := h.transition _ Budget.upper (weHigh_pos hot) h.high
  refine ((h.iris_pw.mul (h.lower_pw.mul hu)).mono (by toll [])).congr ?_
  refine h.toGood.eventually.mono fun v hv => ?_
  change base _ _ _ _ _ = _
  rw [base, energy_smul _ _ hv h.pos]
  rfl

end Active

end

/-! ## Angular tests -/

abbrev Test := Bool → V 3 → ℝ

section

variable [UIdx]

def fee (r : ℝ) : ℝ := N ^ r

structure Paid (r : ℝ) (f : Test) : Prop where
  le : nu ≤ fee r
  stamp (a x) : Stamp K (f a) x ((fee r) ^ 100000)

omit [Pace] [Yard] in
lemma cost_eq (thick : Bool) (r p : ℝ) :
    cost thick r p = fee r ^ 1000000000 * (if thick then p else 1) := by
  rw [fee, ← Real.rpow_mul_natCast N_pos.le, cost, mul_comm _ r]
  norm_num

end

omit [Yard] in
lemma ev_paid {r : ℝ} {f : Hy Test} (hr : Ev (nu ≤ fee r)) (hf : Spice r f) :
    Ev (Bright → Paid r f) := by
  have h : Ev (∀ i : Fin (K+1), ∀ a x, ‖iteratedFDeriv ℝ i (f a) x‖ ≤
      N ^ (r * ((i.val : ℝ)+1))) :=
    eventually_all.mpr fun i => hf.jet i
  filter_upwards [hr, hf.smooth, h] with _ hle hc h' _
  refine ⟨hle, fun a x => ⟨(hc a).contDiffAt, jnorm_le_iff.mpr fun i hi => ?_⟩⟩
  have hh : ‖iteratedFDeriv ℝ i (f a) x‖ ≤ N ^ (r * ((i : ℝ)+1)) :=
    h' ⟨i, by omega⟩ a x
  rw [← Nat.cast_succ, Real.rpow_mul_natCast N_pos.le] at hh
  exact hh.trans (pow_le_pow_right₀ (show 1 ≤ fee r by toll [hle]) (by have := K_eq; omega))

section
variable [UIdx]

def jPiece (hot a : Bool) (f : Test) : Ink := fun t x ξ =>
  base hot a t x ξ * f a (aim t x ξ)
def yPiece (a : Bool) (f : Test) : Ink := fun t x ξ =>
  jPiece true a f t x ξ * Real.sqrt (m * energy t x ξ)

variable [Sunny] [Bright] [IrisBudget] [Budget] [FlowTheory]
  {w : Desk} (hw : Good w) {p r : ℝ} (hp : 0 < p) {f : Test} (hf : Paid r f)
include hw hp hf

lemma jPiece_pw (hot a : Bool) :
    PW 2 K (side w.1.2) (printAt (jPiece hot a f) p) w (fee r ^ 500000) := by
  rcases hw.split hot a hp with h|h
  · refine ((Stamp.const 0).pw.mono (by rw [norm_zero]; toll [hf.le])).congr ?_
    exact h.mono fun v hv => mul_eq_zero_of_left hv _
  · have g := h.toCenter.polar.snd.fst.comp (hf.stamp a _)
    refine ((h.base_pw.mul g).mono (by toll [hf.le, kfact])).congr ?_
    refine hw.eventually.mono fun v hv => ?_
    change jPiece _ _ _ _ _ _ = _
    rw [jPiece, aim_smul _ _ hv hp]
    rfl

lemma j_pw (hot : Bool) :
    PW 2 K (side w.1.2) (printAt (J hot f) p) w (cost false r p / bill 4) := by
  have g := jPiece_pw hw hp hf hot
  rw [cost_eq, ite_eq_right (by decide)]
  refine (((g true).add (g false)).mono (by toll [hf.le])).congr ?_
  exact Eventually.of_forall fun v => Fintype.sum_bool (fun a => printAt (jPiece hot a f) p v)

lemma yPiece_pw (a : Bool) :
    PW 2 K (side w.1.2) (printAt (yPiece a f) p) w (fee r ^ 600000) := by
  rcases hw.split true a hp with h|h
  · refine ((Stamp.const 0).pw.mono (by rw [norm_zero]; toll [hf.le])).congr ?_
    exact h.mono fun v hv => mul_eq_zero_of_left (mul_eq_zero_of_left hv _) _
  · have hb : m*p ≤ nu^2 := by
      toll [Budget.high, h.high, m_pos, hp, h.toCenter.range.1, weHigh_pos true]
    have k := h.toCenter.polar.snd.snd.scale (Real.sqrt (m*p))
    refine (((jPiece_pw hw hp hf true a).mul k).mono ?_).congr ?_
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      toll [hf.le, m_pos, hp, hb]
    · refine hw.eventually.mono fun v hv => ?_
      change yPiece _ _ _ _ _ = _
      rw [yPiece, energy_smul _ _ hv hp, ← mul_assoc m, Real.sqrt_mul (mul_pos m_pos hp).le]
      rfl

lemma y_pw :
    PW 2 K (side w.1.2) (printAt (Y true f) p) w (cost false r p / bill 4) := by
  have g := yPiece_pw hw hp hf
  rw [cost_eq, ite_eq_right (by decide)]
  refine (((g true).add (g false)).mono (by toll [hf.le])).congr ?_
  refine Eventually.of_forall fun v => ?_
  change Y _ _ _ _ _ = _
  rw [Y, J, Fintype.sum_bool, add_mul]
  rfl

end

/-! ## The offset gain -/

def axis (q : S3) : V 3 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap {
  toFun := frame q.1
  map_add' := Ray.frame_add q.1
  map_smul' := Ray.frame_smul q.1
}

section
omit [Request] [Design] [Scene] [Pace] [Yard]

lemma axis_norm (q : S3) : ‖axis q‖ ≤ 2 :=
  (axis q).opNorm_le_bound zero_le_two fun v => calc
    _ ≤ rad (frame q.1 v) := norm_le_rad _
    _ = rad v := Ray.rad_frame q v
    _ ≤ _ := (Toll.charge3 v).2

lemma pole_norm (a : Bool) : ‖(pole a).1‖ ≤ 1 :=
  (norm_le_rad _).trans (sph _).le

lemma fiber {a : Ink} {p t C : ℝ} {x : S3} {ξ : V 3}
    (h : PW 2 K (side x.1) (printAt a p) ((t, x.1), ξ) C) :
    Stamp K (fun v => a t x (p • v)) ξ C := by
  obtain ⟨_, hg, _, he⟩ := h.fill
  have ht : Tendsto (fun v => ((t, x.1), v)) (𝓝 ξ) (𝓝[side x.1] ((t, x.1), ξ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ e => e.ge⟩
  exact hg.right.congr ((ht.eventually he).mono fun v hv => (print_val ..).symm.trans hv)

end

section
variable [UIdx]

abbrev Gap := ℝ → S3 → V 3 → V 4

def render (g : Gap) (p : ℝ) (w : Desk) := g w.1.1 (loc w) (p • w.2)

def weigh (hot a : Bool) (i : Fin 4) (g : Gap) : Ink := fun t x ξ =>
  base hot a t x ξ * g t x ξ i * energy t x ξ

def offset (a : Bool) : Gap := fun t x ξ =>
  (pole a).1 - (start a (aim t x ξ)).1

variable [Sunny] [Bright] [FlowTheory] {a hot : Bool} {w : Desk} {p : ℝ}

lemma Center.offset_pw [IrisBudget] (h : Center a w) (hp : 0 < p) :
    PW 2 K (side w.1.2) (render (offset a) p) w (bill 8 * A) := by
  have hs := (h.polar.snd.fst.post (axis (pole a))).scale (Real.sin (-A))
  refine ((((Stamp.const (pole a).1).pw.scale (1 - Real.cos (-A))).sub hs).mono ?_).congr ?_
  · have hc := Real.abs_cos_sub_cos_le 0 (-A)
    rw [Real.cos_zero, zero_sub, neg_neg, abs_of_pos A_pos] at hc
    have hn : |Real.sin (-A)| ≤ A :=
      Real.abs_sin_le_abs.trans (by rw [abs_neg, abs_of_pos A_pos])
    toll [hc, hn, pole_norm a, axis_norm (pole a)]
  · refine h.toGood.eventually.mono fun v hv => ?_
    let n := aim v.1.1 (loc v) v.2
    change render _ _ _ = _ - _ • frame (pole a).1 n
    rw [render, offset, aim_smul _ _ hv hp, start_arc, arc_val _ (aim_unit _ _ hv),
      sub_smul, one_smul]
    unfold n
    abel

lemma Center.gap_pw [IrisBudget] (h : Center a w) (hp : 0 < p) :
    PW 2 K (side w.1.2) (render (z a) p) w (bill 9) := by
  have hs := h.seed_pw.fst.sub (Stamp.const (pole a).1).pw
  refine ((hs.add (h.offset_pw hp)).mono (by toll [pole_norm a])).congr ?_
  refine h.toGood.eventually.mono fun v hv => ?_
  change render _ _ _ = _ + render _ _ _
  rw [render, render, offset, ← add_sub_assoc, sub_add_cancel, z, seed_smul _ _ hv hp]
  rfl

omit [FlowTheory] in
lemma spot {j : ℤ} (hj : EarlyMark j) (b : Bool) (i : Fin 4) (ξ) :
    Z hot a i (time j) (pole b) ξ = weigh hot a i (offset a) (time j) (pole b) ξ := by
  unfold Z weigh
  by_cases h : base hot a (time j) (pole b) ξ = 0
  · simp only [h, zero_mul]
  have hn := base_tube h
  have e := reaches hj early_zero (vertex_pole b) hn.1
  rw [time_zero] at e
  have hv : Vertex (seed (time j) (pole b) ξ).1 := by
    change Vertex (trip _ 0 _).1
    rw [e]
    exact (vertex_pole b).turn j 0
  obtain ⟨c, hc⟩ : ∃ c, (seed (time j) (pole b) ξ).1 = pole c :=
    hv.elim (fun hh => ⟨false, hh⟩) fun hh => ⟨true, hh⟩
  have eac := hn.near.unique (hc.symm ▸ pole_near c)
  rw [z, offset, hc, eac]

variable [IrisBudget] [Budget]

lemma weigh_pw (hw : Good w) (hp : 0 < p) (i : Fin 4)
    {g : Gap} {C : ℝ} (hC : 0 < C)
    (h : Center a w → PW 2 K (side w.1.2) (render g p) w (bill 9 * C)) :
    PW 2 K (side w.1.2) (printAt (weigh hot a i g) p) w (cost true tau p / bill 4 * C) := by
  rw [cost_eq, ite_eq_left rfl, show fee tau = nu from rfl]
  rcases hw.split hot a hp with hb|ha
  · refine ((Stamp.const 0).pw.mono (by rw [norm_zero]; toll [hp, hC])).congr ?_
    exact hb.mono fun v hv => mul_eq_zero_of_left (mul_eq_zero_of_left hv _) _
  · let P : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hP : ‖P‖ ≤ 1 :=
      P.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact norm_le_pi_norm x i
    have hf := ha.base_pw.mul ((h ha.toCenter).post P)
    have hu := ha.toCenter.polar.fst.scale p
    refine ((hf.mul hu).mono (by rw [abs_of_pos hp]; toll [hP, hp, hC])).congr ?_
    refine hw.eventually.mono fun v hv => ?_
    change weigh _ _ _ _ _ _ _ = _
    rw [weigh, energy_smul _ _ hv hp]
    rfl

lemma z_pw (hw : Good w) (hp : 0 < p) (i : Fin 4) :
    PW 2 K (side w.1.2) (printAt (Z hot a i) p) w (cost true tau p / bill 4) := by
  rw [← mul_one (cost true tau p / bill 4)]
  exact weigh_pw hw hp i zero_lt_one fun h => (h.gap_pw hp).mono (mul_one _).ge

lemma z_gain (i : Fin 4) (hp : 0 < p)
    (j : ℤ) (hj : EarlyMark j) (ht : Lit (time j)) (b : Bool) (ξ) (hξ : Belt ξ) :
    Stamp K (fun v => Z hot a i (time j) (pole b) (p • v)) ξ (cost true tau p / bill 4 * A) := by
  have hw : Good ((time j, (pole b).1), ξ) := ⟨ht, by norm_num [sph], hξ⟩
  rw [show Z hot a i (time j) (pole b) = weigh hot a i (offset a) (time j) (pole b) from
    funext (spot hj b i)]
  exact fiber <| weigh_pw hw hp i A_pos fun h => (h.offset_pw hp).mono (by toll [])

end

/-! ## Support and transport -/

section
variable [UIdx] [Sunny] [FlowTheory] {t : ℝ} {ξ : V 3} {x : S3} {hot : Bool}

lemma dark [Bright] (ht : Lit t) (h : rad ξ ∉ track hot 1000 t) (x : S3) (a : Bool) :
    base hot a t x ξ = 0 := by
  refine not_ne_iff.mp fun ha => h ?_
  have hb := band_support (right_ne_zero_of_mul ha)
  have he := tube_energy ht (base_tube ha)
  rw [← neg_mul] at he
  exact ⟨by toll [hb, he, weLow_pos hot], by
    toll [hb, he, weLow_pos hot, weHigh_pos hot, Real.exp_pos (-sigma*t)]⟩

lemma parallel (t u : ℝ) (x : S3) (hξ : ξ ≠ 0) :
    let y := trip t u (x, ξ)
    seed u y.1 y.2 = seed t x ξ ∧
    ∀ hot a, base hot a u y.1 y.2 = base hot a t x ξ := by
  intro y
  have hy : y.2 ≠ 0 := trip_ne t u (p := (x, ξ)) hξ
  have e : seed u y.1 y.2 = seed t x ξ := trip_comp t u 0 (p := (x, ξ)) hξ
  refine ⟨e, fun _ _ => ?_⟩
  simp only [base, iris, ite_eq_right hξ, ite_eq_right hy, radius, energy, e]

variable [Bright] [IrisBudget] [Budget] {r : ℝ} {f : Test}

lemma j_fluid (hf : Paid r f) : Fluid hot false r (J hot f) where
  transport t u x _ hξ := by
    obtain ⟨hs, hb⟩ := parallel t u x hξ
    simp only [J, aim, hb, hs]
  support _ ht x _ ha := by
    refine not_not.mp fun h => ha ?_
    simp [J, dark ht h x]
  regular _ hp _ ht hq hξ := j_pw ⟨ht, hq, hξ⟩ hp hf hot
  gain h := by cases h

lemma y_fluid (hf : Paid r f) : Fluid true false r (Y true f) where
  transport t u x _ hξ := by
    obtain ⟨hs, hb⟩ := parallel t u x hξ
    simp only [Y, J, aim, energy, hb, hs]
  support _ ht x _ ha := by
    refine not_not.mp fun h => ha ?_
    simp [Y, J, dark ht h x]
  regular _ hp _ ht hq hξ := y_pw ⟨ht, hq, hξ⟩ hp hf
  gain h := by cases h

lemma z_fluid {a : Bool} {i : Fin 4} : Fluid hot true tau (Z hot a i) where
  transport t u x _ hξ := by
    obtain ⟨hs, hb⟩ := parallel t u x hξ
    simp only [Z, z, aim, energy, hb, hs]
  support _ ht x _ ha := by
    refine not_not.mp fun h => ha ?_
    simp [Z, dark ht h x]
  regular _ hp _ ht hq hξ := z_pw ⟨ht, hq, hξ⟩ hp i
  gain _ _ hp := z_gain i hp

end

/-! ## Assembly -/

public theorem makeLens [Sparse] [PaceOK] [YardOK] [YardOptics]
    [FlowTheory] [Ray.ShortTheory] [Ray.CrossTheory] : LensAPI where
  j hot _ hf := lens <| by
    have hr : Ev (nu ≤ fee angleRate) := by unfold fee; price []
    filter_upwards [ev_bright, ev_sunny, ev_budget, ev_irisBudget, ev_paid hr hf] with _ hb hs _ _ h
    exact ⟨hb, hs, j_fluid (h hb)⟩
  y _ hf := lens <| by
    have hr : Ev (nu ≤ fee binRate) := by unfold fee; price []
    filter_upwards [ev_bright, ev_sunny, ev_budget, ev_irisBudget, ev_paid hr hf] with _ hb hs _ _ h
    exact ⟨hb, hs, y_fluid (h hb)⟩
  z _ _ _ := lens <| by
    filter_upwards [ev_bright, ev_sunny, ev_budget, ev_irisBudget] with _ hb hs _ _
    exact ⟨hb, hs, z_fluid⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Optic.Exposure.makeLens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Exposure
