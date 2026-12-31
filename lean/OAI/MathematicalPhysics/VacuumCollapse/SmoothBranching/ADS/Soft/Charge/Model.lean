module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsLightSpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBalanced

/-!
# Free models

Compare the launches with their free signals, once curvature is
identified up to small error. For knob responses the curvature
accuracy follows immediately from light accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

open Geo Years Launch Align Ultra ADS.Wave CEFE.Wave Wave.WStable KV
set_option linter.unusedSectionVars false
open scoped InnerProductSpace FastInstances.Euclidean Launch.Price

section
variable {b : Budget} {x y : Hy ℝ}

lemma nil_congr (h : x ≺[b] 1) (e : Ev (x = y)) : y ≺[b] 1 := by aprice [h, e]

lemma nil_add (h : x ≺[b] 1) (g : y ≺[b] 1) : x + y ≺[b] 1 := by aprice [h, g]

lemma nil_scale (h : x ≺[b] 1) : 2/3 * x ≺[b] 1 := by aprice [h]

end
variable [Request] [Design] [Scene] [Sparse]

/-- Small, physical-frequency signal. -/
structure Note (x : [UIdx] → Tune) : Prop where
  cut : Ev (Tune.cut low x = x)
  small : Ev (‖x‖ ≤ low)
  real : Ev (Tune.real x)

abbrev StageWave := ESU → Phase

abbrev energy [UIdx] (v : StageWave) := northL2 r0 (fOf v)

structure Model (v : Hy StageWave) (x : [UIdx] → Tune) : Prop where
  note : Note x
  rough : Rough v
  error : northL2 r0 (fOf v - eyeMix x) ≺[bh] 1

section
variable {v w y : Hy StageWave} {x : [UIdx] → Tune}

lemma north_cost {E : Type} [NormedAddCommGroup E] {b : Budget}
    {f : Hy (ESU → E)} {A : Hy ℝ} (hp : ∀ p : Hy ESU, On p → ‖f p‖ ≲[b] A) :
    northL2 r0 f ≲[b] A := by
  obtain ⟨D, d, hp, k⟩ := b.uniform (fun p => p ∈ slice r0) (fun p => ‖f p‖) (fun _ => A) hp
  let C := northL2 0 (fun _ => (1:ℝ))
  have e : Ev (0 ≤ northL2 r0 f ∧ northL2 r0 f ≤ D * |A| * C) := by
    filter_upwards [hp, k] with i j l
    exact ⟨north_nonneg, north_bound (by positivity) (fun p hp => (le_abs_self _).trans (l p hp))⟩
  aprice [d, e]

lemma linear_est {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : E → F} (hl : IsLinearMap ℝ l) {z : Hy E} {A : Hy ℝ} {b : Budget}
    (hz : ‖z‖ ≲[b] A) : ‖l z‖ ≲[b] A := by
  let L := LinearMap.toContinuousLinearMap hl.mk'
  have e : Ev (‖l z‖ ≤ ‖L‖ * ‖z‖) := .of_forall (L.le_opNorm _)
  aprice [e, hz]

lemma Rough.conn (hv : Rough v) : northL2 r0 (aOf v) ≲ M ^ (-0.11 : ℝ) := by
  have k : northL2 r0 (aOf v) ≲[b1] M ^ (-0.1 : ℝ) :=
    north_cost (fun _ hp => linear_est alin (hv.bound hp))
  price [k]

lemma Rough.err (hv : Rough v) : northL2 r0 (errA v) ≲ M ^ (0.29 : ℝ) ∧
    northL2 r0 (errB v) ≲ M ^ (0.29 : ℝ) := by
  have a : northL2 r0 (errA v) ≲[b1] M ^ (0.3 : ℝ) :=
    north_cost (fun _ hp => linear_est (LinearMap.fst ..).isLinear (hv.error hp))
  have b : northL2 r0 (errB v) ≲[b1] M ^ (0.3 : ℝ) :=
    north_cost (fun _ hp => linear_est (LinearMap.snd ..).isLinear (hv.error hp))
  price [a, b]

structure Shadow (v w : Hy StageWave) : Prop where
  rough : Rough v
  plain : Ev (Plain {r0} w)
  price : energy w ≲ h ^ (-0.1 : ℝ)
  error : energy (v-w) ≺[bh] 1

variable [SecMetric] [Compass]

lemma Note.cost (hx : Note x) (p : Hy ESU) : ‖eyeMix x p‖ ≲ h ^ (-0.1 : ℝ) := by
  obtain ⟨C, c⟩ := Compass.eye_price
  have e : Ev (‖eyeMix x p‖ ≤ d ^ (-C)) := by
    filter_upwards [hx.cut, hx.small, c] with i a b g
    exact g _ a b [] (by decide) _
  price [e]

lemma Model.shadow (hv : Model v x) : ∃ w : Hy StageWave, Ev (Plays x w) ∧ Shadow v w := by
  obtain ⟨w, k⟩ := ev_exists.mp (show Ev (∃ w, Plays x w) from .of_forall (play x))
  refine ⟨w, k, hv.rough, k.mono (fun h => h.slice _), ?_, ?_⟩
  · refine Budget.bound_base.mp (north_cost (fun p hp => ?_))
    have e : Ev (‖fOf w p‖ = ‖eyeMix x p‖) :=
      (k.and hp).mono fun h => by rw [fOf, h.1.field _ h.2.2]
    price [e, hv.note.cost p]
  · have e : Ev (energy (v-w) = northL2 r0 (fOf v - eyeMix x)) := by
      filter_upwards [k] with i j
      refine north_congr fun p hp => ?_
      rw [Pi.sub_apply, ← j.field _ hp.2]
      rfl
    price [e, hv.error]

lemma Shadow.amount (a : Shadow v w) : energy v ≲ h ^ (-0.1 : ℝ) := by
  have e : Ev (0 ≤ energy v ∧ energy v ≤ energy (v-w) + energy w) := by
    filter_upwards [a.rough.paper, a.plain] with i h k
    refine ⟨north_nonneg, ?_⟩
    have hv := regF h.reg
    have hw := regF (legReg k.1)
    have j := north_add (hv.sub hw).cont hw.cont
    rw [sub_add_cancel] at j
    exact j
  price [e, a.error, a.price]

variable [GeoExterior] [GeoCart] [PairingAPI] [EulerLagrangeAPI] [TractorAPI]
variable {z : Hy ChargeVec}

lemma negligible {a b d err f g i j z : Hy ℝ} (C : ℝ)
    (ha : a ≲ h ^ (-0.1 : ℝ)) (hb : b ≲ h ^ (-0.1 : ℝ))
    (hd : d ≲ M ^ (-0.11 : ℝ))
    (hf : f ≲ M ^ (0.29 : ℝ)) (hg : g ≲ M ^ (0.29 : ℝ))
    (hi : i ≺[bh] 1) (hj : j ≺[bh] 1) (hz : z ≲[bh] 1)
    (e : Ev (|err| ≤ C * z * ((a+f)*i + d*g + (j+f)*b))) :
    err ≺[bh] 1 := by
  price [e, hz, ha, hb, hd, hf, hg, hi, hj]

lemma Shadow.test {v' w' : Hy StageWave} (a : Shadow v v') (b : Shadow w w') (hz : ‖z‖ ≲[bh] 1) :
    beta r0 z v w - beta r0 z v' w' ≺[bh] 1 := by
  obtain ⟨C, c, h⟩ := beta_compare
  refine negligible C b.amount a.price b.rough.conn b.rough.err.1 a.rough.err.2
    a.error b.error hz ?_
  filter_upwards [a.rough.paper, b.rough.paper, a.plain, b.plain] with i hv hw hv' hw'
  exact h hv hw hv' hw' _

lemma test_size {v' w' : Hy StageWave} (a : Shadow v v') (b : Shadow w w') (hz : ‖z‖ ≲ 1) :
    beta r0 z v w ≲ h ^ (-0.2 : ℝ) := by
  obtain ⟨C, c, k⟩ := beta_bound
  have e : Ev (|beta r0 z v w| ≤ C * ‖z‖ * ((energy w + northL2 r0 (errA w)) * energy v +
      northL2 r0 (aOf w) * northL2 r0 (errB v))) := by
    filter_upwards [a.rough.paper, b.rough.paper] with i l m
    exact k l m _
  price [e, hz, a.amount, b.amount, b.rough.conn, b.rough.err.1, a.rough.err.2]

/-! ## Response models -/

variable [Dial] [Beacons] [Motives] [BeaconsOK] [LightSpot] [LightLift]

lemma weight_note {r : Hy Axle} (hr : Ev (‖r‖ ≤ 1)) : Note (aimMode r) where
  cut := BeaconsOK.low.mono fun h => h _
  real := BeaconsOK.real.mono fun h => h _
  small := by
    have e : Ev (cost ^ 2 ≤ low) := by
      unfold cost low
      price []
    filter_upwards [e, BeaconsOK.price, hr] with i a b c
    exact (aimMode.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) c).trans
      (b.trans a))

variable {r : Hy Axle}

lemma light_error (hr : Ev (‖r‖ ≤ 1)) :
    northL2 r0 (fOf (linLight r) - eyeMix (aimMode r)) ≺[bh] 1 := by
  have e : Ev (northL2 r0 (fOf (linLight r) - eyeMix (aimMode r)) ^ 2 ≤
      r0 ^ (0.4 : ℝ) * ‖r‖ ^ 2) :=
    LightSpot.close.mono fun h => by rw [north_sq]; exact h _
  price [e, hr]

lemma eye_cont [UIdx] (x : Tune) : ContinuousOn (eyeMix x) (slice r0) := by
  obtain ⟨v, h⟩ := play x
  exact (regF (legReg (h.slice r0).1)).cont.congr (fun p hp => (h.field p hp.2).symm)

variable [Arenas] [Fleet] [Decks] [Voyage]
variable [LightBase] [ArenaAPI] [DeckBase] [DeckPrice] [Atlas] [Theory] [Quantitative]
  [Canvas.EmptyAPI] [DeckEnd] [WC.LightWall] [WC.LightEuler]
variable {q : Hy Control}

lemma light_reg : Ev (Reg {r0} (linLight r)) :=
  LightLift.smooth.mono fun h _ hp => (h _ _ (light_mem hp)).self_of_nhds

lemma Entry.wt (a : Entry q) : Ev (‖weight q‖ ≤ 1) := a.knob.mono fun h => weight_le h

lemma Entry.model (a : Entry q) : Model (response q) (aimMode (weight q)) where
  note := weight_note a.wt
  rough := a.rough
  error := by
    have k : northL2 r0 (fOf (response q) - fOf (linLight (weight q))) ≲[b1] M ^ (0.1 : ℝ) :=
      north_cost (fun p hp => by
        simp only [Pi.sub_apply, fOf, ← Flin.map_sub]
        exact linear_est Flin (a.response_close hp))
    let G : [UIdx] → ESU → Two LorAlg := eyeMix (aimMode (weight q))
    have e : Ev (|northL2 r0 (fOf (response q) - G)| ≤
        northL2 r0 (fOf (response q) - fOf (linLight (weight q))) +
        northL2 r0 (fOf (linLight (weight q)) - G)) := by
      filter_upwards [a.rough.paper, light_reg (r := weight q)] with i h l
      rw [abs_of_nonneg north_nonneg]
      have c := north_add ((regF h.reg).sub (regF l)).cont
        ((regF l).cont.sub (eye_cont (aimMode (weight q))))
      rw [sub_add_sub_cancel] at c
      exact c
    unfold G at e
    price [e, k, light_error a.wt]

/-! ## Free reduction -/

open WGeo

variable [Signal] [Duet] [EdgeAPI]

structure Reading : Prop where
  bg_compact {a : Hy ℝ} {b : Hy (V 3)} (hz : ‖compact a b‖ ≲ 1) :
    bgTest (compact a b) - scale * blue signal a b ≺[bh] 1
  bg_tail {a b : Hy (V 3)} (hz : ‖ChargeVec.boost a b‖ ≲ 1) :
    bgTest (.boost a b) ≺[bh] 1
  raw {q : Hy Control} (e : Entry q) {z : Hy ChargeVec} (hz : ‖z‖ ≲ 1) :
    gapTest q z ≲ h ^ (-0.2 : ℝ)
  response {q : Hy Control} (e : Entry q) {a : Hy ℝ} {b : Hy (V 3)}
      (hz : ‖compact a b‖ ≲ 1) :
    gapTest q (compact a b) - (-2 * scale) *
      (⟪Tune.cardLie a b signal, Tune.J (aimMode (weight q))⟫_ℂ).re ≺[bh] 1

lemma bg_read (s : Shadow erased v) (hz : ‖z‖ ≲ 1) :
    bgTest z - value r0 z v ≺[bh] 1 := by
  have hz' : ‖z‖ ≲[bh] 1 := by price [hz]
  have t := bg_test hz'
  unfold value at *
  refine nil_congr (nil_add t (nil_scale (s.test s hz'))) ?_
  exact .of_forall (by intro; ring)

lemma gap_read (a : Entry q) (s : Shadow erased v) (r : Shadow (response q) w)
    (hz : ‖z‖ ≲ 1) :
    gapTest q z - probePair r0 z v w ≺[bh] 1 := by
  have hz' : ‖z‖ ≲[bh] 1 := by price [hz]
  have t := a.gap_test hz'
  unfold probePair at *
  refine nil_congr (nil_add t (nil_scale (nil_add (s.test r hz') (r.test s hz')))) ?_
  exact .of_forall (by intro; ring)

theorem reading (m : Model erased signal) (hi : Ev (Tune.inv signal = signal)) :
    Reading := by
  obtain ⟨v, k, s⟩ := m.shadow
  constructor
  · intro a b hz
    have e : Ev (value r0 (compact a b) v = scale * blue signal a b) := by
      filter_upwards [k, calibration, m.note.real] with i p c x
      exact c.value x p ..
    exact nil_congr (bg_read s hz) (e.mono fun h => by rw [h])
  · intro a b hz
    have e : Ev (value r0 (.boost a b) v = 0) := by
      filter_upwards [k, hi] with i p x
      exact p.boost x ..
    price [e, bg_read s hz]
  · intro q a z hz
    obtain ⟨w, _, r⟩ := a.model.shadow
    have t := a.gap_test (show ‖z‖ ≲[bh] 1 by price [hz])
    unfold probePair at t
    price [test_size s r hz, test_size r s hz, t]
  · intro q l a b hz
    obtain ⟨w, g, r⟩ := l.model.shadow
    have e := gap_read l s r hz

    refine nil_congr e ?_
    filter_upwards [k, g, m.note.real, l.model.note.real, calibration] with i p j r t c
    rw [c.probe r t p j]

/-! ## Passage to the degree block -/

end

open WGeo

variable [Dial] [Beacons] [Arenas] [Fleet] [Decks] [Voyage] [Signal]
variable {q : Hy Control}

namespace Reading
variable (read : Reading)
include read

abbrev home [UIdx] := atLaunch arena.cap

lemma clock :
    home.1 / M - scale * blue signal 1 0 ≺[bh] 1 := by
  simpa [bgTest, home, compact, ChargeVec.pair] using
    read.bg_compact (a := 1) (b := 0) (by price [])

lemma spin {b : Hy (V 3)} (hb : Ev (‖b‖ ≤ 1)) :
    (home.2.1 ⬝ᵥ b) / M - scale * blue signal 0 b ≺[bh] 1 := by
  simpa [bgTest, home, compact, ChargeVec.pair] using
    read.bg_compact (a := 0) (b := b) (by simp only [compact, Prod.norm_def, norm_zero]; price [hb])

variable [BlueGram]

lemma upper :
    Ev (|home.1| ≤ M * (d ^ Wave.Bb) ^ (-0.4 : ℝ) ∧ |home.1| ≤ 1) := by
  have k := BlueGram.blue.mono fun h => h.upper
  unfold Wave.Bb Wave.Vv Wave.p₀ at *
  price [k, read.clock]

omit read in
lemma dir_ok (x : V 3) : ‖dir x‖ ≤ 1 ∧ x ⬝ᵥ dir x = rad x := by
  by_cases hx : x = 0
  · simp [dir, hx]
  refine ⟨(norm_le_rad _).trans_eq (rad_dir hx), ?_⟩
  rw [dir, dotProduct_smul, ← rad_sq, smul_eq_mul, sq, ← mul_assoc, mul_comm (rad x)⁻¹, mul_inv_mul_cancel]

omit read in
lemma gap_real {E R B G M h g : ℝ}
    (p : 0 < M) (k : |G| + g ≤ |B|)
    (a : |E/M - scale * B| ≤ h) (b : |R/M - scale * G| ≤ h)
    (d : 3*h ≤ scale*g) :
    M*h ≤ |E| - R := by
  have e := abs_sub_abs_le_abs_sub (scale*B) (E/M)
  rw [abs_mul, abs_div, abs_of_pos scale_pos, abs_of_pos p, abs_sub_comm] at e
  rw [mul_comm, ← le_div_iff₀ p, sub_div]
  linarith only [e, a, (abs_le.mp b).2, d,
    mul_le_mul_of_nonneg_left (le_abs_self G) scale_pos.le, mul_le_mul_of_nonneg_left k scale_pos.le]

omit read in
lemma le_h {u : Hy ℝ} (k : u ≺[bh] 1) : Ev (|u| ≤ h) := by price [k]

lemma gap : Ev (M * h ≤ |home.1| - rad home.2.1) := by
  have d : Ev (3*h ≤ scale * d ^ (c 160 : ℝ)) := by price [scale_pos]
  filter_upwards [d, BlueGram.blue, le_h read.clock,
    le_h (read.spin (b := dir home.2.1) (.of_forall (dir_ok _).1))] with i a b g j
  rw [(dir_ok _).2] at j
  exact gap_real M_pos (b.gap _ (dir_ok _).1) g j a

omit read in
lemma norm_tail (x : ChargeVec) (r : ℝ)
    (h : ∀ a b, ‖ChargeVec.boost a b‖ ≤ 1 → |x.pair (.boost a b)| ≤ r) :
    ‖x.tail‖ ≤ r := by
  have g (a b) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) := h a b
    (by simp [ChargeVec.boost, Prod.norm_def, ha, hb])
  apply max_le
  · have k := g (dir x.2.2.1) 0 (dir_ok _).1 (by simp)
    simp [ChargeVec.boost, ChargeVec.pair, (dir_ok _).2, abs_of_nonneg (rad_nonneg _)] at k
    exact (norm_le_rad _).trans k
  · have k := g 0 (dir x.2.2.2) (by simp) (dir_ok _).1
    simp [ChargeVec.boost, ChargeVec.pair, (dir_ok _).2, abs_of_nonneg (rad_nonneg _)] at k
    exact (norm_le_rad _).trans k

omit read in
lemma norm_core (x : ℝ × V 3) (r : ℝ)
    (h : ∀ a b, ‖compact a b‖ ≤ 1 → |x.1 * a + x.2 ⬝ᵥ b| ≤ r) :
    ‖x‖ ≤ r := by
  apply max_le
  · simpa using h 1 0 (by simp [compact, Prod.norm_def])
  · have k := h 0 (dir x.2) (by simp [compact, Prod.norm_def, (dir_ok _).1])
    rw [mul_zero, zero_add, (dir_ok _).2, abs_of_nonneg (rad_nonneg _)] at k
    exact (norm_le_rad _).trans k

omit read in
lemma norm_charge (x : ChargeVec) (r : ℝ) (h : ∀ z, ‖z‖ ≤ 1 → |x.pair z| ≤ r) :
    ‖x‖ ≤ r := by
  have k : ‖x.core‖ ≤ r := norm_core _ _ (fun a b hb => by
    simpa [ChargeVec.pair, compact, ChargeVec.core] using h _ hb)
  exact max_le (le_trans (le_max_left _ _) k) (max_le (le_trans (le_max_right _ _) k)
    (norm_tail _ _ (fun _ _ => h _)))

lemma tail : Ev (‖home.tail‖ ≤ M * h ^ 8) := by
  suffices Ev (∀ a b, ‖ChargeVec.boost a b‖ ≤ 1 → |home.pair (.boost a b)| ≤ M * h ^ 8)
    from this.mono fun j => norm_tail _ _ j
  refine ev_forall.mpr fun a => ev_forall.mpr fun b => ev_imp.mpr fun e => ?_
  have k := read.bg_tail (a := a) (b := b) (by price [e])
  unfold bgTest at k
  unfold home
  price [k]

open Sky.Accord

def miss [UIdx] (q) := atLaunch (launch q) - home

omit read in
lemma pair_miss [UIdx] (q z) : (miss q).pair z / width = gapTest q z := by
  unfold miss gapTest home ChargeVec.pair
  simp only [Prod.fst_sub, Prod.snd_sub, sub_mul, sub_dotProduct]
  ring

lemma miss_size (e : Entry q) : Ev (‖miss q‖ ≤ width / h) := by
  suffices Ev (∀ z, ‖z‖ ≤ 1 → |(miss q).pair z| ≤ width / h)
    from this.mono fun j => norm_charge _ _ j
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have k := read.raw e (z := z) (by price [hz])
  conv at k => lhs; ext; rw [← pair_miss]

  unfold width at *
  price [k]

abbrev Kn := EuclideanSpace ℝ (Fin 4)
abbrev Co := ℝ × V 3

def matchbox : Co ≃L[ℝ] Kn :=
  let l : Co ≃ₗ[ℝ] V 4 := {
    toFun := fun p => tx p.1 p.2
    invFun := fun v => (v 0, sp v)
    map_add' := fun _ _ => by funext i; fin_cases i <;> rfl
    map_smul' := fun _ _ => by funext i; fin_cases i <;> rfl
    left_inv := fun _ => by simp
    right_inv := fun _ => tx_sp _
  }
  l.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ _).symm

def factor [UIdx] (k : ℝ) := -2 * scale * d ^ k

omit read in
lemma fnz [UIdx] (k : ℝ) : factor k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) scale_ne) (Real.rpow_pos_of_pos d_pos _).ne'

def lock [UIdx] (k : ℝ) : Co ≃L[ℝ] Kn :=
  (Units.mk0 _ (inv_ne_zero (fnz k))) • matchbox

def noise [UIdx] (k : ℝ) (q) :=
  width⁻¹ • (miss q).core - factor k • matchbox.symm (weight q).2

def row (a : ℝ) (b : V 3) (x : Co) := x.1 * a + x.2 ⬝ᵥ b

omit read in
lemma noise_row [UIdx] (a b k q) :
    row a b (noise k q) =
      gapTest q (compact a b) -
        (-2*scale) * (d ^ k * (tx a b ⬝ᵥ (weight q).2.ofLp)) := by
  have j (x : Kn) : tx a b ⬝ᵥ x.ofLp = x 0 * a + sp x.ofLp ⬝ᵥ b := by
    rw [dotProduct_comm, dotProduct, Fin.sum_univ_succ]
    simp only [tx_zero, tx_succ]
    rfl
  rw [← pair_miss, row, noise, factor, j]
  have eq (x : Kn) : matchbox.symm x = (x 0, sp x.ofLp) := rfl
  simp [eq, ChargeVec.core, compact, ChargeVec.pair, smul_dotProduct]

  ring

omit read in
lemma unlock [UIdx] (k : ℝ) (q) :
    width⁻¹ • lock k (miss q).core - (weight q).2 = lock k (noise k q) := by
  rw [noise, map_sub, map_smul, map_smul]
  congr 1
  show (weight q).2 = factor k • (factor k)⁻¹ • matchbox _
  rw [smul_inv_smul₀ (fnz _), matchbox.apply_symm_apply]

omit read in
lemma lock_size (k : ℝ) :
    Ev (‖(lock k).toContinuousLinearMap‖ ≤ 1/h ∧
      ‖(lock k).toContinuousLinearMap‖ * h ≤ 1 / 10) := by
  have e : Ev (‖(lock k).toContinuousLinearMap‖ =
      ‖(factor k)⁻¹‖ * ‖matchbox.toContinuousLinearMap‖) := by
    refine .of_forall ?_
    intro
    rw [← norm_smul]
    congr 1
  unfold factor at e
  price [scale_pos, e]

variable [Rack] [Balanced]

omit read in
lemma entry_of {k : Hy Knobs} (hk : Ev (k ∈ ball)) :
    Entry (1, k) :=
  ⟨hk.mono (fun j => ⟨⟨zero_le_one, le_rfl⟩, j⟩), .of_forall rfl⟩

theorem responsive :
    Ev (Responsive h home (fun k => atLaunch (launch (1, k)))) := by
  obtain ⟨c, dual⟩ := Balanced.dual
  have u : Ev (∀ k ∈ ball, ‖noise c (1, k)‖ ≤ h) := by
    suffices Ev (∀ k ∈ ball, ∀ a b, ‖compact a b‖ ≤ 1 → |row a b (noise c (1, k))| ≤ h)
      from this.mono fun j k hk => norm_core _ _ (j k hk)
    refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ev_forall.mpr fun a =>
      ev_forall.mpr fun b => ev_imp.mpr fun hz => ?_
    refine le_h (nil_congr (read.response (entry_of hk) (a := a) (b := b) (by price [hz])) ?_)
    filter_upwards [dual] with i g
    rw [noise_row, g]
  have v : Ev (∀ k ∈ ball, ‖miss (1, k)‖ ≤ width/h) :=
    ev_forall.mpr fun k => ev_imp.mpr fun hk => read.miss_size (entry_of hk)
  have l : Ev (M ^ (0.1 : ℝ) ≤ h) := by price []
  filter_upwards [u, v, l, read.gap, read.tail, read.upper, lock_size c] with i u' v' l' g t b s
  refine ⟨l', b.2, g, t, v', lock c, s.1, fun k hk => ?_⟩

  change ‖width⁻¹ • lock c (miss (1, k)).core - (weight (1, k)).2‖ ≤ _
  rw [unlock]
  exact ((lock c).toContinuousLinearMap.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (u' k hk) (norm_nonneg _)).trans s.2)

theorem energy :
    Ev (M * h ≤ |home.1| ∧ |home.1| ≤ M * (d ^ Wave.Bb) ^ (-0.4 : ℝ)) := by
  filter_upwards [read.gap, read.upper] with i g u
  exact ⟨g.trans (sub_le_self _ (rad_nonneg _)), u.1⟩

end Reading

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge
