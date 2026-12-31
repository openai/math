module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSceneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK

-- internal

/-!
# Moving in a cell

Use these lemmas together with `SceneOK`. In particular **every**
track chart is good at **every** point of the view. A ray with labels
cost `a` (even slightly less) remains inside the view through the
whole time interval, including up to the clock reading of any other
view point.

Key moves:
* `Window.near` embeds (tube time in window) × (label in opening)
  in the corresponding aperture.
* `view_inside`, `view_window`: back to duct coordinates of **any**
  track; time in window even when label not in opening.
* `view_ball` (and `Near.ball`): move by beam width.
* `By` API: macro-time comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section
public section

section
namespace Ep

open Fifth

namespace Cell
open scoped Price

@[expose] section

variable [Epoch] (c : ℋ Cell)

/-- Time interval of the tubes. -/
def Window (t : ℋ ℝ) : Prop :=
  ∃ r : ℝ, r < 1 ∧ Ev (c.During r t)

/-- And aperture on physical labels. -/
def Opening (y : ℋ (X 3)) : Prop :=
  ∃ r : ℝ, r < 1 ∧ Ev (Wide r y)

end

variable [Epoch]

variable {c d : ℋ Cell} {p : ℋ Port} {x x' : ℋ (X 4)} {y : ℋ (X 3)} {t : ℋ ℝ}

/-! ## Duration -/

theorem duration_shift (c : ℋ Cell) (n : ℋ ℤ) :
    duration (c.shift n) = duration c := by
  apply stdPart_congr
  evt []
  rw [outEp_shift]
  exact congrArg _ (add_sub_add_right_eq_sub ..)

theorem duration_zero (h : Ev (c.outEp = c.ep)) : duration c = 0 := by
  apply Eq.trans _ (stdPart_const 0)
  apply stdPart_congr
  evt [h]
  simp [delay, h]

theorem duration_none (h : Ev (c.leg = none)) : duration c = 0 :=
  duration_zero (by evt [h]; exact outEp_none h)

-- Keep the API uniform and stable, with [BeamOK] throughout.

set_option linter.unusedSectionVars false
variable [BeamOK]

theorem duration_short (hc : Ev c.Ok) (h : Ev (¬ board.Long c.toPiece)) :
    duration c = 0 :=
  duration_zero (by evt [hc, h]; exact outEp_short hc h)

theorem delay_bounds (hc : Ev c.Ok) :
    Ev (0 ≤ delay (c.outEp - c.ep) ∧ delay (c.outEp - c.ep) ≤ 2.05 * b) := by
  by_cases hl : Ev (board.Long c.toPiece)
  · unfold Board.Long at hl
    obtain ⟨p, hp⟩ := Ev.exists_iff.mp hl
    have hw : Ev (board.IsWire p) := by evt [hp]; exact hp.2
    evt [hp, wire_delay p hw] with hp h
    have ho : c.outEp - c.ep = board.shift p := by
      simp [outEp, hp.1]
    rw [ho]
    exact ⟨zero_le_one.trans h.1, h.2⟩
  · evt [hc, Ev.not_iff.mpr hl] with hc hs
    rw [outEp_short hc hs, sub_self]
    simp only [delay, mark_zero, zero_div, le_refl, true_and]
    have : Ladder := inferInstance
    price only

theorem duration_nonneg (hc : Ev c.Ok) : 0 ≤ duration c :=
  (stdPart_mem (delay_bounds hc)).1

theorem duration_le (hc : Ev c.Ok) : duration c ≤ 2.05 * b :=
  (stdPart_mem (delay_bounds hc)).2

theorem duration_cv (hc : Ev c.Ok) :
    Cv (delay (c.outEp - c.ep)) (duration c) :=
  cv_stdPart (delay_bounds hc)

theorem duration_epoch (hc : Ev c.Ok) :
    K.Mag (duration c) (Real.exp (mark c.outEp - mark c.ep)) := by
  rw [K.mag_exp_cv_iff]
  simp only [← mark_sub]
  exact duration_cv hc

/-- Exponential of elapsed clock has the stated exponent in powers. -/
theorem duration_mag (hc : Ev c.Ok) :
    K.Mag (duration c) (Real.exp (c.hi - c.lo)) := by
  have h := ((duration_epoch hc).mul (SceneOK.bounds hc).hi_epoch).div (SceneOK.bounds hc).lo_epoch
  rw [add_zero, sub_zero] at h
  refine h.congr ?_
  evt []
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

/-! ## Apertures and interval -/

theorem ok_of_has (hp : Ev (c.Has p)) : Ev c.Ok := by evt [hp, cellNet]; exact hp.ok

/-- Duct geometry from Scene; the Ok assumption is redundant if Has. -/
theorem duct_bounds (hp : Ev (c.Has p)) : DuctBounds c p :=
  (SceneOK.bounds (ok_of_has hp)).tube hp

theorem clear (hp : Ev (c.Has p)) : Duct.Clear (c.tube p) (ER.tensor g0) z z :=
  (duct_bounds hp).clear

theorem opening {b : ℝ} (hb : b < -0.9994*a) (hy : K.Bd b y) : Opening y :=
  ⟨0.5, by norm_num, narrower hy hb clear_mag.lo (Ev.all clear_pos) (by norm_num)⟩

theorem Opening.bd (hy : Opening y) : K.Bd (-0.9994*a) y := by
  obtain ⟨r, hr, h⟩ := hy
  apply clear_mag.bd.mono_left
  evt [h]
  exact le_trans (h.mono hr.le) (by price)

theorem Opening.bd' (hy : Opening y) : K.Bd (-0.998*a) y :=
  hy.bd.mono (by price only [a_pos])

theorem window_start (hc : Ev c.Ok) : Window c c.lo := by
  refine ⟨0, zero_lt_one, ?_⟩
  evt [(SceneOK.bounds hc).interval]
  unfold During
  price [cut_pos]

theorem window_end (hc : Ev c.Ok) : Window c c.hi := by
  refine ⟨0, zero_lt_one, ?_⟩
  evt [(SceneOK.bounds hc).interval]
  unfold During
  price [cut_pos]

theorem Window.uIcc {s r : ℋ ℝ} (hs : Window c s) (ht : Window c t)
    (hr : Ev (r ∈ Set.uIcc s t)) : Window c r := by
  obtain ⟨u, hu, hs⟩ := hs
  obtain ⟨v, hv, ht⟩ := ht
  refine ⟨max u v, max_lt hu hv, ?_⟩
  evt [hs, ht, hr]
  exact (Set.uIcc_subset_Icc (hs.mono (le_max_left _ v)) (ht.mono (le_max_right u _))) hr

theorem Window.during (ht : Window c t) {r : ℝ} (hr : 1 ≤ r) :
    Ev (c.During r t) := by
  obtain ⟨s, hs, h⟩ := ht
  evt [h]
  exact h.mono (hs.le.trans hr)

theorem Window.here (ht : Window c t) (hp : Ev (c.Has p)) (hy : K.Bd (-0.998*a) y) :
    Duct.Here (c.tube p) (X.cons t y) :=
  (duct_bounds hp).here (ht.during (by norm_num)) hy

theorem Near.opening (hx : Near c p x) : Opening ((c.tube p).labels x) := by
  obtain ⟨r, hr, h⟩ := hx
  exact ⟨r, hr, by evt [h]; exact h.2.1⟩

theorem Near.window (hx : Near c p x) : Window c ((c.tube p).time x) := by
  obtain ⟨r, hr, h⟩ := hx
  exact ⟨r, hr, by evt [h]; exact h.2.2⟩

theorem Near.inside (hx : Near c p x) (hp : Ev (c.Has p)) : Duct.Inside (c.tube p) x := by
  refine ⟨(hx.window.here hp hx.opening.bd').congr ?_, ?_⟩
  · evt []; exact X.cons_tail _
  · evt [hx.aperture le_rfl] with h; exact h.1

theorem near_of (hx : Duct.Inside (c.tube p) x) (ht : Window c ((c.tube p).time x))
    (hy : Opening ((c.tube p).labels x)) : Near c p x := by
  obtain ⟨s, hs, ht⟩ := ht
  obtain ⟨r, hr, hy⟩ := hy
  refine ⟨max r s, max_lt hr hs, ?_⟩
  evt [hx.eq, hy, ht] with hx hy ht
  exact ⟨hx, hy.mono (le_max_left ..), ht.mono (le_max_right ..)⟩

theorem Window.congr (ht : Window c t) {s : ℋ ℝ} (hs : Ev (t = s)) : Window c s := by
  obtain ⟨r, hr, ht⟩ := ht
  exact ⟨r, hr, by evt [ht, hs]; rwa [← hs]⟩

theorem Opening.congr (hy : Opening y) {z : ℋ (X 3)} (hz : Ev (y = z)) : Opening z := by
  obtain ⟨r, hr, hy⟩ := hy
  exact ⟨r, hr, by evt [hy, hz]; rwa [← hz]⟩

theorem Window.near (ht : Window c t) (hp : Ev (c.Has p)) (hy : Opening y) :
    Near c p ((c.tube p).emb (X.cons t y)) := by
  have h := clear hp
  have hq := ht.here hp hy.bd'
  apply near_of (h.inside hq)
  · apply ht.congr
    evt [(h.sound hq).back_eq] with hb
    simp only [Duct.time, hb, X.cons_zero]
  · apply hy.congr
    evt [(h.sound hq).back_eq] with hb
    simp only [Duct.labels, hb, X.tail_cons]

theorem Window.close {s : ℋ ℝ} {d : ℝ} (ht : Window c t)
    (hd : d < -0.998*a) (hs : K.Bd d (s-t)) : Window c s := by
  obtain ⟨r, hr, h⟩ := ht
  obtain ⟨r', hr', hr''⟩ := exists_between hr
  refine ⟨r', hr'', ?_⟩
  evt [h, narrower hs hd cut_mag.lo (Ev.all cut_pos)
    (show 0 < (r'-r)/4 by price)]
  unfold During at *
  price

theorem Opening.close {z : ℋ (X 3)} {d : ℝ} (hy : Opening y)
    (hd : d < -0.9994*a) (hz : K.Bd d (z-y)) : Opening z := by
  obtain ⟨r, hr, h⟩ := hy
  obtain ⟨r', hr', hr''⟩ := exists_between hr
  refine ⟨r', hr'', ?_⟩
  evt [h, narrower hz hd clear_mag.lo (Ev.all clear_pos) (sub_pos.mpr hr')]
  unfold Wide at *
  price! [norm_le_norm_sub_add z y]

/-- Uniform coordinate estimate for a displacement in the cut-scale ball. -/
theorem back_ball (hp : Ev (c.Has p)) {q : ℋ (X 4)} (hq : Duct.Here (c.tube p) q)
    {d : ℝ} (hd : d ≤ -0.998*a) (hx : K.Bd d (x - (c.tube p).emb q)) :
    Duct.Inside (c.tube p) x ∧ K.Bd d ((c.tube p).back x - q) := by
  obtain ⟨hi, h⟩ := (clear hp).halo hq
    (hx.dom_of_lo ((duct_bounds hp).radius.mono (by price only [hd, a_pos])))
  exact ⟨hi, Scale.of_dom_bd h hx.norm⟩

theorem back_close (hp : Ev (c.Has p)) (hx : Duct.Inside (c.tube p) x)
    {d : ℝ} (hd : d ≤ -0.998*a) (hx' : K.Bd d (x' - x)) :
    Duct.Inside (c.tube p) x' ∧ K.Bd d ((c.tube p).back x' - (c.tube p).back x) := by
  refine back_ball hp hx.here hd (hx'.congr ?_)
  evt [hx.eq] with he
  rw [he]

theorem Near.close (hx : Near c p x) (hp : Ev (c.Has p)) {d : ℝ}
    (hd : d < -0.9994*a) (hx' : K.Bd d (x' - x)) : Near c p x' := by
  have hd' : d < -0.998*a := by price only [a_pos, hd]
  obtain ⟨hi, hb⟩ := back_close hp (hx.inside hp) hd'.le hx'
  exact near_of hi (hx.window.close hd' (hb.coord 0)) (hx.opening.close hd hb.tail)

theorem Near.ball (hx : Near c p x) (hp : Ev (c.Has p)) (hd : K.Bd (-a) (x' - x)) :
    Near c p x' :=
  hx.close hp (by price only [a_pos]) hd

theorem view_ball (hx : (view c).has x) (hd : K.Bd (-a) (x' - x)) :
    (view c).has x' := by
  obtain ⟨_, hp, hn⟩ := hx
  exact (hn.ball hp hd).view hp

/-! ## All the tube charts are good -/

theorem window_center (hl : Ev (c.leg = none)) : Window c c.center := by
  refine ⟨0, zero_lt_one, ?_⟩
  evt [hl]
  rw [During, (int_ends hl).1, (int_ends hl).2]
  price only [cut_pos]

theorem Window.bd_center (ht : Window c t) (hl : Ev (c.leg = none)) :
    K.Bd (-0.998*a) (t - c.center) := by
  have h := (K.const_bd (2 : ℝ)).mul cut_mag.bd
  rw [zero_add] at h
  apply h.mono_left
  evt [ht.during le_rfl, hl] with ht hl
  rw [During, (int_ends hl).1, (int_ends hl).2] at ht
  price

/-- Near the vertex: bounds on duct coordinates at that accuracy. -/
theorem contact_coords (hl : Ev (c.leg = none)) (hp : Ev (c.Has p))
    {b : ℝ} (hb : -a ≤ b) (hd : b ≤ -0.998*a) (hx : K.Bd b (x - c.loc)) :
    Duct.Inside (c.tube p) x ∧
    K.Bd b ((c.tube p).time x - c.center) ∧ K.Bd b ((c.tube p).labels x) :=
  (duct_bounds hp).contact hl hb hd hx

theorem loc_near (hl : Ev (c.leg = none)) (hp : Ev (c.Has p)) : Near c p c.loc := by
  have d : -a < -0.998*a := by price only [a_pos]
  obtain ⟨hi, ht, hy⟩ := contact_coords hl hp le_rfl d.le (x := c.loc)
    (by simp only [sub_self]; exact .zero)
  exact near_of hi ((window_center hl).close d ht) (opening (by price only [a_pos]) hy)

/-- Contacts and a halo are well inside for each slot. -/
theorem contact_near (hl : Ev (c.leg = none)) (hp : Ev (c.Has p))
    {b : ℝ} (hb : b < -0.9994*a) (hx : K.Bd b (x - c.loc)) : Near c p x :=
  (loc_near hl hp).close hp hb hx

theorem view_loc (hl : Ev (c.leg = none)) (hx : (view c).has x) :
    K.Bd (-0.998*a) (x - c.loc) := by
  obtain ⟨p, hp, hn⟩ := hx
  exact (duct_bounds hp).loc hl (hn.aperture (by norm_num))

theorem leg_near (hl : Ev (c.leg ≠ none)) (hx : (view c).has x) (hp : Ev (c.Has p)) :
    Near c p x := by
  obtain ⟨_, hq, r, hr, h⟩ := hx
  refine ⟨r, hr, ?_⟩
  evt [hp, hq, h, hl]
  rwa [Option.some.inj ((hp.leg hl).symm.trans (hq.leg hl))]

/-- In an interaction, the whole view lies near enough to contact
(`view_loc`). On a leg there's only one track. -/
theorem view_inside (hx : (view c).has x) (hp : Ev (c.Has p)) :
    Duct.Inside (c.tube p) x := by
  by_cases hl : Ev (c.leg = none)
  · exact (contact_coords hl hp (by price only [a_pos]) le_rfl (view_loc hl hx)).1
  · exact (leg_near (Ev.not_iff.mpr hl) hx hp).inside hp

theorem view_clock (hl : Ev (c.leg = none)) (hx : (view c).has x) (hp : Ev (c.Has p)) :
    Ev ((c.tube p).time x = c.clock x) :=
  (duct_bounds hp).clock hl (view_loc hl hx)

/-- Near the vertex: clock is also near the center. -/
theorem clock_loc (hl : Ev (c.leg = none)) (hx : (view c).has x)
    {b : ℝ} (hb : -a ≤ b) (hd : b ≤ -0.998*a)
    (h : K.Bd b (x - c.loc)) : K.Bd b (c.clock x - c.center) := by
  obtain ⟨p, hp, _⟩ := id hx
  refine (contact_coords hl hp hb hd h).2.1.congr ?_
  evt [view_clock hl hx hp] with he
  rw [he]

theorem view_window (hx : (view c).has x) (hp : Ev (c.Has p)) :
    Window c ((c.tube p).time x) := by
  by_cases hl : Ev (c.leg = none)
  · obtain ⟨_, hq, hn⟩ := hx
    apply hn.window.congr
    evt [view_clock hl (hn.view hq) hq, view_clock hl (hn.view hq) hp] with h h'
    exact h.trans h'.symm
  · exact (leg_near (Ev.not_iff.mpr hl) hx hp).window

theorem view_labels (hx : (view c).has x) (hp : Ev (c.Has p)) :
    K.Bd (-0.998*a) ((c.tube p).labels x) := by
  by_cases hl : Ev (c.leg = none)
  · exact (contact_coords hl hp (by price only [a_pos]) le_rfl (view_loc hl hx)).2.2
  · exact (leg_near (Ev.not_iff.mpr hl) hx hp).opening.bd'

theorem view_near (hx : (view c).has x) (hp : Ev (c.Has p)) :
    Near c p x ↔ Opening ((c.tube p).labels x) :=
  ⟨Near.opening, near_of (view_inside hx hp) (view_window hx hp)⟩

theorem EarlyOn.ball (hx : EarlyOn c p x) (hp : Ev (c.Has p))
    (hl : Ev (c.leg = none)) (hd : K.Bd (-a) (x' - x)) :
    EarlyOn c p x' := by
  obtain ⟨hn, r, hr, h⟩ := hx
  have hn' := hn.ball hp hd
  have hw : -a < -0.998*a := by price only [a_pos]
  have hb : K.Bd (-a) ((c.tube p).time x' - (c.tube p).time x) :=
    (back_close hp (hn.inside hp) hw.le hd).2.coord 0
  refine ⟨hn', r/2, half_pos hr, ?_⟩
  evt [narrower hb hw cut_mag.lo (Ev.all cut_pos) (half_pos hr), h,
    view_clock hl (hn.view hp) hp, view_clock hl (hn'.view hp) hp]
  price

theorem view_work20 (hx : (view c).has x) (he : Ev (¬ c.Exits)) :
    Ev (x ∈ work 20) := by
  obtain ⟨_, hp, hn⟩ := hx
  exact (duct_bounds hp).work_core (hn.aperture (by norm_num))
    (by evt [he]; left; exact he)

theorem view_sub (c : ℋ Cell) : (view c).Sub lfView := by
  rintro _ ⟨_, hp, hn⟩
  exact ⟨(duct_bounds hp).work_full (hn.aperture (by norm_num)), .refl⟩

theorem view_carrier (c : ℋ Cell) : (view c).CarrierOK carrier eps0 := /-impl-/
  BeamOK.carrier _

/-! ## Time comparisons and weights -/

section
omit [BeamOK] [Epoch]

/-- Not significantly later, in macro time. -/
@[expose] def By (s t : ℋ ℝ) : Prop := K.Bd 0 (Real.exp (s-t))

namespace By
variable {s t u : ℋ ℝ}

theorem trans (hs : By s t) (ht : By t u) : By s u := by
  unfold By at *
  simpa only [zero_add, ← Real.exp_add, sub_add_sub_cancel] using hs.mul ht

theorem of_bdd (b : ℝ) (h : Ev (s-t ≤ b)) : By s t := by
  apply (K.const_bd (Real.exp b)).mono_left
  evt [h]
  simpa using h

theorem mono (h : Ev (s ≤ t)) : By s t := of_bdd 0 (by evt [h]; exact sub_nonpos.mpr h)

theorem pair (h : Ev (‖s-t‖ < 1)) : By s t ∧ By t s := by
  constructor <;> apply of_bdd 1 <;> evt [h] <;> price

theorem of_rev (h : K.Lo 0 (Real.exp (t-s))) : By s t := by
  unfold By
  simpa only [neg_zero, ← Real.exp_neg, neg_sub] using h.inv

theorem has (h : By s t) {τ : RefTime} (ht : τ.has t) : τ.has s := by
  apply ht.of_delay
  intro ε he
  evt [h ε he] with hh
  rwa [← Real.exp_le_exp, mul_comm, ← Real.rpow_def_of_pos K.pos, ← Real.norm_of_nonneg
    (Real.exp_pos (s-t)).le]

theorem dom (h : By s t) (u : ℋ ℝ) : K.g.Dom (Real.exp (s-u)) (Real.exp (t-u)) := by
  simpa only [one_mul, ← Real.exp_add, sub_add_sub_cancel] using
    (Scale.Bd.zero_iff.mp h).mul_right (Real.exp (t-u))

end By

theorem lt_one {E : Type} [Norm E] {d : ℝ} {x : ℋ E}
    (hd : d < 0) (hx : K.Bd d x) : Ev (‖x‖ < 1) := by
  simpa using hx.ev_lt (K.const_mag (one_ne_zero (α := ℝ))).lo hd

/-- Width stability suffices for domain regularity (including weight test). -/
theorem reg_of_ball (v : View K (X 4)) (d : ℝ)
    (h : ∀ x y : ℋ (X 4), v.has x → K.Bd (-d) (y-x) →
      v.has y ∧ K.g.Dom (v.w y) (v.w x)) :
    v.Reg d := by
  intro x hx
  refine ⟨0, 1, .zero, Ev.all zero_lt_one, (K.const_mag one_ne_zero).lo, ?_⟩
  intro u hu r hr t ht _
  apply h _ _ hx
  have hb : K.Bd 0 u := by
    apply (K.const_bd (1 : ℝ)).mono_left
    simpa using hu
  simp only [add_sub_cancel_left]
  exact (ht.smul hb).mono (by price only [hr])

end

theorem cut_small : Ev (cutWidth < 1) := by
  evt [lt_one (by price only [a_pos]) cut_mag.bd]
  price

theorem Window.lo (ht : Window c t) : By c.lo t := by
  apply By.of_bdd 1
  evt [ht.during le_rfl, cut_small] with h hc
  price only [h.1, hc]

theorem Window.hi (ht : Window c t) : By t c.hi := by
  apply By.of_bdd 1
  evt [(ht.during le_rfl), cut_small] with h hc
  price only [h.2, hc]

theorem clock_small (hp : Ev (c.Has p)) (hx : Duct.Inside (c.tube p) x) :
    Ev (‖x 0 - (c.tube p).time x‖ < 1) := by
  obtain ⟨_, hd, h⟩ := Scale.not_lo_iff.mp ((clear hp).clock hx)
  exact lt_one hd h

theorem view_ok (hx : (view c).has x) : Ev c.Ok :=
  ok_of_has hx.choose_spec.1

theorem view_lo (hx : (view c).has x) : By c.lo (x 0) := by
  obtain ⟨_, hp, hn⟩ := hx
  exact hn.window.lo.trans (By.pair (clock_small hp (hn.inside hp))).2

theorem view_hi (hx : (view c).has x) : By (x 0) c.hi := by
  obtain ⟨_, hp, hn⟩ := hx
  exact (By.pair (clock_small hp (hn.inside hp))).1.trans hn.window.hi

theorem view_lower (hx : (view c).has x) : K.Bd 0 (Real.exp (mark c.ep - x 0)) :=
  (By.of_rev (SceneOK.bounds (view_ok hx)).lo_epoch.lo).trans (view_lo hx)

theorem view_upper (hx : (view c).has x) : K.Bd 0 (Real.exp (x 0 - mark c.outEp)) :=
  (view_hi hx).trans (SceneOK.bounds (view_ok hx)).hi_epoch.bd

theorem view_in_epoch (τ : RefTime) (hx : (view c).has x)
    (ht : τ.has (x 0)) : τ.has (mark c.ep) :=
  By.has (s := mark c.ep) (t := x 0) (view_lower hx) ht

theorem view_of_out_epoch (τ : RefTime) (hx : (view c).has x)
    (ht : τ.has (mark c.outEp)) : τ.has (x 0) :=
  By.has (s := x 0) (t := mark c.outEp) (view_upper hx) ht

theorem earlier_epoch (hc : Ev c.Ok) (τ : RefTime)
    (ht : τ.has (mark c.outEp)) : τ.has (mark c.ep) :=
  (By.of_rev ((duration_epoch hc).lo.mono (duration_nonneg hc))).has ht

theorem view_reg (c : ℋ Cell) : (view c).Reg a :=
  reg_of_ball _ _ (fun _ _ hx hd => ⟨view_ball hx hd, .refl⟩)

theorem by_ball (hd : K.Bd (-a) (x'-x)) : By (x' 0) (x 0) :=
  (By.pair (lt_one (neg_lt_zero.mpr a_pos) (hd.coord 0))).1

theorem viewGain_reg (c : ℋ Cell) : (viewGain c).Reg a :=
  reg_of_ball _ _ (fun _ _ hx hd => ⟨view_ball hx hd, (by_ball hd).dom _⟩)

theorem viewGainSq_reg (c : ℋ Cell) : (viewGainSq c).Reg a :=
  reg_of_ball _ _ (fun _ _ hx hd => ⟨view_ball hx hd, ((by_ball hd).dom _).pow _⟩)

theorem viewGain_bd (hx : (view c).has x) : K.Bd 0 ((viewGain c).w x) :=
  view_hi hx

theorem viewGain_lo (hx : (view c).has x) : K.Lo (-duration c) ((viewGain c).w x) := by
  have hb : K.Bd (duration c) (Real.exp (c.hi - x 0)) := by
    simpa only [add_zero, ← Real.exp_add, sub_add_sub_cancel] using
      (duration_mag (view_ok hx)).bd.mul (show K.Bd 0 _ from view_lo hx)
  simpa only [← Real.exp_neg, neg_sub] using! hb.inv (Ev.all (Real.exp_ne_zero _))

theorem view_sub_gain (c : ℋ Cell) : (view c).Sub (viewGain c) :=
  fun _ hx => ⟨hx, Scale.Bd.zero_iff.mp (viewGain_bd hx)⟩

theorem view_sub_sq (c : ℋ Cell) : (view c).Sub (viewGainSq c) := by
  intro x hx
  refine ⟨hx, ?_⟩
  simpa only [one_pow] using! (Scale.Bd.zero_iff.mp (viewGain_bd hx)).pow 2

end Cell
end Ep
end

namespace Fifth.OnBoard

open Ep Ep.Cell
variable [Epoch] [BeamOK] {g : ℋ Gate}

theorem flight_valid (hg : OnBoard g) {i : ℋ Addr} (hi : Ev (i ∈ g.outs)) (ep : ℋ ℤ) :
    Ev (flight (g.port i) ep).Ok := by
  evt [hg, hi, cellNet]
  exact (edge_gate_out hg hi ep).dst

theorem flight_end (hg : OnBoard g) (i : ℋ Addr) (ep : ℋ ℤ) :
    Ev ((flight (g.port i) ep).outEp = ep + g.shift i) := by
  evt [hg, cellNet]
  exact outEp_gate_out hg i ep

theorem flight_cv (hg : OnBoard g) {i : ℋ Addr} (hi : Ev (i ∈ g.outs)) (ep : ℋ ℤ) :
    Cv (delay (g.shift i)) (duration (flight (g.port i) ep)) := by
  refine (duration_cv (hg.flight_valid hi ep)).congr_ev ?_
  evt [hg.flight_end i ep] with e
  rw [e]
  exact congrArg delay (add_sub_cancel_left ..)

end Fifth.OnBoard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
