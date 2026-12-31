module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Warrant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQSense
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCloseQMoves
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.StitchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenSpread
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCloseFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall.FifthPlotOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI

/-!
# From one session to dark probes

Assembly of the probe wave, reduction to `FlightOK` and `DarkOK`.
Internal file.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Reduction

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price

open Fifth ER
open scoped Matrix.Norms.Elementwise

abbrev Ω [Epoch] := workV 20
abbrev Ωw [Epoch] := workV 30

/-- Inputs to the assembly: the rough and sharp guarantees for one session,
and background facts from other parts of the proof. -/
public class Facts [Epoch] : Prop where
  ladder : Ladder
  wedges : Rims
  photo : ProbeGeometry
  space : SensorSpace
  sensor : Sensor
  screen : ScreenKit
  stitch : Del.Stitch
  lf : LFKit
  flight : FlightOK
  dark : DarkOK

attribute [local instance] Facts.ladder Facts.photo Facts.space Facts.sensor Facts.screen
    Facts.stitch Facts.lf Facts.flight Facts.dark

variable [Epoch] [Facts]

lemma bigger : Ωw.Sub (workV 35) :=
  Facts.wedges.work_sub (by norm_num)

/-! ## Album -/

lemma album : Album.Valid albumQ ∧ Ev (∀ s ∈ albumQ, s.tint = .Q) := by
  refine ScreenKit.spread (fun p : Probe × Bool => aims p.1 p.2)
    (fun p => FlightOK.static p.1 p.2) ?_ (· = .Q) (fun _ => rfl)
  intro p q h i j
  have hne : (p.1, p.2, i) ≠ (q.1, q.2, j) :=
    fun he => h (congrArg (fun x => (x.1, x.2.1)) he)
  exact ⟨Probe.u_lo K (Ev.all hne), Ev.all (fun h => by cases h)⟩

/-! ## Assembly of flights

Splice, add and tile, indexed by the **launch** epoch. The epoch
argument in `flare` is instead the **session** epoch, hence the
appearance of `sess`.
-/

variable {f f' : ℋ LF} {i : ℋ ℤ} {P : Probe} {prev : Bool}

omit [Epoch] [Facts] in
lemma emit_sess (p : Bool) (j : ℤ) : emit p (sess p j) = j := by
  cases p <;> simp [emit, sess]

lemma flown (P : Probe) (prev : Bool) (i : ℋ ℤ) (hf : Good f) :
    Del.Flight 200000 (dots P prev) (f, 0) (emit prev i) (flare P prev i f) 0 :=
  Del.Stitch.flight (aims ..) (FlightOK.static ..) (low_good hf) (by norm_num)
    (FlightOK.long _ _ _ hf)

/-- Also solves when including a drive: by `ScreenKit.early` the
change in source is negligible. -/
lemma flown' (P : Probe) (prev : Bool) (i : ℋ ℤ) {u : ℋ Low} (hu : Low.Good u) :
    Del.Flight 200000 (dots P prev) u i (flare P prev (sess prev i) u.lf) 0 := by
  have pf := flown P prev (sess prev i) hu.lf
  simp only [emit_sess] at pf
  refine ⟨pf.light, pf.by_epoch, fun x hx => ?_⟩
  have e := ScreenKit.early (aims P prev) (by decide) (FlightOK.static ..)
    hu i x (bigger _ hx).1
  exact ((pf.eqn x hx).sub e).congr (Ev.all (sub_sub_sub_cancel_right ..))

lemma ship {u : ℋ Low} (hu : Low.Good u) :
    Del.Shipment 200000 albumQ u (wave u.lf) 0 := by
  have t0 : (0 : ℋ TenF) = (tile (fun _ => (0 : TenF)) : ℋ TenF) := by
    funext c x; simp [tile]
  rw [t0]
  unfold wave
  apply Del.Stitch.tile hu
  intro i
  simpa only [Finset.sum_const_zero] using! Del.Stitch.sum
    (A := fun a : Probe × Bool => dots a.1 a.2)
    (wave := fun a => flare a.1 a.2 (sess a.2 i) u.lf)
    (mail := fun _ => 0)
    (i := i) hu (fun _ => flown' _ _ _ hu)

lemma light (hf : Good f) : Del.Light Ωw 200000 (wave f) :=
  (ship (low_good hf)).light

lemma solves {u : ℋ Low} (hu : Low.Good u) :
    Ω.Null (shortfall albumQ u (wave u.lf)) := by
  simpa only [add_zero] using! Del.Stitch.residual album.1 hu (ship hu)
    (View.Cap.zero (x := 0))

lemma wave_plot {u : ℋ (ℝ → LF)} (hu : ∀ t : ℋ ℝ, K.Bd 0 t → Good (u t))
    (hp : lfView.Plot .arc u) :
    Ωw.Plot .arc (fun t => wave (u t)) := by
  unfold wave
  refine tile_plot (fun i => Del.plot_sum₀ ?_)
  intro a
  exact Del.Stitch.plot (aims a.1 a.2) (FlightOK.static a.1 a.2)
    (v := fun t => (u t, 0)) (fun t ht => low_good (hu t ht))
    ⟨hp, fun _ _ _ => Scale.Plots.zero⟩ (FlightOK.plot a.1 a.2 (sess a.2 i) hu hp)

lemma flare_sync {τ : RefTime} (P : Probe) (prev : Bool) (i : ℋ ℤ)
    (hf : Good f) (hf' : Good f') (he : τ.Agrees lfView f f') :
    τ.Agrees Ωw (flare P prev (sess prev i) f) (flare P prev (sess prev (i + τ.epochs)) f') := by
  have h := Del.Stitch.sync (aims P prev) (FlightOK.static P prev)
    (low_good hf) (low_good hf') ⟨he, fun _ _ _ _ => .refl⟩
    (FlightOK.sync P prev (sess prev i) hf hf' he)
  have sh : ∀ j k, sess prev j + k = sess prev (j + k) := by
    intro j k; cases prev
    · rfl
    · exact add_right_comm ..
  simpa only [flare, sh, emit_sess] using h

lemma wave_sync {τ : RefTime} (hf : Good f) (hf' : Good f') (he : τ.Agrees lfView f f') :
    τ.Agrees Ωw (wave f) (wave f') := by
  unfold wave
  exact tile_agrees fun _ => Del.agrees_sum₀ (fun _ => flare_sync _ _ _ hf hf' he)

/-! ## Regrouping by session

On the workspace, the wave value can equally be obtained as a plain sum
of sessions indexed by `tiles` (up to negligible error).
-/

variable {x y : ℋ (X 4)}

omit [Facts] in
lemma sess_near (prev : Bool) {t : ℋ ℝ}
    (h : ordinary.Dom (t - mark i) (Real.log K.val)) :
    ordinary.Dom (t - mark (sess prev i)) (Real.log K.val) := by
  cases prev
  · exact h
  have h₁ : ordinary.Dom (mark 1) (Real.log K.val) :=
    .of_le (K.log_tendsto.eventually ((Filter.eventually_ge_atTop ‖mark 1‖).mono
      fun _ h => h.trans (le_abs_self _)))
  simpa only [sess, ↓reduceIte, mark_add, ← sub_sub] using h.sub h₁

omit [Epoch] [Facts] in
lemma sess_emit (p : Bool) (j : ℤ) : sess p (emit p j) = j := by
  cases p <;> simp [emit, sess]

lemma session_by (P : Probe) (i : ℋ ℤ) (hf : Good f) :
    ByEpoch Ωw i (session P i f) := by
  intro x hx hn
  have h (p : Bool) : K.Negl (flare P p i f x) := by
    apply (flown P p i hf).by_epoch x hx
    intro c
    exact hn (by simpa only [sess_emit] using sess_near p c)
  exact (h false).add (h true)

lemma shift (P : Probe) (p : Bool) (hf : Good f) (hx : Ωw.has x) :
    K.Negl (tile (fun i => flare P p (sess p i) f) x -
      ∑ i ∈ tiles (x 0), flare P p i f x) := by
  -- Compute the tile on the launch indices corresponding to the desired
  -- sessions. This set still includes all macroscopically nearby indices.
  let e : ℤ ↪ ℤ := ⟨emit p, Function.LeftInverse.injective (sess_emit p)⟩
  have hc : K.Bd 0 (Nat.cast (R := ℝ) ((tiles (x 0)).map e).card) := by
    simpa only [Finset.card_map] using tiles_card (x 0)
  have h := tile_eq_on (x := x) (f := fun i => flare P p (sess p i) f) hc
    (fun i hn => (mem_tiles_of_dom (sess_near p hn)).mono fun h =>
      Finset.mem_map.mpr ⟨sess p i, h, emit_sess ..⟩)
    (fun i => (flown' P p i (low_good hf)).by_epoch x hx)
  simpa [e, sess_emit] using h

lemma regroup (hf : Good f) (hx : Ωw.has x) :
    K.Negl (wave f x - ∑ i ∈ tiles (x 0), ∑ P, session P i f x) := by
  have h : K.Negl (∑ a : Probe × Bool, (tile (fun i => flare a.1 a.2 (sess a.2 i) f) x -
      ∑ i ∈ tiles (x 0), flare a.1 a.2 i f x)) := Scale.Negl.fsum fun a => shift a.1 a.2 hf hx
  refine h.congr (Ev.all ?_)
  intro _
  rw [Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · unfold wave tile
    rw [Finset.sum_comm]
    simp only [Finset.sum_apply, Finset.smul_sum]
  · rw [Finset.sum_comm]
    simp [Fintype.sum_prod_type, session, add_comm]

/-! ## Clearance

Probe waves should be invisible in some zones and distinguishable
at detectors. Away from the launch worldline, non-negligible values
must trace to long flights; then `ProbeSpace` gives us clearance
conclusions. Work on tiny power neighborhoods (`x` near test point
`y`), for upgrading value estimates to jets.
-/

def Away (y : ℋ (X 4)) : Prop :=
  ∀ i : ℋ ℤ, K.Lo 0 (X.tail (toPrint false i y))

local macro "rates" : tactic => `(tactic| (have := Facts.ladder; price only))

lemma clear_flare (hf : Good f) (hx : Ωw.has x) (hy : Away y) (h : K.Bd (-1) (x - y))
    (hn : ¬ K.Negl (flare P prev i f x)) :
    ProbeSpace P i (clock i (x 0)) y := by
  obtain ha | ⟨hx', hn'⟩ := Del.Stitch.detect (aims ..) (FlightOK.static ..)
    (low_good hf) (FlightOK.long _ _ i hf) hx hn
  · exact (Del.Stitch.clear .Q (emit prev i) (hy _) h ha.tail).elim
  obtain ⟨hw, hb⟩ := FlightOK.tube P prev i hf hx' hn'
  apply SensorSpace.probe _ _ _ _ hw
  have hh := hb.sub ((Del.Stitch.print_diff .Q i h).mono (by rates))
  exact (hh.mono (by rates)).congr (Ev.all (sub_sub_sub_cancel_left ..))

lemma clear_session (hf : Good f) (hx : Ωw.has x) (hy : Away y) (h : K.Bd (-1) (x - y))
    (hn : ¬ K.Negl (session P i f x)) :
    ProbeSpace P i (clock i (x 0)) y := by
  by_cases h₁ : K.Negl (flare P false i f x)
  · exact clear_flare (prev := true) hf hx hy h (fun h₂ => hn (h₁.add h₂))
  · exact clear_flare hf hx hy h h₁

lemma payload (hf : Good f) : Payload (wave f) := by
  refine Del.Stitch.payload (by rates) (light hf) ?_
  intro y x hy hx h
  have ha : Away y := SensorSpace.away (hy.imp_right Or.inr) false
  refine ((regroup hf hx).add ?_).congr (Ev.all (sub_add_cancel ..))
  apply Scale.Negl.hsum (tiles_card _).modt
  intro i _
  apply Scale.Negl.fsum
  intro P
  by_contra hn
  have c := clear_session hf hx ha h hn
  rcases hy with hy | hy
  · exact c.strong hy
  · exact Ev.not_iff.mp c.fir hy

/-! ## Reading at a detector -/

lemma det_sub (i : ℋ ℤ) (A : ℋ Probe) : (detView i A).Sub Ωw := by
  intro x hx
  exact Facts.wedges.work_sub (a := 20) (by norm_num) _ (SensorSpace.clear hx).2

variable {A : ℋ Probe}

lemma det_center (i : ℋ ℤ) (A : ℋ Probe) :
    Ev (detCenter i A 0 = gateTime + mark i) := by
  evt [Photo.data, (ProbeGeometry.flight A).hit] with d h
  specialize h (i - probeLag)
  rw [sub_add_cancel] at h
  rw [detCenter, ← h, d.from_time]
  change probeEnd + _ = _
  rw [probeEnd]
  have := mark_add (i - probeLag) probeLag
  rw [sub_add_cancel] at this
  linarith only [this]

omit [Epoch] [Facts] in
lemma under_one {t : ℋ ℝ} {d : ℝ} (h : K.Bd d t) (hd : d < 0) :
    Ev (|t| < 1) := by
  simpa using h.ev_lt (K.const_mag (one_ne_zero (α := ℝ))).lo hd

lemma det_time (hx : (detView i A).has x) :
    Ev (|x 0 - (gateTime + mark i)| < 1) := by
  change K.Bd _ _ at hx
  evt [det_center i A, under_one (hx.coord 0) (by rates)] with he ht
  rw [← he]
  exact ht

lemma known {τ : RefTime} (hi : τ.has (mark i)) (hx : (detView i A).has x) :
    τ.has (x 0) := by
  apply hi.of_le (gateTime + 1)
  evt [det_time hx] with ht
  linarith only [(abs_lt.mp ht).2]

lemma late (hx : (detView (i + probeLag) A).has x) :
    Ev (probeEnd - 1 ≤ clock i (x 0)) := by
  evt [det_time hx] with ht
  rw [mark_add] at ht
  rw [probeEnd, clock, earlyTime]
  linarith only [(abs_lt.mp ht).1]

omit [Facts] in
lemma future_time (p : Bool) (ht : Ev (0 ≤ clock i (x 0))) :
    Ev (Del.atSlice .Q (emit p i) ≤ x 0) := by
  evt [ht]
  refine le_trans ?_ (sub_nonneg.mp ht)
  exact add_le_add le_rfl (mark_strictMono.monotone (by cases p <;> simp [emit]))

lemma positive (hx : (detView (i + probeLag) A).has x) :
    Ev (0 ≤ clock i (x 0)) := by
  evt [late hx, (ProbeGeometry.flight A).late 1] with ht hl
  linarith only [ht, hl]

lemma future (P : Probe) (f : ℋ LF) (ht : Ev (0 ≤ clock i (x 0))) :
    Ev (session P i f x = pair P i f x) := by
  have h (p : Bool) : Ev (flare P p i f x = render P p i f x) :=
    Del.Stitch.future _ _ _ _ _ _ (future_time _ ht)
  evt [h true, h false] with ha hb
  exact congrArg₂ (· + ·) hb ha

lemma det_after (i : ℋ ℤ) (A : ℋ Probe) (p : Bool) :
    (detView (i + probeLag) A).Sub (Del.after .Q (emit p i)) := by
  intro x hx
  obtain ⟨hx', hw⟩ := bigger _ (det_sub _ _ _ hx).1
  exact ⟨Del.has_after hx' (future_time p (positive hx)), hw⟩

/-- At the detector, we recover the single session's pair from the full wave.
Works before any sharp improvement, hence on perturbed inputs too. -/
lemma unique (hf : Good f) (hx : (detView (i + probeLag) P).has x) :
    K.Negl (wave f x - pair P i f x) := by
  have hw := (det_sub _ _ _ hx).1
  have ha : Away x := SensorSpace.det _ _ _ hx false
  apply (regroup hf hw).trans
  -- Only this probe at this session epoch can be non-negligible here.
  simp only [← Finset.sum_product']
  suffices K.Negl ((∑ a ∈ (tiles (x 0)) ×ˢ Finset.univ, session a.2 a.1 f x) -
      session P i f x) from this.congr ((future P f (positive hx)).mono (congrArg (_ - ·)))
  refine .isolated (j := (i, P)) ?_ ?_ ?_
  · simpa only [Finset.card_product, Nat.cast_mul] using
      ((tiles_card (x 0)).mul (K.const_bd _)).modt
  · intro a _ ne
    obtain ⟨B, e⟩ := Ev.exists_const (a.2 : ℋ Probe)
    suffices K.Negl (session B a.1 f x) from this.congr (e.mono fun h => by rw [h])
    by_contra h
    have s := clear_session hf hw ha (by simpa using Scale.Bd.zero) h
    refine Ev.not_iff.mp ne ?_
    evt [s.det _ _ hx, e] with he e
    exact Prod.ext (add_right_cancel he.1).symm (e.trans he.2.symm)
  · exact fun hi => session_by _ _ hf x hw fun h =>
      Ev.not_iff.mp hi (by simpa using mem_tiles_of_dom h)

/-! ## Cheap representative at zero input

On the bus and at the detectors, by clearance, we can replace each
session by just its tail. But the tail is cheap by `DarkOK.nominal`.
-/

omit [Facts] in
lemma good_zero : Good 0 := View.Band.zero

lemma tail_session (P : Probe) (i : ℋ ℤ) (x : ℋ (X 4)) :
    Ev (tail P i x =
      Real.smoothTransition (clock i (x 0) - probeEnd + 2) • session P i 0 x) := by
  by_cases ht : Ev (0 ≤ clock i (x 0))
  · evt [future P 0 ht] with he
    rw [he]; rfl
  · evt [Ev.not_iff.mpr ht, (ProbeGeometry.flight P).late 2] with ht hl
    rw [tail, Real.smoothTransition.zero_of_nonpos (by linarith only [ht, hl]),
      zero_smul, zero_smul]

lemma tail_negl (h : K.Negl (session P i 0 x)) : K.Negl (tail P i x) := by
  intro b
  apply (h b).mono_left
  evt [tail_session P i x] with he
  rw [he, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

lemma dark_band : Ωw.Band root eps0 (-1.8 * b) darkWave := by
  unfold darkWave
  apply tile_band
  intro i
  simpa only [Finset.sum_fn] using View.Band.sum (a := fun P => tail P i) Finset.univ
    (fun _ _ => (DarkOK.nominal _ _).restrict bigger)

lemma dark_regroup (hx : Ωw.has x) :
    K.Negl (darkWave x - ∑ i ∈ tiles (x 0), ∑ P, tail P i x) := by
  have h (j : ℋ ℤ) : ByEpoch Ωw j (∑ P, tail P j) := by
    intro y hy hn
    simp only [Finset.sum_apply]
    apply Scale.Negl.fsum
    exact fun _ => tail_negl (session_by _ _ good_zero y hy hn)
  simpa only [Finset.sum_apply] using! tile_eq (f := fun j => ∑ P, tail P j) h hx

lemma dark_null (D : View K (X 4))
    (hs : ∀ y : ℋ (X 4), D.has y → Ωw.has y)
    (ha : ∀ y : ℋ (X 4), D.has y → Away y)
    (hl : ∀ (y : ℋ (X 4)), D.has y → ∀ (x : ℋ (X 4)), K.Bd (-1) (x - y) →
      ∀ (i : ℋ ℤ) (P : Probe), ProbeSpace P i (clock i (x 0)) y →
        Ev (probeEnd - 1 ≤ clock i (x 0))) :
    D.bare.Null (wave 0 - darkWave) := by
  refine Del.Stitch.vanish D ((light good_zero).band.cap.sub dark_band.cap) hs ?_
  intro y hy x hx h
  refine (regroup good_zero hx).trans (.trans ?_ (dark_regroup hx).symm)
  simp only [← Finset.sum_sub_distrib]
  apply Scale.Negl.hsum (tiles_card _).modt
  intro i _
  apply Scale.Negl.fsum
  intro P
  by_cases hn : K.Negl (session P i 0 x)
  · exact hn.sub (tail_negl hn)
  have ht := hl y hy x h i P (clear_session good_zero hx (ha y hy) h hn)
  apply Scale.Negl.zero.congr
  evt [tail_session P i x, ht] with he ht
  rw [he, Real.smoothTransition.one_of_one_le (by linarith only [ht]), one_smul, sub_self]

lemma bus_null : (waveLocus busView).Null (wave 0 - darkWave) := by
  refine dark_null (waveLocus busView) (fun _ h => h.1)
    (fun _ h => SensorSpace.away (.inr (.inl h.2)) false) ?_
  intro y hy x _ i P s
  obtain ⟨_, hc, hb⟩ := Scale.not_lo_iff.mp (s.bus hy.2)
  evt [under_one hb hc] with ht
  linarith only [(abs_lt.mp ht).1]

lemma det_null (k : ℋ ℤ) (A : ℋ Probe) : (detView k A).Null (wave 0 - darkWave) := by
  refine dark_null (detView k A) (fun _ hy => (det_sub _ _ _ hy).1)
    (fun _ hy => SensorSpace.det _ _ _ hy false) ?_
  intro y hy x h i P s
  refine late (A := A) ?_
  change K.Bd _ _ at hy ⊢
  refine ((h.mono (by rates)).add hy).congr ?_
  evt [s.det _ _ hy] with he
  rw [he.1]; abel

/-! ## Detector readings -/

def reading [Cur] (f : LF) (i : ℤ) : Probe → Bool → ℂ :=
  fun P k => sensor i P k (wave f)

lemma at_det (hf : Good f) (i : ℋ ℤ) (A : ℋ Probe) :
    (detView i A).Band root 0.051 200000 (wave f) :=
  ((light hf).band.restrict (det_sub _ _)).widen (by rates)

lemma read_low {d : ℝ}
    (h : ∀ P : Probe, (detView i P).Band root 0.051 d (wave f)) :
    K.Bd (d + 20001) (reading f i) := by
  unfold reading
  refine Scale.Bd.pi (fun P => Scale.Bd.pi (fun k => ?_))
  refine ((Sensor.law _ _ _).low (h P).cap (h P).low).mono ?_
  have := Facts.ladder
  price only [abs_lt.mp s_close]

lemma reading_bd (hf : Good f) (i : ℋ ℤ) : K.Bd 300000 (reading f i) :=
  (read_low (fun _ => at_det hf _ _)).mono (by norm_num)

lemma reading_zero (i : ℋ ℤ) : K.Bd (-1.79*b) (reading 0 i) := by
  refine (read_low (d := -1.8*b) ?_).mono (by rates)
  intro P
  refine ((dark_band.restrict (det_sub _ _)).widen (by rates)).of_null ?_
  simpa only [Pi.sub_apply, neg_sub] using! (det_null i P).neg

lemma reading_plot {u : ℋ (ℝ → LF)} (hu : ∀ t : ℋ ℝ, K.Bd 0 t → Good (u t))
    (hp : lfView.Plot .arc u) (i : ℋ ℤ) :
    K.Plot .arc (fun t => reading (u t) i) := by
  unfold reading
  refine Scale.Plot.pi (f := fun P t k => sensor i P k (wave (u t))) (fun P => ?_)
  refine Scale.Plot.pi (f := fun k t => sensor i P k (wave (u t))) (fun k => ?_)
  exact (Sensor.law i P k).plot (f := fun t => wave (u t))
    (fun t ht => (at_det (hu _ ht) _ _).lower (Nat.zero_le _))
    (fun x hx => wave_plot hu hp _ (det_sub _ _ _ hx).1)

lemma reading_sync {τ : RefTime} (hf : Good f) (hf' : Good f') (he : τ.Agrees lfView f f') :
    τ.Sync (reading f) (reading f') := by
  intro i hi b
  refine Scale.Bd.pi (fun P => Scale.Bd.pi (fun k => ?_))
  exact (Sensor.law i P k).sync τ.epochs (at_det hf _ _).cap (at_det hf' _ _).cap
    (fun x hx => wave_sync hf hf' he _ (det_sub _ _ _ hx).1 (known hi hx)) b

lemma pair_cap (hf : Good f) (P : Probe) (i : ℋ ℤ) :
    (detView (i + probeLag) P).Cap 0.051 (pair P i f) := by
  have h (p : Bool) := (((FlightOK.long P p i hf).light.band.restrict
    (det_after i P p)).widen (show eps0 ≤ 0.051 by rates)).cap
  exact (h false).add (h true)

/-- Sensor applied to the pair agrees with the reading: use `unique`
and the agreement property at shift zero. -/
lemma read_pair (hf : Good f) (P : Probe) (i : ℋ ℤ) (k : Bool) :
    K.Negl (sensor (i + probeLag) P k (pair P i f) - reading f (i + probeLag) P k) := by
  have h := (Sensor.law (i + probeLag) P k).sync 0 (g := pair P i f) (at_det hf _ _).cap
  simp only [add_zero, mark_zero, X.cons_zero_zero] at h
  exact (h (pair_cap hf P i) (fun _ => unique hf)).symm

/-! ## Feeding in the LF prescription -/

abbrev Box (h : ℋ TenF) := Ω.Band 0 1 (-10) h

variable {h h' : ℋ TenF} {τ : RefTime} {u : ℋ (ℝ → TenF)}

lemma box_args (hh : waveArgs.good h) : Box h := by
  change Ω.Band _ _ _ _ at hh
  exact hh.mono le_rfl (by norm_num) (by rates)

lemma box_good (hh : Box h) : Good (lowLF h) :=
  ((LFKit.lowLF_rough hh le_rfl).restrict View.of_sub_all).grow (by norm_num)

lemma box_sync (hh : Box h) (hh' : Box h') (he : τ.Agrees Ω h h') :
    τ.Agrees lfView (lowLF h) (lowLF h') :=
  (LFKit.lowLF_agrees hh hh' he).mono (fun _ _ => trivial)

lemma box_plot (hu : ∀ t : ℋ ℝ, K.Bd 0 t → Box (u t)) (hp : Ω.Plot .arc u) :
    lfView.Plot .arc (fun t => lowLF (u t)) :=
  fun _ _ => LFKit.lowLF_plot hu hp _ trivial

lemma waveQ_plot (hu : ∀ t : ℋ ℝ, K.Bd 0 t → Box (u t)) (hp : Ω.Plot .arc u) :
    Ωw.Plot .arc (fun t => waveQ (u t)) :=
  wave_plot (u := fun t => lowLF (u t)) (fun _ ht => box_good (hu _ ht)) (box_plot hu hp)

lemma waveQ_regular : Regular waveArgs payloadRange waveQ where
  good hh := payload (box_good (box_args hh))
  agrees _ hh hh' he :=
    wave_sync (box_good (box_args hh)) (box_good (box_args hh'))
      (box_sync (box_args hh) (box_args hh') he)
  plot hu hp := waveQ_plot (fun _ ht => box_args (hu _ ht)) hp

lemma waveQ_solves {d : ℋ LowDrive} (hh : waveArgs.good h) (hd : LowDrive.Good b d) :
    Ω.Null (shortfall albumQ (lowLF h, d) (waveQ h)) :=
  solves (u := (lowLF h, d)) ⟨box_good (box_args hh),
    fun _ hj _ => (hd _ hj _).mono le_rfl (by rates)⟩

lemma sample_plot (hu : ∀ t : ℋ ℝ, K.Bd 0 t → Box (u t)) (hp : Ω.Plot .arc u)
    (i : ℋ ℤ) : K.Plot .arc (fun t => sampleQ (u t) i) :=
  reading_plot (u := fun t => lowLF (u t)) (fun _ ht => box_good (hu _ ht)) (box_plot hu hp) i

/-! ## Sharp estimates from arcs

Apply the general power-ball estimates of `Fifth.Plot.On`:
* sharpen wave darkness and detector smallness via Lipschitz;
* on clean inputs show unit readings almost linear (quadratic error
  from comparing against a linear chord).
-/

abbrev Thin (h : ℋ TenF) := Ω.Band 0 1 (-v) h

abbrev inBall := Ω.ball (Ten ℝ) 0 1
abbrev outBall := K.ball (Probe → Bool → ℂ)

lemma sample_on (i : ℋ ℤ) :
    inBall.On outBall (-10) 300000 (fun h => sampleQ h i) where
  bd h := reading_bd (box_good h) i
  plot hh := (sample_plot hh.bd (View.of_ball_plot hh.plot rfl) i).ball

lemma reading_on (i : ℋ ℤ) :
    (lfView.ball _ 0 z).On outBall (-1.008) 300000 (fun l => reading l i) where
  bd h := reading_bd h _
  plot hh := (reading_plot hh.bd (View.of_ball_plot hh.plot rfl) i).ball

lemma wave_on :
    inBall.On (Ωw.ball _ root eps0) (-10) 200000 waveQ where
  bd h := (light (box_good h)).band
  plot hh := (waveQ_plot hh.bd (View.of_ball_plot hh.plot rfl)).ball_n root rfl
    (Sat.ev _) Del.Stitch.regular (fun _ ht => (light (box_good (hh.bd _ ht))).band.cap)

omit [Facts] in
lemma clean_wide (hh : Clean h) : Ω.Band 0 1 0 h :=
  hh.band.mono (Nat.zero_le _) (by norm_num) le_rfl

omit [Facts] in
lemma tiny (hh : Clean h) : Thin (planGain⁻¹ • h) := by
  simpa only [add_zero] using! (clean_wide hh).const_smul inv_planGain

lemma sample_zero (i : ℋ ℤ) : K.Bd (-1.79*b) (sampleQ 0 i) := by
  change K.Bd _ (reading (lowLF 0) i)
  apply (reading_zero i).congr
  evt [LFKit.lowLF_zero] with e
  rw [e]

lemma sample_sharp (hh : Thin h) (i : ℋ ℤ) : K.Bd (-v + 400000) (sampleQ h i) := by
  have hd : outBall.Bd (-v + 400000) (sampleQ h i - sampleQ 0 i) :=
    ((sample_on i).lip_zero (q := -v) hh (by rates)).mono (by linarith only)
  simpa using! hd.add ((sample_zero i).mono (by rates))

-- Bigger input ball on rescaling; this is what gives almost linearity.

lemma unit_on (i : ℋ ℤ) :
    inBall.On outBall (-10 - -v) (v + 300000) (fun h => unitSample h i) :=
  ((sample_on (i + probeLag)).pre_smul inv_planGain).smul planGain_mag.bd

lemma unit_zero (i : ℋ ℤ) : K.Bd (-0.46) (unitSample 0 i) := by
  simp only [unitSample, smul_zero]
  exact (planGain_mag.bd.smul (sample_zero _)).mono (by rates)

lemma wave_sharp (hh : Thin h) :
    Ωw.Band root eps0 (-uBudget + 1e6) (waveQ h - wave 0) := by
  refine ((wave_on.lip_zero (q := -v) hh (by rates)).mono (by rates)).congr ?_
  evt [LFKit.lowLF_zero] with e
  simp only [waveQ, e]

public theorem moves : QMoves where
  album := album.1
  tint := album.2
  regular := waveQ_regular
  solves := waveQ_solves
  sample_eq := Ev.all (fun _ _ _ _ => rfl)
  bus {h} _ hh := by
    refine ⟨waveQ h - wave 0 + darkWave,
      (wave_sharp (SharpTest.coarse hh)).add (dark_band.grow (by rates)), ?_⟩
    simp only [sub_add_eq_sub_sub, sub_sub_cancel]
    exact ⟨bus_null, det_null⟩

/-! ## Measurement -/

/-- Actually read on the nonlinear LF prescription; measurement theorem
needs readings on a linearized LF prescription. Cheap switch by LF quadratic
error and Lipschitz for readings. -/
lemma quiet_lf (hh : Clean h) (i : ℋ ℤ) :
    Good (input h) ∧
      K.Bd (-v - 1) (reading (input h) i - sampleQ (planGain⁻¹ • h) i) := by
  have hd : -v ≤ -10 := by rates
  have hx := box_good ((tiny hh).grow hd)
  have hy : lfView.Band 0 z (2 * -v + 10)
      (input h - lowLF (planGain⁻¹ • h)) := by
    have hq := LFKit.lowLF_quadratic (tiny hh) hd
    refine ((hq.restrict View.of_sub_all).widen (by rates)).neg.congr ?_
    evt [LFKit.linLowLF_smul (clean_wide hh).cap planGain⁻¹] with he
    rw [he]
    exact funext (fun _ => neg_sub _ _)
  have hg : Good (input h) := by
    simpa using (hy.grow (by rates)).add hx
  exact ⟨hg, ((reading_on i).lip hg hx hy).mono (by rates)⟩

lemma quiet (hh : Clean h) (hq : K.Bd (-0.45) (unitSample h i)) (P : Probe) :
    Quiet P i h := by
  obtain ⟨hg, hd⟩ := quiet_lf hh (i + probeLag)
  have hs : K.Bd (-v - 0.45) (sampleQ (planGain⁻¹ • h) (i + probeLag)) :=
    (inv_planGain.smul hq).congr (Ev.all (planGain_cancel _))
  have hr : K.Bd (-v - 0.45) (reading (input h) (i + probeLag)) := by
    simpa using (hd.mono (by linarith only)).add hs
  intro k
  simpa using (read_pair hg P i k _).add ((hr.coord P).coord k)

public theorem sense (recover : Edge.Recovery) : SenseQ where
  bd hh i := (reading_bd (box_good hh) i).mono (by norm_num)
  sharp hh i := (sample_sharp hh.coarse i).mono (by rates)
  unit hh i := (planGain_mag.bd.smul (sample_sharp (tiny hh) (i + probeLag))).mono (by rates)
  plot := sample_plot
  sync hh hh' he := reading_sync (box_good hh) (box_good hh') (box_sync hh hh' he)
  add hh hh' i := (unit_on i).add_error (q := 0) (K.handles_ball _) (by rates) (by rates)
    (unit_zero i) (clean_wide hh) (clean_wide hh')
  smul hh hc i := (unit_on i).smul_error (q := 0) (K.handles_ball _) (by rates) (by rates)
    (unit_zero i) (clean_wide hh) hc
  triple i _ hh hq e lo hi sz P hp := by
    have ht : Ev ((aimQ P false).trip = true) := Ev.all (by simp [aimQ, hp])
    exact (ScreenKit.response (aims ..) (by decide)).triple ht i hh lo hi sz
      (le_max_left ..) (DarkOK.triple P i hp hh (quiet hh hq P) e lo hi sz)
  edge i _ hh hq s₁ s₂ :=
    recover _ _ hh (fun P hp => DarkOK.edge P i hp hh (quiet hh hq P) s₁ s₂)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Reduction
