module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Projection
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Studio
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Results
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Octave
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Deployment
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Report
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Receipt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Credentials
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Daylight: from studio to Main receipts

Vary the address (aperture data paired with a choice of ignition)
and take also variations of the Main emission in coupon directions.
This file goes from the `Studio` and its greeting to the `Sun` with
its warranties. The greeting allows trial ink and also gets us
through writing: we already earn memory credentials there. We
_can_ rely on this to get the cohort receipts for postactivation,
even though we also use those receipts here to proceed further.

We use GT daybreak on the **complete** studio fax. In contrast,
the late assay clips to erase the prefix of the computation;
it doesn't ask that the prefix would in isolation have through-join
smoothness.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField Set CapsuleExposure RegularStages Activation WakeConstruction
open scoped FastCol

/-! ## Writing -/

namespace Studio

section

variable [Scale] [p : Params] [Width] [Coupon] [Coins]
  [Screens] [Activation.Script] [Palette] [Studio]

class Stroke : Prop where
  inked {x} : Ready x → Palette.run.Ok (ink x)
  awake {x} : Ready x → Awake x.2 (swatch x).2
  paints {x} : Ready x → ∀ c, Dose (Coins.bid c) (tint x c).2
  cool {x} : Ready x → ‖(swatch x).1‖ ≤ vt (-1)
  coolDot {x} : Ready x → ∀ c, ‖(tint x c).1‖ ≤ vt (-1)

variable [Gates] [Greeting] [Paid] [SmallCoins]

omit [Activation.Script] in
private lemma paint_ok {x} (hx : Ready x) : Palette.run.Ok (ink x) := by
  rw [ink, ← Greeting.emblem]
  refine Paid.ok Greeting.waved ⟨fun t _ => ?_, ?_⟩ ?_
  · change ‖SmTime.trace 0 t‖ ≤ _
    simp
    exact (Real.exp_pos _).le
  · change ‖(1 : 𝓡) - 1‖ ≤ _
    rw [sub_self, norm_zero]
    exact (Real.exp_pos _).le
  · refine le_trans (b := 1) ?_ (by norm_num)
    exact (col_lt zero_le_one (by rw [norm_cmag, norm_one]; exact hx.faint)).le

variable [Awards] [HarmonicTransfer.FarApart]

private lemma paint_dot {x} (hx : Ready x) (c) :
    Dose (Coins.bid c) (tint x c).2 ∧ ‖(tint x c).1‖ ≤ vt (-1) := by
  let y := Palette.run.run ((ink x), (0, 0, Coins.bid c))
  have play : Palette.run.At ⦗.rest sunrise, .rest wand, (x.2, Coins.bid c)⦘ ⦗y.l, y.r⦘ :=
    ⟨paint_ok hx, rfl⟩
  obtain ⟨a, b⟩ := Awards.tune play rfl
    (fun t _ => by change SmTime.trace 0 t = 0; simp) rfl
    ((SmallCoins.bid c).le.trans (Real.one_le_exp (p.B_pos _).le))
  exact ⟨a, b.trans (by trop)⟩

private lemma paint : Stroke where
  inked := paint_ok
  awake hx := Awards.awake (paint_ok hx)
  paints hx c := (paint_dot hx c).1
  coolDot hx c := (paint_dot hx c).2
  cool hx := by
    rw [← SmTime.norm_trace]
    refine MCad.norm_le (fun t => (Paid.light (paint_ok hx) t).trans ?_)
    unfold weather rate
    split <;> trop

end

theorem strokeStep :
    WStep (HarmonicTransfer.FarApart Greeting SmallCoins Paid Awards Pillar Voucher)
      (Stroke : Taps) := by
  filter_upwards
  intros
  obtain ⟨c⟩ := Voucher.inhabited
  have : Stroke := paint
  exact ⟨this, c, _, Stroke.paints Ready.start c⟩

end Studio

/-! ## Studio chord payout

Along a move, integrate the coupon push in Fax, **before**
aperture measurement. By plugging the candidate paths,
scaling in the Arrow calculus. -/

section

variable [Scale]
variable {A B : VS} {s : 𝓡}

private abbrev span := Icc (0 : 𝓡) 1

private structure Track (A : VS) (s : 𝓡) (x d : 𝓡 → A.X) : Prop where
  ni : NearlyInternalOn x span
  ni_dot : NearlyInternalOn d span
  slope {a} : a ∈ span → HasDerivWithinAt x (s • d a) span a

private theorem Track.line (x : 𝓡 → A.X) (p d : A.X)
    (hx : ∀ a ∈ span, x a = p + (a * s) • d) :
    Track A s x (fun _ => d) := by
  refine ⟨?_, .const _, fun {a} ha => ?_⟩
  · exact ((NearlyInternalOn.const p).add
      ((NearlyInternalOn.id.mul (.const s)).smul (.const d))).congr
      (fun _ ht => hx _ ht)
  · have h : HasDerivAt (fun a => p + (a * s) • d) (s • d) a := by
      simpa using ((((hasDerivAt_id' a).mul_const s).smul_const d).const_add p)
    exact h.hasDerivWithinAt.congr hx (hx a ha)

variable {x d : 𝓡 → A.X}

private theorem Track.run {f : A ⇝ B} {L} (hf : f.Reg L)
    (h : Track A s x d) (hx : ∀ a ∈ span, f.Ok (x a)) :
    Track B s (fun a => f.out (x a)) (fun a => f.push (x a) (d a)) := by
  refine ⟨hf.ni.comp h.ni hx, hf.ni_push.comp (h.ni.prod h.ni_dot) ?_, ?_⟩
  · exact fun a ha => hx a ha
  · intro a ha
    rw [hf.push (hx a ha), ← map_smul]
    exact (hf.hasFDerivAt (hx a ha)).comp_hasDerivWithinAt a (h.slope ha)

private theorem Track.add {y e : 𝓡 → A.X}
    (h : Track A s x d) (k : Track A s y e) :
    Track A s (fun a => x a + y a) (fun a => d a + e a) :=
  ⟨h.ni.add k.ni, h.ni_dot.add k.ni_dot,
    fun ha => by rw [smul_add]; exact (h.slope ha).add (k.slope ha)⟩

private theorem Track.both {y e : 𝓡 → B.X}
    (h : Track A s x d) (k : Track B s y e) :
    Track (A ×ₚ B) s (fun a => (x a, y a)) (fun a => (d a, e a)) :=
  ⟨h.ni.prod k.ni, h.ni_dot.prod k.ni_dot,
    fun ha => (h.slope ha).prodMk (k.slope ha)⟩

private theorem Track.integrates (h : Track A s x d) :
    x 1 - x 0 = s • intervalIntegral 0 1 d := by
  have hs : uIcc (0 : 𝓡) 1 = span := uIcc_of_le zero_le_one
  rw [← intervalIntegral_smul, intervalIntegral_eq_sub (F := x)]
  · rw [hs]; exact h.ni
  · rw [hs]; exact fun _ => h.slope
  · rw [hs]; exact h.ni_dot

end

namespace Studio

section
open StableCascade

variable [Scale] [p : Params]
variable [Width] [Repinning.Base] [Coupon] [Coins] [FarApart] [Pillar] [SmallCoins]
  [Slate] [AmbientField.StageMaps] [Vacuum] [Studio]
  [Screens] [Palette] [Engine] [Opened]

private theorem live_integrates
    {fa fp fe : ℝ}
    (ha : AmbientField.StageMaps.main.Reg fa)
    (hp : Palette.run.Reg fp)
    (he : Engine.run.Reg fe)
    {x : Address} (hx : Ready x)
    (c : Coupon.Code) {s : 𝓡} (hs : ‖s‖ ≤ first) :
    NearlyInternalOn (fun a => liveDot (shift x c (a * s)) c) (Icc 0 1) ∧
    live (shift x c s) - live x =
      s • intervalIntegral 0 1 (fun a => liveDot (shift x c (a * s)) c) := by
  let y := fun a => shift x c (a * s)
  have hy : ∀ a ∈ span, Ready (y a) := fun _ ha => hx.along c hs ha

  have hf : Track AmbientField.WEnv s (fun a => env (y a).1) (fun a => envDot (y a).1 c) := by
    have t : Track (FrameRegistration.Feed ×ₚ AmbientField.Wall) s
      (fun a => toSky (y a).1) (fun _ => (draft c, 0)) := by
      refine Track.line _ (toSky x.1) _ (fun a ha => Prod.ext ?_ ?_)
      · exact Slate.shift hx.pack (hy a ha).pack
      · change (0 : AmbientField.Wall.X) = 0 + (a * s) • 0
        simp
    exact t.run ha.snd
      (fun a h => ⟨Vacuum.main_ok (hy a h).pack, trivial⟩)

  have ti : Track (CapsuleExposure.Sky ×ₚ Qty .data ×ₚ WakeConstruction.Cue) s (fun a => ink (y a))
      (fun _ => (0, 0, Coins.bid c)) := by
    refine Track.line _ (ink x) _ (fun a _ => Prod.ext ?_ (Prod.ext ?_ rfl))
    · change sunrise = sunrise + (a * s) • 0; simp
    · change wand = wand + (a * s) • 0; simp
  have m : Track Wake s (fun a => (swatch (y a)).2) (fun a => (tint (y a) c).2) :=
    ti.run hp.snd (fun _ h => ⟨Opened.inked (hy _ h), trivial⟩)
  have q : Track Fax s (fun a => (swatch (y a)).1) (fun a => (tint (y a) c).1) :=
    ti.run hp.fst (fun _ h => ⟨Opened.inked (hy _ h), trivial⟩)
  have r : Track Fax s (fun a =>
      (swatch (y a)).1 + Engine.run.out (fill (y a))) (fun a => liveDot (y a) c) :=
    q.add ((m.both hf).run he (fun _ h => Opened.filled (hy _ h)))
  have e : y 1 = shift x c s := by unfold y; rw [one_mul]
  have f : y 0 = x := by simp [y, shift]
  refine ⟨r.ni_dot, ?_⟩
  -- the fixed emission cancels
  unfold live page
  rw [add_assoc, add_assoc (enter + flash), add_sub_add_left_eq_sub, ← e]
  simpa only [f] using r.integrates

end

/-! ## Combining early and late receipts -/

section

open StableCascade Ports
variable [Scale] [p : Params]

/-- Report in the early window. -/
structure Prelude (f : Fax.X) (A : ℝ) : Prop where
  fee : ‖f‖ ≤ A
  window : EqOn (screen f) 0 (Ico 0.13 0.18)ᶜ

def After (f : Fax.X) : Prop :=
  EqOn (screen f) 0 (Iio 0.18)

lemma after_timed {f} (h : ∀ {t}, t ∉ Ico 0.18 Age.last → SmTime.trace f t = 0) : After f :=
  fun _ ht => dark (h (fun k => ht.not_ge k.1))

namespace Prelude

variable {f g : Fax.X} {A B : ℝ}

theorem add (hf : Prelude f A) (hg : Prelude g A) : Prelude (f + g) A := by
  refine ⟨(IsUltrametricDist.norm_add_le_max ..).trans (max_le hf.fee hg.fee), ?_⟩
  intro t ht
  rw [screen_add, Pi.add_apply, hf.window ht, hg.window ht, Pi.zero_apply, add_zero]

theorem mono (hf : Prelude f A) (h : A ≤ B) : Prelude f B :=
  ⟨hf.fee.trans h, hf.window⟩

lemma of_timed {a b} (h : ∀ {t}, t ∉ Ico a b → SmTime.trace f t = 0)
    (ha : 0.13 ≤ a) (hb : b ≤ 0.18) (fee : ‖f‖ ≤ A) : Prelude f A :=
  ⟨fee, fun _ ht => dark (h (fun k => ht ⟨ha.trans k.1, k.2.trans_le hb⟩))⟩

lemma before (hf : Prelude f A) (hg : After g) :
    EqOn (screen (f + g)) 0 (Ico 0 0.13) := by
  intro t ht
  rw [screen_add, Pi.add_apply, hf.window (fun k => ht.2.not_ge k.1),
    hg (ht.2.trans (by norm_num)), Pi.zero_apply, add_zero]

lemma post {t : Tick} (hf : Prelude f A) (ht : 0.18 ≤ t) :
    screen (f + g) t = screen g t := by
  rw [screen_add, Pi.add_apply, hf.window (fun k => k.2.not_ge ht), Pi.zero_apply, zero_add]

variable [Return.Baseline] {m : 𝓡}

lemma lasts (hf : Prelude f A) (h : FinalLip m g) : FinalLip m (f + g) := by
  obtain ⟨b, d, h⟩ := h
  refine ⟨b, fun t ht z => ?_, h⟩
  rw [post hf ht.1]
  exact d t ht z

lemma clear {d b} (hf : Prelude f A) (hg : After g)
    (h : Post g b A ∧ Late d m g b A) :
    ClearDay d m (f + g) b A := by
  obtain ⟨p, c, w, s⟩ := h
  refine ⟨?_, ?_, c, ?_, s⟩
  · intro t ht x _
    rw [screen_add, Pi.add_apply, hg ht.2, Pi.zero_apply, add_zero]
    exact (norm_screen ..).trans hf.fee
  · intro t ht x h
    rw [post hf ht.1]
    exact p t ht x h
  · intro t ht z
    rw [post hf ht.1]
    exact w t ht z

end Prelude
end

/-! ## Assembly -/

section

wvariable Stroke Aura.Coda

private lemma preludeDot {x} (hx : Ready x) (c) :
    Prelude (tint x c).1 (vt (-1)) := by
  have run : Palette.run.At (ink x, 0, 0, Coins.bid c) _ := ⟨Stroke.inked hx, rfl⟩
  exact Prelude.of_timed (Aura.Coda.writer run).vel (by norm_num) le_rfl (Stroke.coolDot hx c)

wvariable Greeting Award Aura.Clipped HarmonicTransfer.FarApart

private lemma prelude {x} (hx : Ready x) :
    Prelude (page x) (vt (-1)) := by
  obtain ⟨j, a, a'⟩ := Greeting.entered
  obtain ⟨s, k, b, b'⟩ := Greeting.flashed
  have enter : (Gates.enter .early).At (.rest (sunrise, j)) _ := ⟨a, rfl⟩
  have flash : (Gates.flash .early s).At (.rest (sunrise, k)) _ := ⟨b, rfl⟩
  have write : Palette.run.At (.rest (ink x)) _ := ⟨Stroke.inked hx, rfl⟩
  rw [page, ← a', ← b']
  refine Prelude.add (Prelude.add ?_ ?_) ?_
  · exact Prelude.of_timed (Aura.Clipped.main enter).val (by norm_num) (by norm_num)
      ((Award.enter a).norm.trans (by trop))
  · exact Prelude.of_timed (Aura.Clipped.mainFlash flash).val (by norm_num) (by norm_num)
      ((Award.flash b).norm.trans (by trop))
  · exact Prelude.of_timed (Aura.Coda.writer write).val (by norm_num) le_rfl (Stroke.cool hx)

end

section

wvariable Opened Pace

private lemma after {x} (hx : Ready x) :
    After (Engine.run.out (fill x)) := by
  have run : Engine.run.At (.rest (fill x)) _ := ⟨Opened.filled hx, rfl⟩
  exact after_timed (Pace.timed run).val

private lemma afterDot {x} (hx : Ready x) (d) :
    After (Engine.run.push (fill x) d) := by
  have run : Engine.run.At (fill x, d) _ := ⟨Opened.filled hx, rfl⟩
  exact after_timed (Pace.timed run).vel

end

section
open Tests

wvariable Octave Cuts.Gates Cuts.OK

private lemma halfday : Marker.level ≤ tb.col := by
  have v := moderate_tv
  rw [Octave.level, ← Cuts.Gates.i, ← Cuts.Gates.v]
  have a : ti.col ≤ tv.col := moderate_ti.col_le v ti_lt_tv.le
  have b : tv.col ≤ tb.col := v.col_le moderate_tb tv_lt_tb.le
  linarith

end

section

wvariable Opened Greeting Aura.MainLight

-- Two spatial warranties we use: air regularity for travel
-- and clearance to recover clip regularity.
private lemma spatial {x} (hx : Ready x) :
    AmbientField.Blend (live x) ∧ CavityDisplay.Glows (live x) := by
  obtain ⟨_, a, a'⟩ := Greeting.entered
  obtain ⟨_, _, b, b'⟩ := Greeting.flashed
  rw [live, page, ← a', ← b']
  exact Aura.MainLight.lit a b (Opened.inked hx) (Opened.filled hx)

end

theorem sunlightStep :
    WStep (Greeting Stroke Award Aura.Clipped Aura.Coda HarmonicTransfer.FarApart Pace
      Aura.MainLight ExchangeMoments.Serene Octave Tests.Cuts.Gates Tests.Cuts.OK
      Cohort Pillar SmallCoins Slate Vacuum Cheap AmbientField.Stage)
      (Opened Sun Offering Sunfare Radiance : Sunlight) := by
  filter_upwards
  intros
  have op : Opened := ⟨Stroke.inked, fun hx => Cohort.ok hx (Stroke.awake hx)⟩
  let : Sun := ⟨live, liveDot⟩
  have breeze {x} (hx : Ready x) : ‖live x‖ ≤ CascadeTransport.breezeCap :=
    (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((prelude hx).fee.trans (by trop)) (Pace.fee (Opened.filled hx)))
  have fare : Sunfare := {
    clear := fun hx => (spatial hx).1
    breeze := breeze
    before := fun hx => (prelude hx).before (after hx)
  }
  have rad : Radiance := ⟨fun hx => (spatial hx).2⟩
  refine ⟨op, inferInstance, ⟨rfl, rfl⟩, fare, rad, ?_⟩
  constructor
  · intro x hx
    have trio : Aura.Trio sunrise enter flash (swatch x).1 (swatch x).2 :=
      ⟨⟨Greeting.entered, Greeting.flashed⟩, ⟨_, Opened.inked hx, rfl⟩⟩
    have dawn := ExchangeMoments.Serene.main hx.pack trio (Opened.filled hx) _ halfday
    have v := Cohort.view hx (Stroke.awake hx)
    exact ⟨dawn, (prelude hx).lasts v.2⟩
  · have v := Cohort.center Ready.start (Stroke.awake Ready.start)
    exact ((prelude Ready.start).mono (by trop)).clear (after Ready.start) v
  · intro c x hx
    exact ((preludeDot hx c).mono (by trop)).clear (afterDot hx _)
      (Cohort.coupon c hx (Stroke.awake hx) (Stroke.paints hx c))
  · intro c x s hx hs
    have h := live_integrates AmbientField.Stage.mainReg Cheap.reg Pace.reg hx c hs
    exact ⟨h.1, h.2⟩

end Studio

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
