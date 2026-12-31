module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChangeInIncidentPotentials
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Incident.IncidentStation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Protocol
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Widths
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Incident fields for the feedback calculation

Proofs of the interfaces in Air and Change:

* Archive records (all stages).
* Sampling for both the long flight (packets) and the impulse (fields).
* Short solver: the change in incident fields and the verification
  of station widths and neck feedback estimates; report of the regular
  return.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Incident

open Analysis.AsymptoticField Slot Set
open Real (exp)
open Function (uncurry)
open scoped Matrix Matrix.Norms.Elementwise FastCol

/-!
## Archive law for incident records
-/

section
open Match ChamberSolution

section
variable [Scale] [Params] [EmissionCurve] [EmissionCurve.Props] [FarApart]
variable [VJet.ColPotential] [VJet.ColFunctions]

theorem Profile.stream {d} (m : Profile d) {I J} (h : I ⊆ J)
    (hg : RegularOn (uncurry m.φ) (J ×ˢ univ)) : Stream I m.φ := by
  have reg : RegularOn (swell m.φ) (base I ×ˢ univ) := by
    have atTime : RegularOn (fun p => (p.1.1, p.2))
      (base I ×ˢ (univ : Set AsymptoticVector3)) := by fun_prop
    have this := (hg.prod (regularOn_vel hg)).comp atTime (fun _ hp => ⟨h hp.1.1, trivial⟩)
    exact this
  refine ⟨reg, reg.mono ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.1, trivial⟩
  · rintro p x ⟨⟨q, y⟩, ⟨_, hy⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine m.harmonic ?_ q.1
    change |y 2 - 0| < EmissionCurve.width at hy
    rw [sub_zero] at hy
    exact (norm_le_norm_of_abs_le_abs (hy.le.trans (le_abs_self _))).trans_lt (by tfast)

end

variable [Scale] {φ : 𝓡 → AsymptoticVector3 → 𝓡} {t : 𝓡}

theorem spate_zero (h : φ t = 0) (x) : spate φ t x = 0 := by
  rw [spate, h, show (0 : AsymptoticVector3 → 𝓡) = fun _ => 0 from rfl, cgrad_const]
  rfl

open ThroughLayer

variable [Params] [VJet.ColPotential] {d : ℕ}

theorem change_spate {y : Slow d} (hy : y.OK) (t x) :
    spate y.veil t x =
      freezeSpeed t • spate y.veil (ThroughLayer.freeze t) x + spate (y.change .full) t x := by
  have h (u) : Regular (y.veil u) := regular_slice _ _ _
  let a := freezeSpeed t
  have e : y.change .full t = fun x => y.veil t x - a • y.veil (ThroughLayer.freeze t) x := by
    funext x
    rw [Slow.veil, Profile.φ_of_regular (slow_early_germ hy (early_freeze t)).eq_of_nhds]
    show lumL x (_ - a • _) + _ = _
    rw [map_sub, map_smul, sub_add_eq_add_sub]
    rfl
  have h₁ := (h t).regAt (x := x) Filter.univ_mem
  have h₂ := (h (ThroughLayer.freeze t)).regAt (x := x) Filter.univ_mem
  rw [spate, spate, spate, e,
    h₁.cgrad_sub ((RegularAt.const _).smul h₂), cgrad_smul_post]
  exact (add_sub_cancel (a • spate y.veil (ThroughLayer.freeze t) x) _).symm

theorem trial_spate (y : Trial d) (t x) :
    spate y.veil t x = spate y.slow.veil t x + spate y.fast.veil t x := by
  have h : Regular (y.slow.veil t) := regular_slice _ _ _
  have k : Regular (y.fast.veil t) := regular_slice _ _ _
  have e : y.veil t = fun x => y.slow.veil t x + y.fast.veil t x := funext fun _ => veil_add ..
  rw [spate, e]
  exact Prod.ext rfl ((h.regAt Filter.univ_mem).cgrad_add (k.regAt Filter.univ_mem))

variable [VJet.ColFunctions] [FarApart] [EmissionCurve] [EmissionCurve.Props]

theorem streamLaw : StreamLaw where
  slow {d I y} h :=
    (slow y).stream (subset_univ _)
      (Profile.regularOn_φ (regular_slow h).1 (regular_slow h).2)
  trial {d I y} h hI :=
    (whole y).stream hI
      (Profile.regularOn_φ (admissible_whole h).reg_j (admissible_whole h).reg_k)
  spate_slow_zero x h ht := spate_zero ((admissible_slow h).off ht) _
  spate_change := change_spate
  spate_trial := trial_spate
  spate_idle {d y t} x h ht := by
    have e : y.fast.veil t = 0 := by
      rw [Kick.veil]
      rcases ht with hz | ht
      · rw [hz]
        exact Profile.blank rfl rfl
      · have k := slot_le.mpr ht
        exact Profile.blank (h.fast.ret.early k) (h.fast.emit.early k)
    rw [trial_spate, spate_zero e, add_zero]

end

/-!
## Realization on the packet tile

Via scalar fields on the transposed tile with angular coordinate last.
Angular packets enjoy the same jet bounds without loss, including when
the permitted cap depends on the meridian point and on time.
-/

section
open FiberEquations EmissionCurve
open scoped FastPack

variable [Scale] [Params] [EmissionCurve] [VJet.ColPotential]
    {b : Tile (𝓡 × 𝓡)} {d : ℕ} {m : Profile d}

abbrev screen (b : Tile (𝓡 × 𝓡)) := b.sky.prod Tile.angular

theorem Records.represents (hf : Records (screen b) transposed m) (i : Air.Key) :
    Packet.Represents (i.get (airP b m)) (i.get (fields (screen b) transposed m)) := by
  rw [airP, Air.Key.via]
  refine TrigonometricField.Trig.represents Tile.dom_angular (hf.trig ⟨rfl, rfl, rfl, rfl⟩ ?_ i)
  rintro t ⟨p, a⟩ hp
  dsimp only
  rw [show (p, a) + t • (0, 1) = (p, a + t) by simp]
  exact ⟨hp.1, trivial⟩

theorem disc_airP {m : 𝓡 → Profile d}
    (hf : ∀ z, ‖z‖ < 1 → Records (screen b) transposed (m z))
    (hd : ∀ t, Disc (fun z => (m z).j t) ∧ Disc (fun z => (m z).k t)) :
    Disc (fun z => airP b (m z)) :=
  Air.Key.disc_of_get fun i => Packet.Represents.disc Tile.dom_angular
    (Records.disc hf hd i) (fun z hz => (hf z hz).represents i)

namespace Records

variable (hf : Records (screen b) transposed m)
include hf

theorem eval_key (i : Air.Key) {p} (hp : p ∈ b.sky.dom) (a) :
    Packet.eval p a (i.get (airP b m)) =
      i.get (sample m.φ p.1.1 p.1.2 a p.2) :=
  ((hf.represents i).eval_eq _ hp a).trans (hf.apply ⟨hp, trivial⟩ i)

theorem evalP {t x h} (hp : ((t, x), h) ∈ b.sky.dom) (a) :
    (airP b m).via (Packet.eval ((t, x), h) a) = sample m.φ t x a h := by
  refine Air.Key.ext fun i => ?_
  rw [Air.Key.via]
  exact hf.eval_key i hp a

theorem blankP (i : Air.Key) {p} (hp : p ∈ b.sky.dom) (h : m.φ p.1.1 = 0) (l) :
    i.get (airP b m) l p = 0 :=
  norm_le_zero_iff.mp ((hf.represents i).angular.bound hp
    (fun a => by rw [hf.eval_key i hp, sample_blank h, Air.Key.zero, norm_zero]) l)

variable [Props]

theorem periodicP (i : Air.Key) :
    Packet.ZPeriodic per (i.get (airP b m)) := by
  rintro l ⟨⟨t, x⟩, h⟩ hp hp'
  have e : ((t, x), h) + per • Frame.ez = ((t, x + per), h) := by
    simp [Frame.ez_prod, Frame.ez_base]
  rw [e] at hp' ⊢
  have ang := (hf.represents i).angular
  by_cases hl : l = Label.ofAngle (Label.m l)
  · rw [hl, ang.coeff _ hp', ang.coeff _ hp]
    refine congrArg _ (funext fun a => ?_)
    rw [hf.eval_key i hp', hf.eval_key i hp]
    exact congrArg _ (sample_period t x a h)
  · rw [ang l hl]; rfl

variable [FarApart] [VJet.ColFunctions]

theorem goodP [EmissionCurve.Fits b] : GoodP b m := by
  have ang : (airP b m).All Packet.Angular := Air.Key.all_of_get fun i => (hf.represents i).angular
  refine ⟨Air.Key.ext ?_, Air.Key.all_of_get hf.periodicP, ang, hf.evalP, ?_⟩
  · intro i
    have hs := (hf.represents i).star
    rw [hf.real] at hs
    rw [← Air.Key.star_get, hs.unique (hf.represents i)]
  · refine Bridge.angular_vacuum (Subset.refl _) ang fun t y hym hy => ?_
    let f (z : AsymptoticVector3) := ((t, z 0), z 2)
    have hm : f y ∈ b.sky.dom := ⟨hym, hy⟩
    exact m.germ t hy (.mono ((show Continuous f by unfold f; fun_prop).continuousAt.eventually
      (b.sky.isOpen.eventually_mem hm)) fun z hz => hf.evalP hz _)

end Records

end

/-!
## Incident through the long flight

Only the regular profile can be present; use its full ambient width.
The packet is angular; jets below are on its coefficients.
-/

namespace Flight
open FiberEquations Match
open scoped FastPack

variable [Scale] [Params] [FarApart] {d : ℕ}
variable [EmissionCurve] [EmissionCurve.Props] {y : Slow d} (hy : y.OK)
include hy

theorem port {t} (ht : t ∈ CylinderEvolution.win.tile.dom) (x) :
    Access (slow y) t x (CylinderEvolution.stretch t) ‖Nscl‖ retAmp where
  time := le_trans zero_le_one (CylinderEvolution.stretch_gt ht).le
  wide := (EmissionCurve.r_le _).trans (by tfast)
  region := le_rfl
  reg := by simpa only [CylinderEvolution.late_stretch ht] using slow_return hy t
  ext := .inl (slow_early_germ hy (CylinderEvolution.win_early ht))

variable [VJet.ColPotential]

theorem ready : Records (screen CylinderEvolution.win.slab) transposed (slow y) := by
  refine Records.of_regular (mapsTo_univ ..) (regular_slow hy).1
    (regular_slow hy).2 retAmp fun p hp => ?_
  have ht : transposed.t p ∈ CylinderEvolution.win.tile.dom := hp.1.1.1
  refine (port hy ht (transposed.x p)).jet_all hp.1.2 ?_
  have hl : ‖K‖⁻¹ ≤ CylinderEvolution.stretch _ := le_trans
    (by tfast) (CylinderEvolution.stretch_gt ht).le
  rintro _ ⟨⟨⟨ht, hx⟩, hh⟩, ha⟩
  exact ⟨le_trans ht hl, le_trans hx (by tfast), ha,
    le_trans (le_of_lt hh) Column.reach_lt_one.le⟩

theorem coeff_jets (i : Air.Key) (M) (h : price i ‖Nscl‖ retAmp ≤ M) :
    FlightJet M (i.get y.longAir) := by
  intro l p hp
  have hf := ready hy
  have hu := (CylinderEvolution.stretch_lt hp.1.1).le.trans
    (le_min le_rfl (show EmissionCurve.span ≤ ‖Nscl‖ by tfast))
  refine JetBound.mono ((hf.represents i).jet rfl hp (fun a => ?_) l) h
  have j := hf.jet (p := (p, a)) ⟨hp, trivial⟩ i
    ((port hy hp.1.1 _).jet hp.2 (Subset.refl _) i)
  apply j.left
  rintro ⟨⟨t, x⟩, v⟩ ⟨horiz, hh⟩
  change max ‖t‖ ‖x‖ ≤ CylinderEvolution.stretch p.1.1 at horiz
  obtain ⟨ht, hx⟩ := max_le_iff.mp horiz
  exact ⟨ht, hx.trans hu, by simp [transposed],
    le_trans hh Column.reach_lt_one.le⟩

variable [VJet.ColFunctions]

theorem flight : Flight y where
  toGoodP := (ready hy).goodP
  pot := coeff_jets hy .pot _ le_rfl
  vel :=
    have h : retAmp / ‖Nscl‖ ≤ scalePowerNorm (-3.25) := by tfast
    ⟨coeff_jets hy .r _ h, coeff_jets hy .z _ h, coeff_jets hy .a _ h⟩
  blank := by
    refine Air.Key.all_of_get fun i l p hp ht => (ready hy).blankP i hp ?_ l
    exact (admissible_slow hy).off (slot_le.mpr ht)

omit hy

theorem longLaw : LongLaw where
  flight h := flight h
  disc := by
    intro d y hd hy
    exact disc_airP (fun z hz => ready (hy z hz)) (disc_slow hd)

end Flight

/-!
## Incident in the suffix impulse

The rate here is large enough to treat the exterior field as
well, using the same cap as for regular returns.
-/

namespace Gust
open FiberEquations Match Impulse
open scoped FastPack

variable [Scale] [Params] {d : ℕ} {M : ℝ} {y : Kick d} [FarApart]

theorem port {f : Port d} (hf : Allowed f collar kick rapid M)
    {t} (ht : t ∈ Impulse.clock.dom) :
    JetBound (dirs (rate t)⁻¹) (fun u => f (slot u)) t M := by
  refine jet_after_slot (hf.jet (slot_mem ht)) ?_
  unfold rate
  trop [rapid_pos (slot t), Impulse.width_pos]

theorem cap (t : 𝓡) : Impulse.wide.sky.cap ⊆ kickDirs t := by
  rintro _ ⟨⟨⟨ht, hx⟩, ha⟩, hh⟩
  have h : exp (-Ex.K) ≤ 1 := by tfast
  exact ⟨le_trans ht (timeWidth_le_inv_rate _), le_trans hx h, le_trans ha h,
    (le_of_lt hh).trans Column.reach_lt_one.le⟩

variable [EmissionCurve] [EmissionCurve.Props] (hy : y.OK)
include hy

theorem access {t} (ht : t ∈ Impulse.clock.dom) (x) :
    Access (gust y) t x (rate t)⁻¹ ‖EmissionCurve.r x‖ extraAmp where
  time := inv_nonneg.mpr (rate_pos t).le
  wide := le_rfl
  region := (EmissionCurve.r_le _).trans (by tfast)
  reg := (port hy.ret ht).mono (by tfast)
  ext := by
    have e : (rate t)⁻¹ * ‖U‖ ≤ 1 := by unfold rate Impulse.width; trop []
    exact .inr ⟨port hy.emit ht,
      le_max_of_le_left (max_le le_rfl (e.trans (EmissionCurve.one_le_r _)))⟩

variable [VJet.ColPotential]

theorem jets (p : Sheet) (hp : p ∈ Impulse.wide.sky.dom) (i) :
    JetBound (kickDirs p.1.1.1) (face.read (gust y) i) p extraAmp := by
  refine (access hy hp.1.1.1 _).jet_all hp.2 ?_ i
  have h := EmissionCurve.one_le_r p.1.1.2
  exact fun _ ⟨ht, hx, ha, hh⟩ =>
    ⟨ht, hx.trans (le_min (h.trans (EmissionCurve.r_le _)) h), ha, hh⟩

theorem ready : Records Impulse.wide.sky face (gust y) :=
  Records.of_regular (fun _ hp => slot_mem hp.1.1.1)
    (admissible_gust hy).reg_j (admissible_gust hy).reg_k
    extraAmp (fun p hp i => (jets hy p hp i).mono_set (cap _))

variable [VJet.ColFunctions]

theorem good : KickGood y := by
  have hf := ready hy
  refine ⟨hf.good (fun _ hp _ => ⟨hp.1, trivial⟩), Air.Key.all_of_get ?_, ?_⟩
  · exact fun i p hp => hf.jet hp i (jets hy p hp i)
  · rintro ⟨⟨⟨t, x⟩, a⟩, w⟩ hp ht
    rw [Kick.wind, hf.eval hp]
    have e := slot_le.mpr ht
    exact sample_blank (Profile.blank (hy.ret.early e) (hy.emit.early e)) _ _ _

omit hy

theorem kickLaw : KickLaw where
  good h := Gust.good h
  disc := by
    intro d y hd hy
    exact disc_air (fun z hz => Gust.ready (hy z hz)) (disc_gust hd)
  zero := by
    intro d
    refine Air.Key.ext fun i => ?_
    rw [Air.Key.zero, Kick.wind, air]
    refine TrigonometricField.ext fun p hp => ?_
    have hf := Gust.ready (Kick.ok_zero (d := d))
    rw [hf.apply hp, sample_blank (Profile.blank rfl rfl), Air.Key.zero]
    rfl

end Gust

/-! ## Steps (archive, long, impulse) -/

public theorem streamStep [HarmCol] [HarmColAlgebra] :
    WStep (FarApart EmissionCurve.Props) (: StreamLaw) := by
  filter_upwards; intros; exact streamLaw

public theorem longStep [HarmCol] [HarmColAlgebra] :
    WStep (FarApart EmissionCurve.Props) (: LongLaw) := by
  filter_upwards; intros; exact Flight.longLaw

public theorem kickStep [HarmCol] [HarmColAlgebra] :
    WStep (FarApart EmissionCurve.Props) (: KickLaw) := by
  filter_upwards; intros; exact Gust.kickLaw

end HarmonicTransfer.Incident

/-! ## Reading at the freeze clock -/

public section

namespace HarmonicTransfer.ThroughLayer.Segment

open Analysis.AsymptoticField Slot
open scoped FastCol

variable [Scale] {s : Segment} {t : 𝓡}

theorem full_freq (t) : full.tFreq t = late t := by
  classical
  unfold tFreq late
  exact if_congr ⟨fun h => Or.resolve_left h (by decide), Or.inr⟩ rfl rfl

theorem pre_freq (ht : t ∈ pre.tile.dom) : pre.tFreq t = latePre t := by
  have hf := pre_focus t
  rw [hf.time]
  by_cases he : Early t
  · rw [latePre_early he]
  rw [latePre_else he, le_antisymm (Time.norm_le (mem_last ht he)) (hf.le ht)]

private theorem dial (ht : t ∈ s.tile.dom) :
    PositiveOrderJetBound (Match.steps (s.tFreq t)) freeze t (Match.steps (late (freeze t))) := by
  have e : ‖B‖⁻¹ * ‖Dawn‖ = (‖B‖ / ‖Dawn‖)⁻¹ := by tfast
  have m := (jet_freeze (norm_le ht)).map.shrink_ball
    (e := ‖B‖⁻¹) (by tfast) (by tfast)
  rw [e] at m
  rw [late_early (early_freeze t), norm_freeze ht]
  exact m.mono_set fun _ h => le_trans h (inv_anti₀ (by tfast) (t_lo ht))

theorem jet_replay {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {A} {f : 𝓡 → Y}
    (ht : t ∈ s.tile.dom) (hf : JetBound (Match.steps (late (freeze t))) f (freeze t) A) :
    JetBound (Match.steps (s.tFreq t)) (fun u => freezeSpeed u • f (freeze u)) t A := by
  have k : JetBound (Match.steps (s.tFreq t)) freezeSpeed t 1 :=
    (jet_freezeSpeed (norm_le ht)).mono_ball (t_inv ht).le
  exact k.smul_one_left (hf.comp (dial ht))

end HarmonicTransfer.ThroughLayer.Segment

end

namespace HarmonicTransfer.Incident

open Analysis.AsymptoticField Slot Set Match ThroughLayer
open scoped Matrix Matrix.Norms.Elementwise FastCol FastPack

/-!
## Profiles of changes in incident fields

Only during emission (non-focusing times) can the exterior port appear.
The frozen potential is always purely regular, but now read at a different
clock; include it by linearity of the regular field.
-/

section
open Filter
open scoped Topology

variable [Scale] [Params] {d : ℕ}
variable {y : Slow d} (h : y.OK)
include h

theorem regular_diff (s) :
    Regular (diff y s).j ∧ Regular (diff y s).k := by
  have r : Regular (reprise y) := regular_freezeSpeed.smul ((regular_slow h).1.after regular_freeze)
  cases s with
  | pre => exact ⟨(h.pre.reg.after regularOn_slot).sub r, .const _⟩
  | full => exact ⟨(regular_slow h).1.sub r, (regular_slow h).2⟩

theorem sync_change {t} (ht : Early t) : y.change .pre t = y.change .full t := by
  change veil t (y.pre (slot t) - _) 0 = veil t (_ - _) ((slow y).k t)
  rw [h.seam (by simpa), (slow_early_germ h ht).eq_of_nhds]
  rfl

theorem blank_change [VJet.ColPotential] (s) {t} (ht : Adjacent t) : y.change s t = 0 := by
  have e : y.change .full t = 0 := by
    refine (diff y .full).blank ?_ (slow_early_germ h ht.early).eq_of_nhds
    change (slow y).j t - reprise y t = 0
    rw [reprise, ht.freeze_eq, ht.freezeSpeed_eq, one_smul, sub_self]
  cases s
  · exact (sync_change h ht.early).trans e
  · exact e

variable {s : Segment} {t : 𝓡}

theorem diff_focusing (hf : s.Focusing t) :
    (diff y s).k =ᶠ[𝓝 t] fun _ => 0 := by
  cases s
  · exact EventuallyEq.refl ..
  · exact slow_early_germ h (hf.resolve_left (by decide))

theorem jet_outer (hf : ¬ s.Focusing t) :
    JetBound (dirs (s.tFreq t)⁻¹) (diff y s).k t emitAmp := by
  rw [Segment.tFreq, ite_eq_right hf]
  cases s
  · exact (hf (Segment.pre_focus t)).elim
  · exact slow_emit h t

theorem jet_return (ht : t ∈ s.tile.dom) :
    JetBound (dirs (s.tFreq t)⁻¹) (diff y s).j t retAmp := by
  have k : JetBound (dirs (s.tFreq t)⁻¹) (reprise y) t retAmp :=
    Segment.jet_replay ht (slow_return h _)
  cases s with
  | pre =>
    rw [Segment.pre_freq ht] at k ⊢
    exact (slow_pre h t).sub_same k
  | full =>
    rw [Segment.full_freq] at k ⊢
    exact (slow_return h t).sub_same k

omit h [Params] in
theorem disc_diff {z : 𝓡 → Slow d} (hz : Disc z) (s t) :
    Disc (fun a => (diff (z a) s).j t) ∧ Disc (fun a => (diff (z a) s).k t) := by
  have r : Disc (fun a => reprise (z a) t) :=
    (disc_slow hz _).1.map (freezeSpeed t • ContinuousLinearMap.id _ _)
  cases s
  · exact ⟨(Asymptotic.Disc.history_eval hz.snd.fst _).sub r, .const _⟩
  · exact ⟨(disc_slow hz _).1.sub r, (disc_slow hz _).2⟩

end

open FiberEquations Schwarz

namespace Feedback

variable [Scale] [EmissionCurve] {s : Segment} {t x : 𝓡}

/-! ## Mean primitive -/

section Eye

variable [Params] [FarApart] [EmissionCurve.Props]

theorem mean {f : TrigonometricField s.skin.sky} (hf : ‖f‖ ≤ emitAmp)
    (ht : t ∈ s.tile.dom) {z} (hz : ‖z‖ ≤ scalePowerNorm 0.104) :
    ‖intervalIntegral 0 z (fun w => intervalIntegral 0 1 fun u => f
      (eye t w (2 * cpi * u)))‖ ≤ cost (-1.7) := by
  have H : NearlyInternalOn (fun p => f (eye t p.1 (2 * cpi * p.2))) (uIcc 0 z ×ˢ uIcc 0 1) := by
    refine f.reg.ni.comp (f := fun p : 𝓡 × 𝓡 => eye t p.1 (2 * cpi * p.2)) ?_ ?_
    · refine RegularOn.ni ?_
      have := EmissionCurve.regular_unz
      have := EmissionCurve.regular_r
      unfold eye ringH locate
      fun_prop
    · have hz' : ‖z‖ ≤ scalePowerNorm 0.105 := hz.trans (by tfast)
      exact fun _ hp => eye_mem ht ((norm_le_norm_of_abs_le_abs
        (by simpa using abs_sub_left_of_mem_uIcc hp.1)).trans hz') _
  refine (norm_intervalIntegral_le (A := emitAmp)
    (NearlyInternalOn.ci H (.const _) (.const _)) ?_).trans ?_
  · intro w hw
    simpa using norm_intervalIntegral_le (H.comp ((NearlyInternalOn.const w).prod .id)
      (fun _ hu => ⟨hw, hu⟩)) (fun _ _ => (f.norm_apply_le _).trans hf)
  · rw [sub_zero]
    exact (mul_le_mul_of_nonneg_right hz (show 0 ≤ emitAmp by tfast)).trans (by tfast)

end Eye

/-! ## Station widths through short segments -/

variable [Params] [EmissionCurve.Props]

/-- If there's an exterior contribution, the meridian width is
afforded by the distance to center. -/
theorem stride_reach (ht : t ∈ s.tile.dom) (hf : ¬ s.Focusing t) :
    stride s t x ≤ clearance t x := by
  rcases mid_or_ends x with mid | ends
  · rw [stride_core mid.core, run, Segment.zFreq, ite_eq_right hf]
    rcases le_or_gt ‖boost t x‖ 1 with e | e
    · rw [zRate_eq_B .wide (e.trans (by tfast)), Width.zMax_wide, inv_one]
      exact le_max_of_le_left (EmissionCurve.one_le_r _)
    · exact le_max_of_le_right (inv_zRate_lt .wide (by simpa)).le
  · -- At the ends, even the drift is small compared to the station's distance.
    let y := ![x, 0, 0]
    have hy : ‖y 2‖ < 1 := by simp [y]
    have far : buffer < ‖EmissionCurve.chart y‖ := by
      rw [EmissionCurve.Track.chart_size hy]
      exact lt_of_lt_of_le (lt_of_lt_of_le (by tfast) ends.far) (le_max_right ..)
    change _ ≤ clearance t (y 0)
    rw [clearance_eq hy, rel, mul_comm t]
    trop [far, drift ht, stride_le (x := x) ht, norm_asymptoticUnitVec (2 : Fin 3)]

variable [FarApart] {d : ℕ} {y : Slow d} (hy : y.OK)
include hy

theorem access (ht : t ∈ s.tile.dom) (x) :
    Access (diff y s) t x (beats s t) (max ‖EmissionCurve.r x‖ (stride s t x)) emitAmp where
  time := zero_le_one.trans (beats_one ht)
  wide := le_max_left ..
  region := (max_le (EmissionCurve.r_le x) ((stride_le ht).trans (by tfast))).trans (by tfast)
  reg := (jet_return hy ht).mono (by tfast)
  ext := by
    by_cases hf : s.Focusing t
    · exact Or.inl (diff_focusing hy hf)
    have e : beats s t * ‖U‖ ≤ 1 := by
      rw [beats, Segment.tFreq, ite_eq_right hf]
      tfast
    have r : ‖EmissionCurve.r x‖ ≤ clearance t x := le_max_left ..
    exact .inr ⟨jet_outer hy hf,
      max_le (max_le r (stride_reach ht hf)) (e.trans ((EmissionCurve.one_le_r x).trans r))⟩

variable [VJet.ColPotential] {p : Sheet}

theorem local_jet (hp : p ∈ s.skin.sky.dom) (i) :
    JetBound (arc s p.1.1.1 p.1.1.2 ×ˢ Column.heightTile.cap)
      (face.read (diff y s) i) p emitAmp := by
  refine (access hy hp.1.1.1 _).jet_all hp.2 ?_ i
  have w := stride_le (x := p.1.1.2) hp.1.1.1
  exact fun _ ⟨⟨⟨t, x⟩, a⟩, h⟩ =>
    ⟨t, le_trans x (le_min (w.trans (by tfast)) (le_max_right ..)),
      le_trans a (by tfast), (le_of_lt h).trans Column.reach_lt_one.le⟩

theorem ready (s) : Records s.skin.sky face (diff y s) :=
  .of_regular (mapsTo_univ ..) (regular_diff hy s).1 (regular_diff hy s).2
    emitAmp fun _ hp i => (local_jet hy hp i).mono_set
      (prod_mono (arc_cap hp.1.1.1) (Subset.refl _))

theorem jet (hp : p ∈ s.skin.sky.dom) (i : Air.Key) :
    JetBound (arc s p.1.1.1 p.1.1.2 ×ˢ Column.heightTile.cap)
      (i.get (y.changeAir s) : TrigonometricField s.skin.sky) p emitAmp :=
  (ready hy s).jet hp i (local_jet hy hp i)

theorem small (s) (i : Air.Key) : ‖i.get (y.changeAir s)‖ ≤ emitAmp :=
  TrigonometricField.norm_le fun _ hp => (jet hy hp i).norm

theorem far (s : Segment) (i : Air.Key) :
    s.SkySmall (s.zone Far) (i.get (y.changeAir s)) emitAmp := by
  intro q hq h hh
  have e : s.farDirs q = arc s q.1.1 q.1.2 :=
    (arc_far hq.1.1.1 hq.2 q.2).symm
  exact (jet hy (p := (q, h)) ⟨hq.1, hh⟩ i).mono_set (prod_mono e.subset (Subset.refl _))

theorem through (i : Air.Key) (ht : t ∈ s.tile.dom)
    {z} (hz : ‖z‖ ≤ scalePowerNorm 0.104) (θ) :
    JetBound (s.directions (t, z))
      (fun p => i.get (atEye (y.changeAir s) p.1 p.2 θ)) (t, z) emitAmp := by
  simp only [atEye, Air.Key.via]
  replace hz : ‖z‖ ≤ scalePowerNorm 0.105 := hz.trans (by tfast)
  exact (jet hy (eye_mem ht hz θ) i).comp (f := fun p : 𝓡 × 𝓡 => eye p.1 p.2 θ)
    (eye_jet ht hz θ)

/-! ## Ready for echo -/

variable [VJet.ColFunctions]

theorem fields_good (s) : Good s.skin (diff y s) := by
  let : EmissionCurve.Fits s.skin :=
    ⟨fun hv => le_trans (show ‖_‖ ≤ ‖K‖⁻¹ from hv.1.2) (by tfast)⟩
  exact (ready hy s).good fun _ hp _ => ⟨hp.1, trivial⟩

theorem sync {p} (hp : p ∈ Segment.full.skin.sky.dom) (ht : Early p.1.1.1) :
    (y.changeAir .pre).via (fun f => f p) = (y.changeAir .full).via (fun f => f p) := by
  rcases p with ⟨⟨⟨t, x⟩, a⟩, h⟩
  have hp' : (((t, x), a), h) ∈ Segment.pre.skin.sky.dom :=
    ⟨Segment.pre.skin_mem.mpr (Segment.mem_pre hp.1.1.1 ht), hp.2⟩
  rw [Slow.changeAir, Slow.changeAir, (fields_good hy _).eval hp', (fields_good hy _).eval hp]
  exact sample_congr (sync_change hy ht) _ _ _

theorem blank (s) {p} (hp : p ∈ s.skin.sky.dom) (ht : Adjacent p.1.1.1) :
    (y.changeAir s).via (fun f => f p) = 0 := by
  rcases p with ⟨⟨⟨t, x⟩, a⟩, h⟩
  rw [Slow.changeAir, (fields_good hy _).eval hp]
  exact sample_blank (blank_change hy s ht) _ _ _

theorem paired : PairedChord y.changeAir := by
  have g := fields_good hy
  have h (i : Air.Key) : Chord (Face.ea, 0) (fun s => i.get (y.changeAir s)) := {
    real := fun s => (i.star_get _).trans (congrArg i.get (g s).real)
    periodic := fun s => i.all (g s).periodic
    sync := fun _ hp ht =>
      (i.via _ _).symm.trans ((congrArg i.get (sync hy hp ht)).trans (i.via _ _))
    trig := fun s => i.all (g s).trig
  }
  exact ⟨h .pot, h .r, h .z, h .a⟩

theorem air_blank : AirBlank y.changeAir := by
  intro s
  have h (i : Air.Key) : s.column.Over
      {x | x ∈ s.skin.dom ∧ Overlap x.1.1} (i.get (y.changeAir s)) 0 := by
    intro x hx w hw
    have e := congrArg i.get (blank hy s (p := (x, w)) ⟨hx.1, hw⟩ hx.2.adjacent)
    rw [Air.Key.via, Air.Key.zero] at e
    exact e
  exact ⟨h .pot, h .r, h .z, h .a⟩

theorem clear : Clear y.changeAir where
  chord := paired hy
  blank := air_blank hy
  vac s := (fields_good hy s).vacuum.mono fun _ hp => hp.1
  pot s _ ht _ hz θ := (through hy .pot ht hz θ).mono (by tfast)
  vel s _ ht _ hz θ := by
    have h := Air.Key.norm_le fun i => (through hy i ht hz θ).norm
    exact ((le_max_right ..).trans h).trans (by tfast)
  radial s := ⟨emitAmp, fun _ ht _ hz => through hy .r ht hz⟩
  mean s _ ht _ hz := mean (small hy s .r) ht hz

end Feedback

/-! ## Encoding the regular return -/

section
variable [Scale] [Params] [Capacity] [VJet.ColShiftBounds] {y : Slow degree} (hy : y.OK)

private def offset (t) := Rc⁻¹ • Slot.center (slot t)

include hy

theorem regular_returned : Regular y.returned :=
  (VJet.regular_cdown _ Nscl).after
    (f := fun t => (offset t, (slow y).j t))
    (RegularOn.prod (by unfold offset; simp only [center_slot]; fun_prop) (regular_slow hy).1)

theorem jet_returned [FarApart] {t} (ht : t ∈ timeTile.dom) :
    JetBound (dirs ‖Om‖⁻¹) y.returned t (scalePowerNorm (-3.25)) := by
  have r : JetBound (dirs ‖Om‖⁻¹) (slow y).j t retAmp :=
    (slow_return hy t).mono_ball (inv_anti₀ (late_pos _) (late_le _))
  have p : JetBound (dirs ‖Om‖⁻¹) offset t 1 := by
    unfold offset
    simp only [center_slot]
    have i : JetBound (dirs ‖Om‖⁻¹) (fun x => x) t ‖emissionTimescale‖ :=
      .id (Time.norm_le ht) fun _ h =>
        le_trans (show _ ≤ ‖Om‖⁻¹ from h) (by tfast)
    refine ((JetBound.const _).smul ((JetBound.const _).smul
      ((i.mul (JetBound.const _)).neg.smul (JetBound.const _)))).mono ?_
    rw [norm_asymptoticUnitVec]
    tfast
  have j := VJet.cjet_cdown (n := Nscl) (by tfast) (max_le le_rfl p.norm) r.norm
  rw [one_pow, mul_one] at j
  exact (j.comp (f := fun t => (offset t, (slow y).j t))
    (p.map.prod r.map)).mono (by tfast)

theorem write_returned [FarApart] (c : Program.Codec) :
    (‖y.report‖ ≤ scalePowerNorm (-3.25) ∧ ∀ l, Cap.Slow .wide (y.report l)) ∧
      Program.Written y.returned :=
  c.writes .wide (regular_returned hy) (fun _ => jet_returned hy)
    (by tfast) (by tfast)

end

open Feedback

theorem changeAirLaw [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
    [VJet.ColPotential] [VJet.ColFunctions]
    [Capacity] [VJet.ColShiftBounds] (c : Program.Codec) : ChangeAirLaw where
  good hy :=
    have h := write_returned hy c
    { good := fields_good hy
      norm := fun s => Air.Key.norm_le (small hy s)
      clear := clear hy
      wind := fun s => ⟨far hy s .r, far hy s .z, far hy s .a⟩
      cost := h.1.1
      slow := h.1.2
      reads := h.2 }
  disc := by
    intro y hd hy
    exact Disc.pi fun s =>
      disc_air (fun z hz => ready (hy z hz) s) (disc_diff hd s)
  report := fun _ hd hy =>
    c.disc (fun z hz => (write_returned (hy z hz) c).2)
      (fun t => (disc_slow hd t).1.map _)

public theorem changeAirStep [HarmCol] [HarmColAlgebra] [HarmTheory] [HarmColRecovery]
    [HarmColShift] :
    WStep (FarApart EmissionCurve.Props Capacity)
      (: ChangeAirLaw) := by
  filter_upwards
  intros
  obtain ⟨c⟩ := Program.codec
  exact changeAirLaw c

end HarmonicTransfer.Incident

end

end OAI.MathematicalPhysics.NavierStokes
