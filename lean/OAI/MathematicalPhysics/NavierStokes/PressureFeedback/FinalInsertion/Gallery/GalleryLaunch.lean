module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Chorus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Tangent


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set NonlinearStack Cadence
open HarmonicTransfer (FarApart)
open Real (exp)
open scoped FastCol

set_option maxHeartbeats 20000

/-!
## Launch scripts and letters

Apply Chorus in the phase symbol room, and silence outside the angle
mask. Quiet holds even for warm rolls; disc variation preserves
the full angular rates, masks, and spectral receipts. Three letters:

* nominal launch script;
* calibration letters (probe receipt throughout the plot);
* actuation letters (same probe receipt at the letter itself).

Only nominal may have a slow stock (supported through disk and B zone).
-/

namespace Launch

section
wvariable BufferedCylinder.Hall Encore Gates Room Stage
  LaunchLabels.Address Material.Farm Act
wvariable VorticityPreparation.LaunchDepth.Cabinet ReferenceMotion.Plate BufferedCylinder.Day

public lemma potential_disc {w} (r : Warm.Roll w) (x) :
    Disc (fun z => (w z).potential x) := by
  refine Disc.add ((Disc.const ((w 0).launch.π x.1)).congr ?_) ?_
  · exact fun z hz => congrFun (r.fixed z hz).symm _
  · by_cases hx : x ∈ (flag false).S
    · simp_rw [Banner.chord_on _ _ hx]
      exact Disc.sum _ fun i _ => (Disc.const _).mul (r.m i x hx)
    · simp_rw [Banner.chord_off _ _ hx]
      exact Disc.const _
end

section
variable [Scale] [p : Params]
wvariable Ready FarApart QMandate PortMandate

/-- Geometry and rates **before** taking the variation (available on the whole disc).
Even off the workspace: the answer off the angle is just the slow potential. -/
structure Draft (w : Warm) : Prop where
  reg : Regular w.potential
  jet (x) : JetBound (flag false).dirs w.potential x (VR.bill 807)
  period (x θ i) : w.potential (x, θ + Pi.single i 1) = w.potential (x, θ)
  off {x} : x ∉ angle → ∀ θ, w.potential (x, θ) = w.launch.π x

lemma draft {w : Warm} (h : w.Runs) : Draft w := by
  obtain ⟨_, _, a⟩ := (Ready.pass le_rfl).warrant
  have s := h.opens.slow
  have l := h.opens.loud
  refine ⟨l.voices.total_regular a.ok a.open_W a.inset s.reg, ?_, ?_, ?_⟩
  · intro x
    have bound := l.chord_bound l.nonneg fun i _ =>
      mul_le_of_le_one_left l.nonneg (a.ell _)
    exact (((s.jet x.1).comp_fst (fun _ h => (norm_fst_le _).trans h)).add
      (l.voices.cjet a.ok a.inset (fun z _ => bound z) x)).mono
      (max_le (by tfast) le_rfl)
  · intro x θ i
    unfold Warm.potential Banner.total
    refine congrArg (w.launch.π x + ·) ?_
    by_cases hx : x ∈ (flag false).W
    · simpa only [Banner.e, Prod.mk_add_mk, add_zero] using
        (l.voices.nice a.ok).loops i (x, θ) ⟨hx, trivial⟩
    · rw [Banner.chord_off _ _ (fun h => hx h.1),
          Banner.chord_off _ _ (fun h => hx h.1)]
  · intro x off θ
    unfold Warm.potential Banner.total
    suffices (flag false).chord w.launch.m 17 (x, θ) = 0 by rw [this, add_zero]
    by_cases hx : (x, θ) ∈ (flag false).S
    · rw [Banner.chord_on _ _ hx]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [voice_off (l.voices i (Finset.mem_filter.mp hi).2) hx.1 off, mul_zero]
    · exact Banner.chord_off _ _ hx

wvariable ReferenceMotion.Plate.OnScreen

/-- Common argument for both kinds of columns. Variation commutes with taking rates by
the joint-disc theorem; only the probe price is billed separately. Off the angle this
variation is zero *even where potential is supported*, since on these plots the slow
piece is fixed. -/
lemma varies {w} (r : Warm.Roll w) {c : 𝓡}
    (price : ‖c‖ * VR.bill 807 ≤ VR.bill 854)
    (probe : Probe univ (Warm.letter c w) (exp (p.B 854 - p.B 900 / 2))) :
    Letter (Warm.letter c w) := by
  have d z hz := draft (r.spool z hz).toRuns
  have di x (_ : x ∈ univ) := potential_disc r x
  have j := Disc.joint .univ (fun z hz => (d z hz).reg) di
  have l : IsOpen {z : 𝓡 | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have h : ‖(0 : 𝓡)‖ < 1 := norm_zero.trans_lt zero_lt_one
  have off {x} (hx : x ∉ angle) (θ) : Warm.letter c w (x, θ) = 0 := by
    simp only [Warm.letter, Pi.smul_apply, Motor.change]
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (w 0).launch.π x), deriv_const, smul_zero]
    filter_upwards [l.mem_nhds h] with z hz using
      ((d z hz).off hx θ).trans (congrFun (r.fixed z hz) _)
  have on {x θ} (ne : Warm.letter c w (x, θ) ≠ 0) : x ∈ angle := by
    by_contra hx
    exact ne (off hx θ)
  refine ⟨⟨?_, ?_, ?_, probe, ?_, fun hx θ η => (off hx θ).trans (off hx η).symm⟩, on⟩
  · exact (RegularOn.const c).smul (Motor.change_reg isOpen_univ j)
  · intro x
    have zero : 0 ∈ (flag false).dirs := by simp [Banner.dirs, Banner.cap]
    have b := Disc.cjet_deriv isOpen_univ j di (mem_univ x)
      (fun z hz => (d z hz).jet x) h zero
    simp only [← deriv_as_dirDerivWithin] at b
    exact ((JetBound.const c).smul b).mono price
  · intro x θ i
    simp only [Warm.letter, Pi.smul_apply, Motor.change]
    refine congrArg (c • ·) (Filter.EventuallyEq.deriv_eq ?_)
    filter_upwards [l.mem_nhds h] with z hz using (d z hz).period x θ i
  · exact fun ne => ⟨arena_disk (yard_mono (by norm_num) (on ne).1), .inl (on ne).2⟩
end

/-! Probe price. Only the final voice sees the last angle. -/

lemma varies_zero [Scale] (f : Shape) (y : XA) : vary f y 0 = f y := by simp [vary]

section
variable [Scale] [p : Params]
wvariable Ready Handoff Return.Baseline Repinning.Base Material.Farm

lemma probes {a : Picture} (h : a.Shows) :
    Probe univ a.potential (exp (p.B 842 - p.B 900 / 2)) := by
  intro y _
  rw [← varies_zero a.potential y]
  by_cases hy : y.1 ∈ (flag false).W
  · obtain ⟨_, _, w⟩ := (Ready.pass le_rfl).warrant
    let c := a.launch.π y.1 + (flag false).chord a.launch.m 16 y
    have v := h.spool.opens.loud.voices.mono (n' := 16) (by decide)
    have e : vary a.potential y = fun t =>
        c + (flag false).ell 16 * vary (a.launch.m 16) y t := by
      funext t
      have shift : (flag false).chord a.launch.m 16 (y.1, y.2 + Pi.single 18 t) =
          (flag false).chord a.launch.m 16 y := by
        refine (v.tone w.ok).early _ hy _ _ fun k hk => ?_
        have kne : k ≠ 18 := by
          intro ke
          subst k
          exact lt_irrefl (16 : Fin 18) hk
        rw [Pi.add_apply, Pi.single_eq_of_ne kne, add_zero]
      have s := Banner.chord_succ (b := flag false) a.launch.m 16
        (z := (y.1, y.2 + Pi.single 18 t)) ⟨hy, trivial⟩
      exact (congrArg (_ + ·) (s.trans (congrArg (· + _) shift))).trans (add_assoc ..).symm
    obtain ⟨mode, price⟩ := h.probe y ⟨hy, trivial⟩
    rw [e]
    refine ⟨(BasicModes.const c).add (mode.smul _), fun t => ?_⟩
    rw [add_sub_add_left_eq_sub, varies_zero, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (w.ell _)).trans (price t)
  · have : vary a.potential y = fun _ => a.launch.π y.1 := by
      funext t
      unfold vary Warm.potential Banner.total
      rw [Banner.chord_off, add_zero]
      exact fun h => hy h.1
    rw [this]
    exact ⟨BasicModes.const _, fun _ => by rw [sub_self, norm_zero]; exact Real.exp_nonneg _⟩

wvariable FarApart ReferenceMotion.Plate.OnScreen QMandate PortMandate

/-- Final angle (probe) dependence of the calibration column:
vary the estimate on the plot, keeping the three modes. -/
lemma calibration {a} (h : Picture.Roll a) :
    Letter (Warm.letter magnify (fun z => (a z).toWarm)) := by
  apply varies h.warm (by tfast)
  intro y _
  have d x := (potential_disc h.warm x).bdisc
    (fun z hz => ((draft (h.warm.spool z hz).toRuns).jet x).norm)
  have pz z hz := probes (h.shows z hz) y trivial
  constructor
  · exact (BasicModes.variation (fun _ => d _) (fun z hz => (pz z hz).1)).smul _
  · intro ξ
    let x : XA := (y.1, y.2 + Pi.single 18 ξ)
    have b := ((d x).disc.sub (d y).disc).bdisc (fun z hz => (pz z hz).2 ξ)
    simp only [vary, Warm.letter, Pi.smul_apply, Motor.change]
    have l : ‖(0 : 𝓡)‖ < 1 := norm_zero.trans_lt zero_lt_one
    rw [← smul_sub, ← deriv_fun_sub ((d x).differentiableAt l) ((d y).differentiableAt l),
        norm_smul]
    exact (mul_le_mul_of_nonneg_left (b.deriv_disc.norm_le l) (norm_nonneg _)).trans (by tfast)
end

/-! Actuation: same roll argument; final-letter probe receipt directly. -/

section
variable [Scale] [p : Params]
wvariable Ready

lemma tiny {m} (s : Pulse m) (x) :
    ‖spark m x‖ ≤ exp (p.B 850 - p.B 900 / 2) := by
  unfold spark
  by_cases hx : x ∈ (flag false).S
  · rw [indicator_of_mem hx, norm_mul]
    obtain ⟨_, _, w⟩ := (Ready.pass le_rfl).warrant
    exact (mul_le_of_le_one_left (norm_nonneg _) (w.ell 16)).trans (s.tiny x hx)
  · rw [indicator_of_notMem hx, norm_zero]
    exact Real.exp_nonneg _

wvariable FarApart Actuate ReferenceMotion.Plate.OnScreen QMandate PortMandate

lemma fires {m} (s : Pulse m) : Letter (spark m) := by
  obtain ⟨w, h, _, e⟩ := Actuate.plot s
  rw [← e]
  apply varies h (by tfast)
  rw [e]
  intro y _
  constructor
  · by_cases hy : y.1 ∈ (flag false).W
    · have : vary (spark m) y = fun ξ => Master.ell 16 * vary m y ξ := by
        funext ξ
        unfold vary spark
        rw [indicator_of_mem]
        exact ⟨hy, trivial⟩
      rw [this]
      exact (s.mode y ⟨hy, trivial⟩).smul _
    · have : vary (spark m) y = fun _ => 0 := by
        funext ξ
        unfold vary spark
        rw [indicator_of_notMem]
        exact fun h => hy h.1
      rw [this]
      exact .const _
  · exact fun _ => (um_sub (tiny s _) (tiny s _)).trans (by tfast)
end

/-! Actual script. Mint keeps disk supports; gallery needs ink for the flux. -/

section
open PortEnvironment Nominal
wvariable Ready FarApart ReferenceMotion.Plate.OnScreen QMandate PortMandate
wvariable LaunchLabels.AddressOK Recorded Footage Zoned

lemma actual : Scripted := by
  have b : VorticityClearance.lantern ⊆ Bzone :=
    fun _ hx => WindingPlacement.Fans.fan_mono (by norm_num) hx
  have d := draft Footage.shows.spool.toRuns
  have w := Recorded.seal
  refine ⟨⟨d.reg, fun x => (d.jet x).mono (by tfast), d.period, ?_, ?_,
    fun hx θ η => (d.off hx θ).trans (d.off hx η).symm⟩, ?_⟩
  · intro x hx
    obtain ⟨m, b⟩ := probes Footage.shows x hx
    exact ⟨m, fun t => (b t).trans (by tfast)⟩
  · intro x θ ne
    by_cases hx : x ∈ angle
    · exact ⟨arena_disk (yard_mono (by norm_num) hx.1), .inl hx.2⟩
    rw [d.off hx] at ne
    exact ⟨Shelf.sub (w.inside ne).1, .inr (b (w.inside ne).2)⟩
  · intro β x ne
    by_cases hx : x ∈ angle
    · exact ⟨hx.1, .inl hx.2⟩
    have e : flux picture.potential β x =
        ccurl univ (StressInverse.vertical picture.launch.π) x := by
      apply ccurl_congr
      filter_upwards [(margin_closed Zoned.angle).isOpen_compl.mem_nhds hx] with y hy
      exact congrArg (· • asymptoticUnitVec 2) (d.off hy _)
    rw [e] at ne
    exact ⟨yard_mono (by norm_num) (w.curl ne).1, .inr (b (w.curl ne).2)⟩
end

end Launch

/-- Nominal gets the script; calibration and actuator columns get letters. -/
public theorem letters : WStep (FarApart Ready Recorded Footage Actuate
    ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK Zoned QMandate PortMandate)
    (Writes Scripted : Quotes) := by
  filter_upwards
  intros
  exact ⟨⟨Launch.fires, Launch.tiny⟩, Launch.actual,
    ⟨fun c => Launch.calibration (Footage.survey c)⟩⟩

open StableCascade

/-- Set calibration bids (Paper IV RC). -/
public theorem tender : WStep (Scripted Quotes Issuable)
    (ReturnCalibration.Coins Tender : ReturnCalibration.SmallCoins) := by
  filter_upwards with p
  intros
  let c : ReturnCalibration.Coins := {
    ideal := Register.encode Nominal.picture.potential
    bid := fun x => Register.encode (letter x)
  }
  have small : (VR.bill 856)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (p.B_pos _))
  exact ⟨c, ⟨rfl, fun _ => rfl⟩,
    ⟨lt_of_le_of_lt (Issuable.faint Scripted.writes) small,
     fun x => lt_of_le_of_lt (Issuable.faint (Quotes.bid x).toScript) small⟩⟩

end PressureFeedback.FinalInsertion.Gallery

end

end OAI.MathematicalPhysics.NavierStokes
