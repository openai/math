module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Late apertures and depth gauges

This file:
* `noon`, `window`: active times, exposure, day prices.
* Switching on the launch shutter: full by active times
  (`lit`); muted before launch (`mute`).
* `Gauge`: how deep is the winding motion? In particular how
  much cheaper after pinning? And (K and Strip) how **big**
  can we still guarantee it is, through the solver taper?
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open Cadence Analysis.AsymptoticField Ports MovingDomain PressureFeedback Set
open HarmonicTransfer (FarApart)
open BufferedCylinder (Day Hall Signal Appointment Dates PaidOK)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
namespace Launch

/-!
## Aperture timing and width

`noon` is active times of the solver desk
(with any cargo, the same set `ProbeBudget.days`).
Noon is after the pin (a T1 gate), so is among the
actual T1 times, and it includes the very end
region (`exposure`).
-/

section
open ReferenceMotion

variable (L : Launch) {t : 𝓡}

/-- Times on which we bill late-day geometry. -/
abbrev noon [BufferedCylinder.Appointment] := L.clock.dom ∩ StressInverse.after L.activate

lemma noon_ord [BufferedCylinder.Appointment] : L.noon.OrdConnected :=
  L.connected.inter StressInverse.after_upper.ordConnected

/-- Width for station probes. -/
abbrev window (L : PortEnvironment.Launch) (t : 𝓡) := reach t / Real.exp (p.B L.gap)

variable [FarApart]
section
omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

lemma prices {I} (op : IsOpen I) (sub : I ⊆ hours) :
    Moments.Prices L.tier.G I L.window where
  gt := by cases L <;> tfast
  open_time := op
  width _ ht := ⟨div_nonneg (reach_pos _).le (Real.exp_pos _).le, by
    rw [window, div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (Real.exp_pos _).le)
      (reach_le_one (sub ht))).trans (by cases L <;> tfast)⟩

lemma window_le : L.window t ≤ rate t := by
  apply div_le_div_of_nonneg_left (reach_pos _).le (Real.exp_pos _)
  cases L <;> tfast

end

variable [GridOK]

variable [BufferedCylinder.Dates]

lemma back_pin : TwoRegionControl.tBack ≤ L.pin := by
  have h : Before TwoRegionControl.tReset L.pin := by
    rw [← Dates.gate_mark]
    exact gate_before GridOK.timed₁ L.pin_entry.2.2 L.pin_entry.2.1.le
  refine (h.left (.ball ?_)).1.le
  rw [TwoRegionControl.back_sub_reset]
  tfast

variable [Calendar]

lemma open_noon [BufferedCylinder.Appointment] : IsOpen L.noon :=
  (L.clock_ok.openRep.inter (StressInverse.openRep_after _)).isOpen

lemma window_same {s} (hs : L.clock.same t s) : L.window t = L.window s := by
  rw [window, window, L.dial_ok.same_reach hs]

variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment] [BufferedCylinder.PaidOK]

omit [Calendar] in
lemma noon_pin (ht : t ∈ L.noon) : Before L.pin t :=
  L.activation.1.right ((snow_after ht.2).weaken snow.le)

lemma noon_entry (ht : t ∈ L.noon) : Before L.entry t :=
  L.entry_pin.trans (L.noon_pin ht)

omit [Calendar] in
lemma noon_common : L.noon ⊆ common L.pinGate :=
  fun _ ht => ⟨ht.1.1, suffixBand.mpr (.le (L.noon_pin ht).1.le)⟩

omit [Calendar] in
lemma screen [JoinedLayer.Page] [Days] : L.noon ⊆ (LaunchDepth.Track.screen t1) 0 :=
  L.noon_common.trans <| (Days.nest (Nat.zero_le _) L.pin_entry.2.1.le).trans
    (Days.card (Nat.zero_le _)).common_subset

lemma exposed [Routes] : exposure ⊆ L.noon := by
  intro t ht
  have h : L.activate ≤ t := L.activation.2.1.le.trans
    ((by norm_num : (0.37 : 𝓡) ≤ 0.99).trans (le_of_lt (ExposureLaw.later ht)))
  exact ⟨L.final L.act_mem ht.1 h, .inl h⟩

variable [BufferedCylinder.AppointmentOK] [BufferedCylinder.SignalOK]

omit [GridOK] [BufferedCylinder.Dates] [Calendar] [BufferedCylinder.PaidOK] in
lemma lighting : SupplementaryPaths.Lighting L.track L.shades := by
  cases L
  case K => exact SupplementaryPaths.lighting₂
  all_goals exact SupplementaryPaths.lighting₁

omit [BufferedCylinder.Dates] [Calendar] [BufferedCylinder.PaidOK] in
lemma mute (ht : t < L.onset) : L.shades L.node t = 0 :=
  of_not_not fun h => ht.not_ge (L.lighting.open_stamp L.timed.laws L.node_entry.2.le h).1

lemma lit (ht : t ∈ L.noon) : L.shades L.node t = 1 :=
  L.lighting.full L.timed L.node_entry.2.le
    ((L.noon_entry ht).left (.ball
      (by rw [add_sub_cancel_left]; exact SupplementaryPaths.lag_collar.trans snow))).1.le

end

/-!
## Depth clocks

A winding site's cost suffices at launch; pin costs at its
last pin gate (common actual T1 schedule). The contracting
weights in the P and K environments use the remaining depth
through the done mark.
-/

/-- Ceiling at launch. -/
abbrev deep (L : Launch) := L.tier.fee 420.5 450.5 811.1

/-- Ceiling at pin. -/
abbrev shoal (L : Launch) := L.tier.fee 305 337.5 513

/-- Bounds and monotonicity of a depth gauge. -/
structure Gauge (L : Launch) (d : 𝓡 → ℝ) : Prop where
  lo (t) : 1 ≤ d t
  hi (t) : d t ≤ L.deep
  short {s t} : ‖s - t‖ < collar → d s = d t
  pin : d L.pin ≤ L.shoal
  anti : Antitone d

namespace Gauge

variable {L : Launch} {d : 𝓡 → ℝ} (g : L.Gauge d)
include g
variable {t s : 𝓡}

omit [Encore] [Act] in
lemma shallow (h : L.pin ≤ t) : d t ≤ L.shoal := (g.anti h).trans g.pin

lemma early (ht : t ∈ L.clock.dom) (h : t ≤ L.onset) : d t = d L.onset := by
  rcases path.mp ht.2 with h₁ | h₂
  · rw [h.antisymm h₁]
  · exact (g.short h₂).symm

lemma reach (ht : t ∈ L.clock.dom) (hs : s ∈ uIcc L.onset t) : d t ≤ d s := by
  rcases mem_uIcc.mp hs with hs | hs
  · exact g.anti hs.2
  · rw [g.early ht (hs.1.trans hs.2)]
    exact g.anti hs.2

variable [FarApart] [GridOK] [BufferedCylinder.Dates] [Calendar]

lemma same (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) : d s = d t :=
  g.short (L.same_collar ht hs)

end Gauge

variable [FarApart] [GridOK]

lemma pin_shoal (L : Launch) : R₁ L.pinGate ≤ L.shoal := by
  cases L
  case K => exact GridOK.q.hi.trans (by tfast)
  case Strip => exact GridOK.nodeP_near.hi.trans (by tfast)
  all_goals exact GridOK.e.hi.trans (by tfast)

lemma toll_price (L : Launch) : ReferenceMotion.toll L.pinGate ≤ L.tier.G := by
  unfold ReferenceMotion.toll
  calc
    _ ≤ ReferenceMotion.lightToll * L.shoal ^ 1000000000 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) L.pin_shoal _)
        (Real.exp_pos _).le
    _ ≤ _ := by ratify L.tier

variable [Depth₁]

lemma pin_shallow (L : Launch) {i} (hi : i ≤ t1.m) :
    d₁ i L.pin ≤ L.shoal :=
  (Depth₁.line.suffixBand hi L.pin_entry.2.1.le (suffixBand.mpr (.le le_rfl))).trans L.pin_shoal

private lemma shorter {L : Launch} {i} (hi : i ≤ t1.m) (h : R₁ i ≤ L.deep) :
    L.Gauge (d₁ i) where
  lo := Depth₁.line.one_le hi
  hi t := (Depth₁.line.ceiling hi t).trans h
  short := Depth₁.line.nearby hi
  pin := L.pin_shallow hi
  anti := Depth₁.anti _

lemma gauge_E {L : Launch} (e : L.tier = .E) : L.Gauge (d₁ nodeN) :=
  shorter GridOK.n.lt.le (GridOK.n.hi.trans (by ratify e))

lemma gauge_P : Strip.Gauge (d₁ nodeStar) :=
  shorter GridOK.star.lt.le (GridOK.star.hi.trans (by tfast))

/-- Lower bound through done mark: use the gate for activation,
with its collar (which easily covers three ticks). -/
lemma floor_P [BufferedCylinder.Appointment] {t} (ht : t ≤ Strip.activate + 3 * StressInverse.tick) :
    Real.exp (p.B 335) ≤ d₁ nodeStar t :=
  GridOK.actP.lo.trans (Depth₁.line.toGate
    (star_to_p.trans GridOK.p_act).le
    GridOK.actP.lt.le (toGate.mpr ((Fringe.le ht).trans (tick₃ _))))

variable [WindingPlacement.Interlude] [Depth₂]

omit [FarApart] [Depth₁] in
lemma gate_K {i} (hi : i ≤ t1.m) :
    d₂ true nodeV (t1.gate i) = d₁ 0 (t1.gate i) :=
  have le : t1.gate 0 ≤ t1.gate i := by
    rcases (Nat.zero_le i).eq_or_lt with rfl | h
    · exact le_rfl
    · exact (GridOK.timed₁.laws.gate_lt h hi).le
  Depth₂.late _ GridOK.v.lt.le (path.mpr (.le
    ((GridOK.timed₁.laws.start_lt (Nat.zero_le _)).le.trans le)))

lemma gauge_K : K.Gauge (d₂ true nodeV) where
  lo := (Depth₂.line true).one_le GridOK.v.lt.le
  hi t := ((Depth₂.line true).ceiling GridOK.v.lt.le t).trans
    (GridOK.v.hi.trans (by tfast))
  short := (Depth₂.line true).nearby GridOK.v.lt.le
  pin := (gate_K K.pin_entry.2.1.le).le.trans (K.pin_shallow (Nat.zero_le _))
  anti := Depth₂.anti _

/-- As `floor_P`; at that T1 gate use T1 depths. -/
lemma floor_K [BufferedCylinder.Appointment] {t} (ht : t ≤ K.activate + 3 * StressInverse.tick) :
    Real.exp (p.B 510) ≤ d₂ true nodeV t := by
  have h : d₂ true nodeV K.activate ≤ d₂ true nodeV t := by
    rcases (Fringe.le ht).trans (tick₃ _) with h | h
    · exact gauge_K.anti h
    · exact (gauge_K.short h).ge
  change d₂ true nodeV (t1.gate activateQ) ≤ _ at h
  rw [gate_K GridOK.actQ.lt.le] at h
  exact GridOK.actQ.lo.trans ((Depth₁.line.toGate (Nat.zero_le _) GridOK.actQ.lt.le
    (toGate.mpr (.le le_rfl))).trans h)

end Launch

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes
