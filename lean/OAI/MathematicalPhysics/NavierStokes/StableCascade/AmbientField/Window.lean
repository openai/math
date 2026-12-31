module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Imprint
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Ship
import OAI.Analysis.AsymptoticField.Trajectory.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Core field of the nominal atmosphere

At the narrow through-aperture viewpoint the two regular
extensions (through both apertures) give the same regular jet.
Combined with singular clearance this identifies the intended
port field exactly — including suppression, and taking into
account the crossfade. Later even the wide-only viewpoint works for
seeing the raw port field up to the narrow residual. This calculation
also covers nominal columns.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open Function
open Main
open FrameRegistration (FieldsAt HighJet)

open StableCascade
open Guard (dSpan)
open ReturnCalibration Repinning Ports MovingDomain
open Coupon

open PressureFeedback Cage

open Aperture Basin Louver TrajectoryColumnBounds

open Vent Slot

structure Sight (t : 𝓡) (x : AsymptoticVector3) : Prop where
  wide : ‖x‖ ≤ ‖Rc‖
  narrow : ‖x‖ ≤ ‖FrameRegistration.rm‖ ∨ wideBegin ≤ t
  clear : TrajectoryColumnBounds.clearance t x

private def iris (h j : Line) (t : 𝓡) (d : FieldsAt) : Trio FieldsAt :=
  (mix t • FrameRegistration.resize (h t) - d, (1 - mix t) • h t, child j t)

variable {t : 𝓡} {x : AsymptoticVector3}

private lemma lit :
    ‖Rc‖ / cap 1170 < ‖Nscl • (x - Slot.center t)‖ ↔
      ‖Slot.rStar‖ / cap 1170 < ‖x - Slot.center t‖ := by
  rw [norm_smul, ← div_lt_iff₀' (norm_pos_iff.mpr Slot.Nscl_pos.ne'), div_right_comm,
    ← norm_div]

section
variable [Vent] [Law]

lemma sing_flat [HarmCol] (j) (hx : ‖x‖ ≤ ‖Rc‖)
    (h : clear (1, Slot.center t) x ∨ j = 0) :
    flatPole (1, Slot.center t) j x = Slot.singFieldR t j x := by
  rcases h with h | rfl
  · refine (Law.flat_pole.core j ?_ hx h).trans ?_
    · simp
    rw [target, Slot.singFieldR, one_smul, div_one, smul_smul, div_eq_inv_mul]
  · rw [map_zero, Slot.singFieldR, VJet.couter_zero, smul_zero]
    rfl

private lemma pole_here [HarmCol] (j) (s : Sight t x) :
    flatPole (anchor t) (child j t) x = exterior j t x := by
  refine sing_flat _ s.wide ?_
  rcases lt_or_ge t 1 with h | h
  · right; exact ite_eq_right h.not_ge
  left
  rw [clear, one_smul, lit]; exact s.clear h

variable [HarmColShift]

private lemma slim_read (hx : ‖x‖ ≤ ‖FrameRegistration.rm‖) (k) :
    flatReg narrow (FrameRegistration.resize k) x = Slot.regField k x :=
  ((Law.flat_reg narrow).core _ hx).trans
    (VJet.ceval_rescale _ Rc (cpowN_pos _).ne' _)

private lemma iris_read [HarmCol] (h j : Line) (d) (s : Sight t x) :
    narrate t (iris h j t d) x =
      incident h j t x - flatReg narrow d x := by
  have n : mix t • flatReg narrow (FrameRegistration.resize (h t)) x =
    mix t • Slot.regField (h t) x := by
    rcases s.narrow with a | a
    · rw [slim_read a]
    · rw [MixLaw.wide a, zero_smul, zero_smul]
  have w : flatReg wide (h t) x = Slot.regField (h t) x :=
    (Law.flat_reg wide).core _ s.wide
  simp only [narrate, iris, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    incident, n, w, pole_here _ s]
  rw [sub_smul, one_smul]
  abel

private lemma effective {h f : Line} (j : Line) {d}
    (e : FrameRegistration.resize (h t - f t) = d)
    (hx : ‖x‖ ≤ ‖FrameRegistration.rm‖ ∨ h t = f t) :
    incident h j t x - flatReg narrow d x = incident f j t x := by
  rcases hx with s | s
  · rw [← e, map_sub, map_sub, Pi.sub_apply, slim_read s, slim_read s,
      incident, incident, Pi.add_apply, Pi.add_apply]
    abel
  · rw [← e, incident, incident, s, sub_self, map_zero, map_zero, Pi.zero_apply, sub_zero]

end

private lemma unit_narrow [FarApart] (hx : ‖x‖ ≤ 1) : ‖x‖ ≤ ‖FrameRegistration.rm‖ :=
  hx.trans (by tfast)

open TwoRegionControl in
private lemma free_after [Coupon] [FarApart] [Pillar] (c) (ht : wideBegin ≤ t) :
    (bid c).h t = (bid c).effective t := by
  suffices (bid c).r t = 0 by rw [Pack.effective, Pi.sub_apply, this, sub_zero]
  by_contra h
  rcases (Pillar.column c).support h with h | h <;> refine h.2.not_ge (le_trans ?_ ht)
  · unfold tUnpack wideBegin
    linarith only [show 0 < gap by tfast]
  · change tBack ≤ tReset + 0.2 * gap
    rw [← sub_le_iff_le_add', back_sub_reset]
    linarith only [show 20 * apTime ≤ gap by tfast]

lemma unit_sight [FarApart] (hx : ‖x‖ ≤ 1) (c : TrajectoryColumnBounds.clearance t x) :
    Sight t x :=
  ⟨hx.trans (by tfast), .inl (unit_narrow hx), c⟩

section
variable [Coupon] [Mist]

private lemma shutter_turn (c) :
    Text.panel c t = iris (bid c).h (bid c).j t (Mist.wisp c t) := by
  simp [Text.panel, Text.turn, Text.lines, Text.insert, iris]

variable [Downbeat] [Repinning.Base]

private lemma shutter :
    Text.nominal t = iris ideal.H ideal.J t (mix t • Down.q t + Mist.mist t) := by
  simp [Text.nominal, Text.trial, Text.lines, Text.insert, Mist.base,
    smul_sub, smul_add, sub_smul, iris]
  abel

end

open Downbeat

private lemma cancel [Downbeat] [Ready] [FarApart] [Vent] [Law]
    [HarmCol] [HarmColShift] (s : Sight t x) :
    mix t • flatReg narrow (Down.q t) x = Down.pulse t x := by
  have m := (handoff_rep.le (Hyper.projectsTo_ofScientific ..) handoff_slot.2).trans_lt
    MixLaw.times.1
  rcases s.narrow with h | h
  · rw [(Law.flat_reg narrow).core _ h, ← Down.core t h]
    rcases le_total t narrowEnd with l | l
    · rw [MixLaw.narrow l, one_smul]
    · rw [Down.after (m.le.trans l), Pi.zero_apply, smul_zero]
  · rw [MixLaw.wide h, zero_smul, Down.after ((m.trans MixLaw.times.2.1).le.trans h)]
    rfl

section
variable [FarApart]

private lemma Sight.eventually (s : Sight t x) : ∀ᶠ y in 𝓝 x, Sight t y := by
  have around {r} (hr : 0 < r) (h : ‖x‖ ≤ r) : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ r :=
    (um_box_isOpen hr).mem_nhds h
  have small : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ ‖FrameRegistration.rm‖ ∨ wideBegin ≤ t := by
    rcases s.narrow with n | n
    · exact (around (by tfast) n).mono fun _ hy => .inl hy
    · exact Eventually.of_forall fun _ => .inr n
  have clear : ∀ᶠ y in 𝓝 x, TrajectoryColumnBounds.clearance t y := by
    by_cases h : 1 ≤ t
    · have c : Continuous (fun y : AsymptoticVector3 => ‖y - Slot.center t‖) :=
        (continuous_id.sub continuous_const).norm
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds (s.clear h))]
        with _ hy using fun _ => hy
    · exact Eventually.of_forall fun _ g => absurd g h
  filter_upwards [around (by tfast) s.wide, small, clear] with _ w n c using ⟨w, n, c⟩

variable [Vent] [Law]

private lemma tint {u v : AsymptoticVector3 → AsymptoticVector3} {d} (small : ‖d‖ ≤ Repinning.bias)
    (e : ∀ y, Sight t y → v y = u y - flatReg narrow d y)
    (s : Sight t x) :
    Tint u v x := by
  refine (((Law.flat_reg narrow).jet d x).mono
    ((mul_le_mul_of_nonneg_left small (by tfast)).trans (by tfast)) |>.mono_set
      (fun _ => mem_closedBall_zero_iff.mp)).congr ?_
  filter_upwards [s.eventually] with y sy
  rw [Pi.sub_apply, e y sy, sub_sub_cancel]

end

/-- Sight readings for calibration. During the pin adjustment
we are even within narrow aperture. Later there's no repin on the column. -/
class Slides [Repinning.Base] [Coupon] [Cloud] [TrajectoryColumnBounds] : Prop where
  glazed {t : _} {x : _} : t ∈ Guard.dSpan → Sight t x → Glazed t x

omit [Scale] p in
theorem aperture [HarmCol] [HarmColShift] :
    WStep (FarApart Downbeat.Ready Edition Mist.Prices Law Pillar)
      (Plane : Slides) := by
  filter_upwards with p
  intros
  have formula {t} (ht : t ∈ Guard.dSpan) (x) (s : Sight t x) :
      Cloud.H t x = incident ideal.H ideal.J t x - flatReg narrow (Mist.mist t) x := by
    change home.wind t x = _
    obtain ⟨a, e, h⟩ := Edition.base
    rw [e]
    change Down.pulse t x + narrate t (a.line t) x = _
    rw [h.eqn ht, shutter, iris_read _ _ _ s,
      map_add, map_smul, Pi.add_apply, Pi.smul_apply, cancel s]
    abel
  have column c {t} (ht : t ∈ Guard.dSpan) (x) (s : Sight t x) :
      (panel c).wind t x =
        incident (bid c).h (bid c).j t x - flatReg narrow (Mist.wisp c t) x := by
    obtain ⟨a, e, h⟩ := Edition.panel c
    rw [e]
    change narrate t (a.line t) x = _
    rw [h.eqn ht, shutter_turn, iris_read _ _ _ s]
  have slides : Slides := by
    constructor
    intro t x ht s
    refine ⟨s.clear, tint (Mist.Prices.mist.loan.bound (span_hours ht)) (formula ht) s,
      fun c => tint ((Mist.Prices.wisp c).loan.bound (span_hours ht)) (column c ht) s, ?_,
      fun hx => (formula ht _ s).trans
        (effective (f := ideal.model) _ (Mist.Prices.mist.core ht) (.inl (unit_narrow hx)))⟩
    intro c
    rw [column c ht x s]
    refine effective _ ?_ (s.narrow.imp_right (free_after c))
    change FrameRegistration.resize ((bid c).h t - ((bid c).h t - (bid c).r t)) = _
    rw [sub_sub_cancel]
    exact (Mist.Prices.wisp c).core ht
  exact ⟨⟨fun c _ _ ht hx clear => (Slides.glazed ht (unit_sight hx clear)).copy c⟩, slides⟩

/-! Through the cage. In particular, as far out as the wider cabin
the discrepancy from the payload field is negligible even for a
velocity/gradient gap test. -/

open Guard (Rooms)

lemma cabin_sight [Guard.Rooms] [Cabinet] (ht : t ∈ Guard.dSpan) (hd : 0 < Rooms.d t x) :
    Sight t x :=
  ⟨Cabinet.wide ht hd, (le_total t wideBegin).imp_left (Cabinet.narrow ht hd),
    fun l => lit.mp (Cabinet.clear ht hd l)⟩

omit [Scale] p in
theorem issueCage :
    WStep (FarApart TrajectoryColumnBounds.Prices Slides Cabinet)
      (Atmosphere : Forecast) := by
  filter_upwards with p
  intros
  have b := Prices.basis
  refine ⟨⟨⟨univ, isOpen_univ, subset_univ _, by rw [univ_prod_univ]; exact b.reg⟩,
    fun _ => b.sol _, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht x
    exact ((b.spatial ht x).mono_set fun v hv =>
      (mem_closedBall_zero_iff.mp hv).trans (by tfast)).mono (by tfast)
  · intro T t X x h k v d
    obtain ⟨_, m, l⟩ := wakes_col k
    obtain rfl := l.eq h
    exact b.follows h v ((Cabinet.wide m d).trans_lt (by tfast))
  · intro t x ht hd
    have jet := (Slides.glazed ht (cabin_sight ht hd)).base
    unfold Tint at jet
    exact VGap.symm (VGap.of_jetNorm_sub jet (b.spatial ht x).reg.diff
      (by tfast) (by tfast) (by tfast))
  · intro t x ht hd hx
    exact (Slides.glazed ht (cabin_sight ht hd)).base_agree hx

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
