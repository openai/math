module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorUtilities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Packet part of forward feedback

'Rack' for the slot shot and packet frame jump. In addition to their
arithmetic, we isolate their contribution to the forward operator L.
This lets us set aside these operators (with their listening points)
from the analysis of readings and wave.

Also: arithmetic of gentle inputs (a slot field plus a slow field in
acceleration, and discrete streams). See Interior.Bridge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Price

open Ep

/-! ## Tools for slot and gentle sources -/

section

open ER (TenF)
variable [Epoch] {γ : ℋ ℝ} {c d : ℝ}

lemma slot_band [Ladder] [Packet.IsChorale] {f : ℋ TenF} (h : Slot γ c f) :
    (full 20 γ).Band root (2 * p) (c + fine) f :=
  (Packet.CPField.band_growth h le_rfl).weaken
    (fun _ _ => ⟨trivial, .refl⟩) (Nat.le_add_right ..) le_rfl (by price)

lemma slot_smul [Packet.IsChorale] {f : ℋ TenF} {r : ℋ ℝ} (h : Slot γ c f) (hr : K.Bd d r) :
    Slot γ (d+c) (r • f) := by
  rw [add_comm]
  exact Packet.CPField.smul h hr

namespace GentleField
variable {f g : ℋ TenF}

lemma slot (h : Slot γ c f) : GentleField γ c f :=
  ⟨_, h, View.Band.zero.congr (Ev.all (sub_self _).symm)⟩

lemma congr (h : GentleField γ c f) (e : Ev (f = g)) : GentleField γ c g := by
  obtain ⟨_, t, s⟩ := h
  exact ⟨_, t, s.congr (e.mono fun e => congrArg (· - _) e)⟩

variable [Packet.IsChorale]

lemma slow (h : (full 20 γ).Band root slowCut c f) : GentleField γ c f :=
  ⟨_, Packet.CPField.zero, h.congr (Ev.all (sub_zero _).symm)⟩

lemma grow (h : GentleField γ c f) (le : c ≤ d) : GentleField γ d f := by
  obtain ⟨_, t, s⟩ := h
  exact ⟨_, Packet.CPField.grow t le, s.grow le⟩

lemma add (hf : GentleField γ c f) (hg : GentleField γ c g) :
    GentleField γ c (f + g) := by
  obtain ⟨_, t, s⟩ := hf
  obtain ⟨_, u, q⟩ := hg
  exact ⟨_, Packet.CPField.add t u, (s.add q).congr (Ev.all (sub_add_sub_comm ..))⟩

lemma smul (h : GentleField γ c f) {r : ℋ ℝ} (hr : K.Bd d r) :
    GentleField γ (d+c) (r • f) := by
  obtain ⟨g, t, s⟩ := h
  exact ⟨_, slot_smul t hr, (s.const_smul hr).congr (Ev.all (smul_sub r f g))⟩

lemma neg (h : GentleField γ c f) : GentleField γ c (-f) := by
  have t := h.smul (K.const_bd (-1 : ℝ))
  rw [zero_add] at t
  exact t.congr (Ev.all (neg_one_smul ..))

lemma band [Ladder] (h : GentleField γ c f) :
    (full 20 γ).Band root (2 * Ep.p) (c + fine) f := by
  obtain ⟨_, t, s⟩ := h
  have s' := s.mono le_rfl (show slowCut ≤ 2 * Ep.p by price)
    (show c ≤ c + fine by price)
  exact (s'.add (slot_band t)).congr (Ev.all (sub_add_cancel ..))

end GentleField

namespace Gentle
variable {f g : ℋ XState}

lemma field {u : ℋ TenF} (h : GentleField γ c u) :
    Gentle γ c (State.field u) :=
  ⟨h, .zero, .zero⟩

lemma congr (h : Gentle γ c f) (e : Ev (f = g)) : Gentle γ c g :=
  ⟨h.h.congr (e.mono fun e => congrArg State.h e),
    h.F.congr (e.mono fun e => congrArg State.F e),
    h.M.congr (e.mono fun e => congrArg State.M e)⟩

lemma of_slot (hf : Ep.SlotState c f) : Gentle 0 c f :=
  ⟨.slot hf.h, by rw [streamV.zero]; exact hf.F, by rw [streamV.zero]; exact hf.M⟩

variable [Packet.IsChorale]

lemma zero : Gentle γ c 0 := field (.slot Packet.CPField.zero)

lemma grow (h : Gentle γ c f) (le : c ≤ d) : Gentle γ d f :=
  ⟨h.h.grow le, h.F.mono le, h.M.mono le⟩

lemma add (hf : Gentle γ c f) (hg : Gentle γ c g) : Gentle γ c (f + g) :=
  ⟨hf.h.add hg.h, hf.F.add hg.F, hf.M.add hg.M⟩

lemma smul (h : Gentle γ c f) {r : ℋ ℝ} (hr : K.Bd d r) :
    Gentle γ (d+c) (r • f) := by
  have a := h.F.const_smul hr
  have b := h.M.const_smul hr
  exact ⟨h.h.smul hr, a, b⟩

lemma band [Ladder] (h : Gentle γ c f) :
    (zone γ).Band root (2 * Ep.p) (c + fine) f :=
  ⟨h.h.band, h.F.mono (by price), h.M.mono (by price)⟩

end Gentle

end

/-! ## Packet operators -/

structure SlotRack [Epoch] : Prop where
  voices : Packet.IsChorale
  fire : InjectSpec shot
  step : FrameSpec jump

/-- Slot and frame hypotheses for this job. Supplied for the nominal job
in Interior.NominalEnd; deliberately vacuous for rough jobs, where we
don't have this part of the operator at all. -/
@[expose] def Rack [Epoch] : Job → Prop
  | .nominal => SlotRack
  | .red | .c => True

/-- Packet contribution (only in the nominal problem). -/
@[expose] def Job.packet [Epoch] [Cur] : (j : Job) → j.St → j.St
  | .nominal => fun u => (-shot u, jump u, 0)
  | .red | .c => fun _ => 0

variable [Epoch] {j : Job} {γ : ℋ ℝ} {u v : ℋ j.St}

lemma Rack.rough (h : j.rough) : Rack j := by
  cases j with
  | nominal => cases h
  | red | c => exact True.intro

lemma Job.packet_rough [Cur] (r : j.rough) (u : j.St) : j.packet u = 0 := by
  cases j <;> first | rfl | cases r

lemma sub_listens : (listens γ).Sub (wedS 20 γ) :=
  ⟨fun _ hx => ⟨hx.1, .refl⟩, .refl, .refl⟩

namespace Rack

variable (r : Rack j)
include r

lemma add (w : Weight γ)
    (hu : (wedS 20 γ).Cap j.top u) (hv : (wedS 20 γ).Cap j.top v) :
    (zone γ).Null (j.packet (u+v) - (j.packet u + j.packet v)) := by
  cases j with
  | nominal =>
    rw [Job.nominal_top] at hu hv
    constructor
    · refine ((r.fire.add w hu hv).neg.restrict full50_sub).congr ?_
      evt []
      change -(shot _ - (_ + _)) = -_ - (-_ + -_)
      abel
    · exact r.step.add w hu hv
    · exact View.Tiny.zero.congr (Ev.all ((sub_eq_zero.mpr (add_zero _).symm).symm))
  | _ =>
    exact SView.Null.zero.congr (Ev.all ((sub_eq_zero.mpr (add_zero _).symm).symm))

lemma modulate {γ' : ℋ ℝ} (w : Weight γ) (w' : Weight γ')
    {m : ℋ (ℝ → ℝ)} (p : Modulator (γ'-γ) m)
    (hu : (wedS 20 γ).Cap j.top u) :
    (zone γ').Null (j.packet (modState m u) - modState m (j.packet u)) := by
  cases j with
  | nominal =>
    rw [Job.nominal_top] at hu
    constructor
    · refine ((r.fire.modulate w w' p hu).neg.restrict full50_sub).congr ?_
      evt []
      funext x
      change -(_ - m (x 0) • shot u x) = -_ - m (x 0) • -shot u x
      rw [smul_neg]
      abel
    · exact r.step.modulate w w' p hu
    · refine View.Tiny.zero.congr ?_
      evt []
      funext i
      change 0 = 0 - _ • (0:ℝ)
      rw [smul_zero, sub_zero]
  | _ =>
    refine SView.Null.zero.congr ?_
    evt []
    change 0 = 0 - modState m 0
    rw [show modState m 0 = 0 from by simpa using Table.mod_sub m (0) (0), sub_zero]

lemma past {t : ℋ ℝ} (w : Weight γ)
    (hu : (wedS 20 γ).Cap j.top u) (hz : ((listens γ).through t).Null u) :
    (zoneT γ t).Null (j.packet u) := by
  cases j with
  | nominal =>
    rw [Job.nominal_top] at hu
    exact ⟨(r.fire.prefix_tiny w hu hz).neg.restrict (through_sub full50_sub),
      r.step.prefix_tiny w hu hz, .zero⟩
  | _ => exact SView.Null.zero

lemma null (w : Weight γ)
    (hu : (wedS 20 γ).Cap j.top u) (hz : (listens γ).Null u) :
    (zone γ).Null (j.packet u) :=
  SView.of_all_prefix (fun t => r.past w hu (hz.through t))

lemma congr (w : Weight γ) (hu : (wedS 20 γ).Cap j.top u)
    (hv : (wedS 20 γ).Cap j.top v) (hz : (listens γ).Null (u-v)) :
    (zone γ).Null (j.packet u - j.packet v) := by
  refine ((r.add w hv (hu.sub hv)).add (r.null w (hu.sub hv) hz)).congr ?_
  evt []
  rw [add_sub_cancel, ← sub_sub, sub_add_cancel]

/-- The loss for whole packet includes the frame jump. A lower fee for just the
acceleration part is helpful when lifting the slot response from the wedge. -/
lemma band [Ladder] (w : Weight γ) {c : ℝ}
    (hu : (wedS 20 γ).Band j.order j.top c u) :
    (zone γ).Band j.order (2*p) (c + 100*broad) (j.packet u) ∧
    (full 20 γ).Band j.order (2*p) (c + 2*fine) (j.packet u).h := by
  cases j with
  | nominal =>
    have := r.voices
    rw [Job.nominal_top] at hu
    have b := (slot_band (r.fire.slot w (hu.lower (Nat.zero_le _)))).neg
    exact ⟨⟨b.grow (by price), (r.step.band w hu).mono (by price), .zero⟩,
      b.grow (by price)⟩
  | _ => exact ⟨SView.Band.zero, View.Band.zero⟩

end Rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
