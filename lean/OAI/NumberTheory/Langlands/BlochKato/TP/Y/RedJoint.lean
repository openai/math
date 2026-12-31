module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.RedStem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Balcony
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Scene.PreludeChord

/-!
# Local replies at a joint: existence and compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {m n : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

variable (W) in
def Seat.trestle (s : Seat R w z) : Trestle W :=
  ⟨accord R W s.x s.y s.e s.peg, s.box, s.air, s.box, fun m => s.kernel W m s.box⟩

namespace Scene

variable (h : Scene R W) (s : Seat R w z) [NeZero m]
include h

theorem seat_core (D) : (s.trestle W).core m D = s.kernel W m D := by
  let g : Turn (d → GaussRat) := ⟨s.x,s.y,z,0,0,0,s.xy,s.hx.1,s.hy.1⟩
  have eq := h.accord_base (M := m) s.gently s.slip.nonneg g zero_le_one D 1
  rw [Real.toNNReal_one, one_smul, one_smul] at eq
  exact eq

theorem spill_joint [NeZero n] (e : m ∣ n) {D y} (hy : y ∈ s.kernel W n D) :
    spill W e y ∈ s.kernel W m D := by
  rw [← h.seat_core] at hy ⊢
  exact Trestle.spill_core e hy

private theorem seat_firm : (s.trestle W).Firm where
  halves := h.accord_halves s.gently s.slip.nonneg
  nn := s.air_nn
  split m _ := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [h.seat_core]
    let i := berth s.v
    have we : (s.trestle W).wide t = s.box + t • breeze K s.x s.y i i := rfl
    rw [we,breeze_eq]
    obtain ⟨sep,miss⟩ := s.slip.self ht
    have p := (h.flick_marks (M := m) s.xy).stable s.fair.1 sep miss (d := s.box) s.peg_wide
    exact ⟨p.2.ge,p.1⟩

variable [ActorLaws]

private theorem seat_full {car : Carol W m z} {p l y} :
    (s.trestle W).Full (s.turn car p) (l : dial W m).val y ↔ s.Reply car p l y := by
  simp only [Trestle.Full,Trestle.Responds, Answers, Trestle.row_k, h.seat_core, Cue.tip_self]
  rfl

private theorem seat_primed (car : Carol W m z) (p) :
    (s.trestle W).Primed (TurnCue m (s.turn car p)) :=
  ⟨car.paint, _, _, h.accord_hoist (s.duet car p) car.paint s.fair s.slip.nonneg s.box_deck
    _ _ (dock true)⟩

variable [RadAPI]

theorem seat_reply (car : Carol W m z) (p l) : ∃ y, s.Reply car p l y := by
  simp only [← h.seat_full]
  exact (h.seat_firm s).responds h.yard (h.seat_primed s car p) (dvd_refl _)
    (Budget.slot_mono W.excellent.radial.closed s.box_nn l.property)

theorem red_reply [NeZero n] (over : Overtone W) (e : m ∣ n)
    {c : Carol W m z} {f : Carol W n z} (sp : c.p = (n/m) • f.p)
    {p l y y'}
    (hc : s.Reply c ((n/m) • p) (dripDial W e l) y)
    (hf : s.Reply f p l y') :
    spill W e y' - y ∈ s.kernel W m s.box := by
  have eq : s.turn c ((n/m) • p) = louder (s.turn f p) (n/m) := by
    rw [Rail.turn, sp]
    rfl
  exact (h.seat_firm s).louder h.yard over e eq (h.seat_primed s f p)
    ((h.seat_full s).mpr hc) ((h.seat_full s).mpr hf)

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
