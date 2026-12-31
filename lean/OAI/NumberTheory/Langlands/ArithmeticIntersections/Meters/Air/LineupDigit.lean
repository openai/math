module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirCast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup

/-!
# Digit atoms in the lineup
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set MeasureTheory Filter
open scoped Topology
open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {Z : Type} {r : Range}
variable (xs : List (Note p D Z r)) (z : Z)

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable [VerticalSystem] {N : Type} [Nontrivial N] (e : Epoch p N)
variable [Finite D] [PPower p D] [PeriodAPI] [PacketAPI]

local notation "g" => physical p D

lemma end_draft (hr : r.Octave p) :
    Lineup.End (fun _ => 1) (draft xs e (fun _ => z)) (fun _ => (g).cost (lattice xs z)) := by
  obtain ⟨_,h⟩ := mild xs e hr
  obtain ⟨_,hw⟩ := window xs
  exact ⟨(h _).1, fun s => (Cuts.packet_paid _ e.ap (valid xs hr z) (hw z)).real⟩

theorem digits (hr : r.Octave p) {W : Type} {t : Range} (ys : List (Note p D W t))
    (w : W) (ht : t.Octave p) :
    Lineup.Letters (draft xs e (fun _ => z)) (draft ys e (fun _ => w))
      ((g).cost (lattice xs z)) ((g).cost (lattice ys w))
      ((g).dSq (lattice xs z) (lattice ys w)) := by
  have l := etch xs e hr z
  have r' := etch ys e ht w
  refine ⟨end_draft xs z e hr,end_draft ys w e ht,l.curve r',?_⟩
  rw [(g).dSq_comm]
  exact r'.curve l

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
