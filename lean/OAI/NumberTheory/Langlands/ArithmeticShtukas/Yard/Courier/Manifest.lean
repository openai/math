module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.Sash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.ThroughPad

/-!
# Haul the ambient wire and mounted cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]
namespace Courier
open Passage Passage.Ribbon
variable (q : Courier)

open Vista
variable {w : Height} (u : (q.ink w).Adder) (v : (q.ink' w).Adder)

abbrev frame (p) := u.packet (q.eye w) p
abbrev frame' (p) := v.packet (q.eye' w) p

lemma sail (p : q.PP) (y) :
    (q.wears p u v).dye w ((q.frame u p).q.pull y) =
      (q.frame' v (q.pkt p)).q.pull ((q.spool p).dye w y) :=
  (q.holds_pad p ..).sail (packetPad_fits ..) (packetPad_fits ..) y

variable {p r : q.PP} {f : q.M p r}

lemma carry {g : q.D.B.Arr (q.frame u p).wire (q.frame u r).wire}
    (h : (q.ink w).ok g) (s : (q.frame u p).Fits (q.frame u r) g ((q.eye w).map f.eval)) :
    ∃ g', (q.ink' w).ok g' ∧
      (q.frame' v (q.pkt p)).Fits (q.frame' v (q.pkt r)) g' ((q.eye' w).map (q.mat f).eval) ∧
      (q.wears p u v).Sews (q.wears r u v) g g' := by
  have e := (q.wears p u v).sews_forward (q.wears r u v) g
  refine ⟨_, (q.safe_wears p ..).forward (q.safe_wears r ..) h, ?_, e⟩
  exact (square_iff (packetPad_fits ..) (packetPad_fits ..)).mpr <|
    (q.holds_pad p ..).sends (q.holds_pad ..) e (q.sews_eval f)
      ((square_iff (packetPad_fits ..) (packetPad_fits ..)).mp s)

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
