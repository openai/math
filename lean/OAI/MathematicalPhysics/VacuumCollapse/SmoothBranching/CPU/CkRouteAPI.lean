module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkMapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PathsJourneyAPI

/-!
# Message prescription on the schedule

This links the actual chamber signals to the passage model. We start at
folded physical sources, before emission masks. There is a family of
journeys, carrying these sources through the wired passages. At the
receiving mark, the delivered messages agree (after spot cutoff) with
the chamber signal value.

For computing with the model, `source` and `tail` let us identify
the sources to all required orders. For extracting model signals
after one pass, allowing also some inputs not known to be in band,
we still get source cost control.

Cf. Cn3–4 and Ve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Code Cal
open Ribbons (mark)

open Paths
open scoped ContDiff

variable [Built] [Device] [Annual] [Schedule] [Ribbons] [Drum]

structure SentFold [Scale] [Quartic] (d : Hy ℝ) (n : Hy Fld) (E : Hy Terms)
    (g : Hy Gate) (i : Hy ℤ) (F : Hy CFld) : Prop where
  smooth : Ev (ContDiff ℝ ∞ F)
  support {x : Hy (V 4)} : Ev (F x ≠ 0) → Mic (0.72 * σ0) (mark g i) x
  cost (x : Hy (V 4)) : Typed 1 (4 * a + d - mapFee) F x
  source : (∀ k : Fin 4, Lit g i k (E k)) →
    ∀ x : Hy (V 4), Mic (0.8 * σ0) (mark g i) x →
      ‖F x - gateH g i ^ (4 * a) • qRoot n (orient E) x‖ ≺[powb] 1
  tail : (∀ k : Fin 4, Lit g i k (E k)) →
    ∀ x : Hy (V 4), Mic σ0 (mark g i) x ∨ ‖F x‖ ≺[powb] 1

def parcel [UIdx] (w : Wire) (j : ℤ) (F : Gate → ℤ → CFld) (J : Route → Journey) : Msg :=
  match recv w j with
  | none => 0
  | some (i, _) => ∑ alt : Fin 2 → Bool, let p := Route.mk w alt; (J p).last p (F w.src i)

def manifest [UIdx] (t : Terminal) (j : ℤ) (F : Gate → ℤ → CFld) (J : Route → Journey) : Msg :=
  ∑ w ∈ layout.wires with w.dst = t, parcel w j F J

class RouteAPI [Pass.Ink] [Quartic] [Signals] : Prop where
  arrives [Scale] (s : Shelf) (t : Hy Terminal) (j : Hy ℤ)
      {c d : Hy ℝ} {n : Hy Fld} {E : Hy Terms} :
    StampOn s t.gate j → ValidN n → Std YY c → SignalBall c E → Std YY d →
    (∀ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i → Ev (emit g i ≠ none) →
      Grant d E g i ∧ ∃ k : Fin 4, Lit g i k (E k)) →
    ∃ (F : Hy (Gate → ℤ → CFld)) (J : Hy (Route → Journey)),
      (∀ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i → Ev (emit g i ≠ none) →
        SentFold d n E g i (F g i)) ∧
      (∀ (p : Hy Route) (i : Hy ℤ) (y : Hy ℕ), Ev (p.wire.dst = t) →
        Recv p.wire j i y → JourneyOK n i y p (J p)) ∧
      ∀ x : Hy (V 4), Mic σ0 (mark t.gate j) x →
        ‖qSched n s E t.slot x - stampCut σ0 t.gate j x •
          deliver (inFace t.gate j t.slot) (manifest t j F J) x‖ ≺[powb] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
