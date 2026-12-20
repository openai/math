module

public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Negative
public import OAI.NumberTheory.BSD.C13.Casting.Tail
public import OAI.NumberTheory.BSD.C13.Conserve.API
public import OAI.NumberTheory.BSD.C07.Payload.Calibration

/-!
# Exposure API

Lift a good-gate cone compatibly to a total system compared with a
calibrated raw kit. The cut is *one and the same* everywhere:
all above-gate widths for admissibility, entire tail for evaluation
and flatness.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open C07 OrderDual

variable [RFClosed]

class ExposureAPI : Prop where
  expose {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup} {B : Box}
      {L : Layout X d} {D : Kit S X.E G (Fin d)}
      {F : BLex (widthChart X.E L.total) S.A} {T : Tiles} {lg : Light L.totalSplit F}
      {I : Inlay T lg} {p : Pattern d F.gen.Cutᵒᵈ}
      (N : Negative L B D I p)
      {K : ℝ} {P : Probes X.E S.A.N}
      (hd : 0 < d) (ok : D.Valid K) (hp : P.Good S.k.N)
      (cal : D.Calibrated P (fun g => g))
      (lin : F.IsLinear S.k)
      (good : ∀ ⦃W⦄, L.totalSplit.pos W → F.Good W)
      (g : Gate B) (gate : GoodGate D.pkt g) (σ : Label d) :
    ∃ U : F.RCut,
      (∀ ⦃W⦄, L.totalSplit.inTail (g.base L.pairs) W → U.Good W) ∧
      (∀ ⦃W⦄, L.totalSplit.inTail (g.base L.pairs) W →
        toDual (U.eval W) = (p.eval W).cone B g.l g.e σ) ∧
      ∀ ⦃a c⦄, g.Above a c → I.Admissible P L.pairs a c U

alias Negative.expose := ExposureAPI.expose

end OAI.NumberTheory.BSD.C13.Casting
