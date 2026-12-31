module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Ticket
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Jolt
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Mast
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Breeze.Rustle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Recoil
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Nation
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LongBlocks

/-!
# Beacon for ticket transfer

Interface. See `CX.beacon` for proof.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

class BeaconAPI (G : Type) [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G] : Prop where
  ticket {I : Batch} {E : Point} {U P X : Hull E I G} {D ι : Type}
      [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
      {S : Finset (Place ℚ)} {p : Panel G} {π : I.Blocks}
      {m : Dock U P X} {gp : Gambit P.F (D × ι)} {gx : Gambit X.F (D × ι)}
      {w : Wind ι} {wt : Wind Unit}
      {active : ℕ → Prop} {y z : ℕ} :
    p.OK → Nation p m →
      gp.Right S P.spin w wt → gx.Right S X.spin w wt → Breeze S wt →
      Mast p S π m gp.r gx.r → Regen.Recoil p S π m gp gx →
      (∀ v, Place.infinite v ∈ S) → LongBlocks π →
      y ≠ z → ¬ active y → ¬ active z →
        Arc.Ticket S (Trial p.P) active z (gp.v.right D) gp.t gx.t P.spin
          {ζ | Surface S active (gx.v.right D) X.spin ζ}

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
