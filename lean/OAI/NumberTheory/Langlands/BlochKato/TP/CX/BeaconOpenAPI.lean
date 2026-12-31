module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.BeaconAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.OpenTicket

/-!
# Open tickets from Beacon

Extension of Beacon API to inputs not necessarily solving the deep system.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

class BeaconOpenAPI (G : Type) [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G] : Prop where
  openTicket {I : Batch} {E : Point} {U P X : Hull E I G} {D ι : Type}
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
        Arc.OpenTicket S (Trial p.P) active z (gp.v.right D) gp.t gx.t P.spin
          {ζ | OpenSurf S active X.spin ζ} (OpenEdge S (gx.v.right D) X.spin)

theorem BeaconOpenAPI.beaconAPI {G : Type} [Group G] [TopologicalSpace G]
    [GalCompact G] [Stabilizers G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [HasContact G] [BeaconOpenAPI G] :
    BeaconAPI G := by
  constructor
  intro I E U P X D ι _ _ _ _ S p π m gp gx w wt active y z
    ok nat rp rx breeze mast recoil broad long yz ny nz
  exact (openTicket ok nat rp rx breeze mast recoil broad long yz ny nz).surface

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
