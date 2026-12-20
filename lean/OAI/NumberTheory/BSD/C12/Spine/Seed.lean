module

public import OAI.NumberTheory.BSD.C12.Spine.Payload
public import OAI.NumberTheory.BSD.C09.Energy.Spec
public import OAI.NumberTheory.BSD.C08.Diag.Def

/-!
# Energy input from payload

Isolate the dependency from the kernel of a unit mask and collision.
This is over the same system as the payload, before upgrade to mesh
tickets. In particular this gives richness over that system,
without using the analytic energy estimate.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD

class C12.Seed [RFClosed] : Prop where
  exists_kernel {S : ArithSys} {E : Geo} {G : PhaseGroup} (p : C07.Payload S E G) :
    ∃ T : Kernel S.A G,
      T.Good p.r ∧ T.rho = 1 ∧
      T.cost.Good ∧ T.cost.Bands ∧ T.cost.Collision (fun l => frobTrace E l)

theorem C07.Payload.rich [RFClosed] [C12.Seed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
    (p : C07.Payload S E G) : p.r.Rich := by
  obtain ⟨T, hT, _⟩ := C12.Seed.exists_kernel p
  exact hT.rich

end OAI.NumberTheory.BSD
