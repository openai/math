module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Console

/-!
# Core synchronization task
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

class Core : Prop where
  solve {F : Frame} [Copies F] {P : Type} [Fintype P] [Nonempty P]
    {ν : P → ℝ} {R : Rhythm ν} {S : Signals F} {r : R.Beat → Room S} :
    Clear r → (∀ i, TrivialCenter (r i).W) → R.Transfers r → Nonempty (Console r)

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
