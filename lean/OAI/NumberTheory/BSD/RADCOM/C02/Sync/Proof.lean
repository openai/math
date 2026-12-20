module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Core
public import OAI.NumberTheory.BSD.RADCOM.C02.FestivalPlan
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Graph
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Raw
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Separator
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Scale

/-!
# Assembly of the finite metric stage
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

private lemma Console.windows {F : Frame} [Copies F] {P : Type} [Nonempty P]
    {ν : P → ℝ} {R : Rhythm ν} {S : Signals F} {r : R.Beat → Room S}
    (c : Console r) (h : ∀ i, (r i).W.Windows) :
    c.g.stage.Windows :=
  c.g.windows (fun v => (c.wire v).p.windows (fun _ => Web.Windows.scaled (h _) _))

theorem sync [Core] : Synchronization where
  finish := by
    intro C D K M A _ hA
    have := Tape.local_nonempty K hA
    rintro ⟨R, F, inst, S, r, clear, transfers, windows, triv, sep, graphs, b, holds, rep⟩
    obtain ⟨c⟩ := Core.solve clear triv transfers
    exact ⟨c.g.stage, ⟨c.windows windows, c.sep sep, c.graph _ graphs⟩,
      c.anchored b holds, c.raw b holds rep⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
