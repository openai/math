module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Loop.PulseLoop
public import OAI.NumberTheory.Langlands.BlochKato.SR.Lease
public import OAI.NumberTheory.Langlands.BlochKato.SR.Price
public import OAI.NumberTheory.Langlands.BlochKato.SR.Note
import OAI.NumberTheory.Langlands.BlochKato.SR.Stride
import OAI.NumberTheory.Langlands.BlochKato.SR.Render.Mute
import OAI.NumberTheory.Langlands.BlochKato.SR.Venue.Good.Audible
import OAI.NumberTheory.Langlands.BlochKato.SR.Chill
import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Offstage
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap

/-!
# Leased loops on air
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Arena.Loop
variable {A : Arena T} (l : A.Loop)

structure OnAir (l : A.Loop) : Prop extends l.Live where
  listens : A.Listens
  prices : A.toVenue.Prices

theorem onAir (h : T.Leased) : l.OnAir := by
  have live : l.Live :=
    l.live l.good.beat (l.good.guarantees h)
      (fun _ _ hv _ _ => Render.faithful_ok l.good hv)
  exact ⟨live,fun o _ _ _ _ g p w u => effort live.broadcast (l.good.audible o w p g u) g.valid,
    l.good.prices h⟩

end Arena.Loop
end OAI.NumberTheory.Langlands.BlochKato.SR
