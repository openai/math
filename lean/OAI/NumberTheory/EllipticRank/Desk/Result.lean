module
public import OAI.NumberTheory.EllipticRank.Desk.History
public import OAI.NumberTheory.EllipticRank.Desk.Album
public import OAI.NumberTheory.RankCircuits.Archive.Record

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX
set_option synthInstance.maxSize 4096

open XTR Square

/-- Desk's output contract. For a suitable standard price constant, every filing (with that
constant) and concert can be served with one station having both album and history. -/
def Arranges :=
  ∃ k : ℝ, 10^12 ≤ k ∧
    ∀ z : Filing, z.K0 = std k → ∀ p : Concert,
      ∃ d : Dock z.params, Nonempty (Album d.station p) ∧ History d.station.toTrial

end OAI.NumberTheory.EllipticRank.Desk
