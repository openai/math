module
public import OAI.NumberTheory.EllipticRank.Down.SoundScan
public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges
public import OAI.NumberTheory.EllipticRank.Low.Render

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth ScaleSeq HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.EllipticRank

/-- Came through a gauge-corrected raw trial, a rebase, then a render. -/
def History (y : Trial true) :=
  ∃ (z : Plates true) (_ : Rooted z) (r : Rolling z) (b : Span z)
    (s : Low.Scope (r.trial b).toParams)
    (parts : Low.KitParts s.drop)
    (_ : Low.Render (r.trial b).toPlates s parts),
    ∃ pages : Pages parts.out,
      y = ⟨parts.out,pages⟩ ∧
      Gauges z ∧ r.SoundScan ∧
      s.L.Mod (hlog (hcard z.L)) ∧ Testable z.L

end OAI.NumberTheory.RankCircuits.Square
