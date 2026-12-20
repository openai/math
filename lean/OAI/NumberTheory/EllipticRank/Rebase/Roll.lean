module
public import OAI.NumberTheory.EllipticRank.Rebase.Datum
public import OAI.NumberTheory.EllipticRank.Rebase.Glass
public import OAI.NumberTheory.EllipticRank.Rebase.Emits
public import OAI.NumberTheory.EllipticRank.Rebase.Strata
public import OAI.NumberTheory.EllipticRank.Rebase.Total
public import OAI.NumberTheory.EllipticRank.Rebase.Value
public import OAI.NumberTheory.EllipticRank.Rebase.Current
public import OAI.NumberTheory.EllipticRank.Down.SoundScan

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

variable (z : Plates true) [Rooted z]

def roll : Rolling z where
  printing := Span.printing
  pages b := show Pages b.paper from ⟨⟩
  total := Span.total
  grid := Span.grid
  strut _ _ _ := rfl

/-- Finer cuts and prices. -/
theorem roll_sound : (roll z).Sound where
  bounded h := Span.bounded _ _ h
  cuts h := Span.cuts _ _ h
  price _ m := Span.sale _ m

/-- Joint rank comparison. -/
theorem roll_soundScan : (roll z).SoundScan := by
  intro b
  obtain ⟨c,d,e,i⟩ := b.fill
  refine ⟨c,d,e,?_⟩
  intro s hs _ p hp I _ t A lt la h f _
  exact (add_le_add (add_le_add (b.current hs hp lt la h f) (c.current hs hp lt la h f))
    (d.current hs hp lt la h f)).trans (i _)

end OAI.NumberTheory.RankCircuits.Square
