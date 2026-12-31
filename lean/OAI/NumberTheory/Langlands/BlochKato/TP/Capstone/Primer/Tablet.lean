module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Tablet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance

/-!
# The actual primitive tablet for PP

In particular its seam-joint uses the unbounded ideal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

def tablet (D : Cadre K) (p : ℕ) [Fact p.Prime] : Marquetry.Tablet K D.E.R where
  M n := D.M (digit p n)
  X n := D.X (digit p n)
  j n i j e := ideal D (digit p n) i j e
  down h := D.map (digit.down p h)

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer
