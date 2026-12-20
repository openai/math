module

public import OAI.NumberTheory.BSD.Central.Deck.Ext
public import OAI.NumberTheory.BSD.Central.Arith.TransportLinear
public import OAI.NumberTheory.BSD.C03.Strong.Accompanies
public import OAI.NumberTheory.BSD.C03.Strong.Ops

/-!
# A two-step extension for the variation theorem

The second arrow goes to an unrestricted ultralimit ("inner").
We keep this diagonal data to allow simultaneous lifting arguments;
but the reference neutral stage is that of the original deck.

No requirement of trimming after the limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck

open Filter

variable {G : PhaseGroup}

structure Plot (D P : Deck G) where
  B : Deck G
  e : D.Ext B
  z : B.Ext P
  tr : AC.Transport (hyperfilter ℕ) (fun _ => B.A) P.A
  [isLimit : tr.IsLimit]
  linear : tr.Linear (fun _ => B.k) P.k
  diag : tr.Accompanies z.F (fun _ => AC.Strong.id B.A)

attribute [instance] Plot.isLimit

end OAI.NumberTheory.BSD.Deck
