module

public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger

/-!
# Interface: mixture lemma at grids

From section reserves and a mixture recording, builds the ledger;
i.e. purely lattice/finite-grid part. Then X7 applies via
`Ledger.Theorem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Slate

open HS Section

variable {D : DivSys} {F : Fam D} {L : Bool → Lottery}
  {H : Type} [NormedAddCommGroup H]

def ledger (S : Slate F L) (d : F.Generic → H) (c : ℝ) : Ledger F.Generic H where
  h := S.axis false
  v := S.axis true
  Regular := F.Regular
  d x := d x - d ⊥
  c := c

structure Grids : Prop where
  trial {D : DivSys} (F : Fam D) [F.Sound] : F.TrialFacts
  project {D : DivSys} {F : Fam D} [F.Sound] {L} (S : Slate F L) : S.Projection
  ledger_valid {D : DivSys} {F : Fam D} [F.Sound] {L} {S : Slate F L}
      {H : Type} [NormedAddCommGroup H]
      {d : F.Generic → H} {c : ℝ} (h : S.Decoupled) (hr : S.Records d c) :
    (S.ledger d c).Valid

end OAI.NumberTheory.Langlands.BlochKato.Slate
