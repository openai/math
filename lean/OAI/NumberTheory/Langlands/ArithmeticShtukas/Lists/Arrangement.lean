module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement

/-!
# Arrangement after folding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications

variable {n : ℕ} {Emb : Type} (d : Lists n Emb)

/-- The modifications read at a donor, after folding. The letter at `i` is
`d.turned θ f.turn i` (by definition). -/
def arrangement [NeZero n] (w : PanelData) (θ : Equiv.Perm Emb) (f : Fold d.Leg) :
    Arrangement n Emb d.Leg where
  order := f.order
  step i := ((d.letter i).map (θ ^ f.turn i : Equiv.Perm Emb)).toStep n
  aux := w
  rank_one _ := rfl
  nodup := f.nodup
  mem := f.mem

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
