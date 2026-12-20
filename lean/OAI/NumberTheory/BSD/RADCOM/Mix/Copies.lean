module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs

/-!
# Copies of mixed lanes

Hypothesis: on each direction, all lanes are copies of the same
pencil under coordinate renaming.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable {T : Tower} {W : Coh} {a : ℕ}

def LaneCopies (A : Lane a → Pen T W.C) : Prop :=
  ∀ ⦃l m : Lane a⦄, l.1 = m.1 → ∀ ⦃f : ℕ → ℕ⦄, (∀ j, f (μ l j) = μ m j) →
    ∃ e, (A l).IsoOn ((A m).ren (μsupp {l}) f) e (Pen.all (μsupp {l}))

class Copies (M : Mix T W a) : Prop where
  lanes : LaneCopies fun l => M.pen ⟨∅,{l}⟩

theorem copy (M : Mix T W a) [M.Copies] :
    LaneCopies fun l => M.pen ⟨∅,{l}⟩ :=
  Copies.lanes

end OAI.NumberTheory.BSD.RADCOM.Mix
