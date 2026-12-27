module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs

/-! # Reindexing, growing and tensoring at the coefficient level -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4

open P2 Log SharedCat

variable {α β I J K : Type}
variable {R : Realization} [R.World] {b : Budget α} {c : Budget β}
variable {B : α → AxBlock ℝ I}

namespace House

/-- Arbitrary reindexing and growing supports. -/
abbrev grow {C : β → AxBlock ℝ J} (r : β → α) (le : (b.comp r).Le c)
    (hs : ∀ i, (B (r i)).s ⊆ (C i).s) :
    House R b B ⥤ House R c C :=
  VP.pull r le fun i => R.live.mono (hs i)

/-- Reindexing, unchanged support. -/
abbrev pull (B : α → AxBlock ℝ I) (r : β → α) (le : (b.comp r).Le c) :
    House R b B ⥤ House R c (fun i => B (r i)) :=
  VP.pull r le fun _ => le_rfl

/-- Tensor within a plot from disjoint supports. -/
abbrev tensor {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
    (h : ∀ i, Forked (B i).s (C i).s (D i).s) :
    BiAdd (House R b B) (House R b C) (House R b D) :=
  R.live.tensor h

end House
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
