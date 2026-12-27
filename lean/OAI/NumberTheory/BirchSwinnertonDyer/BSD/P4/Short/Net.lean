module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BumpLight

/-!
# Test nets

We need naturality of slot calculations over many plots, in several forms:

* further reindexing
* intertwining vertical twist changes
* intertwining coefficient endomorphisms.

We arrange all this via a single quiver of tests and walks and work in the
category of representations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

open Log

variable {α β γ : Type}

/-- Net over one budget. -/
structure Net (b : Budget α) where
  Test (β : Type) (r : β → α) : Type
  Walk {β γ : Type} (r : β → α) (s : γ → β) (a : Test β r) (d : Test γ (r ∘ s)) : Type

abbrev repIx (r : β → α) : β × ℕ → α × ℕ := fun z => (r z.1, z.2)

namespace Net

variable {b : Budget α} (N : Net b)

structure Pt where
  index : Type
  r : index → α
  test : N.Test index r

structure Link where
  src : N.Pt
  index : Type
  s : index → src.index
  test : N.Test index (src.r ∘ s)
  walk : N.Walk src.r s src.test test

abbrev Link.tgt {N : Net b} (e : N.Link) : N.Pt :=
  ⟨e.index, _, e.test⟩

abbrev shape : Shape := ⟨N.Pt,N.Link,Link.src,Link.tgt⟩


variable {N}

abbrev Pt.budget (i : N.Pt) : Budget i.index := b.comp i.r

abbrev Pt.rr (i : N.Pt) := repIx i.r
abbrev Link.ss (e : N.Link) := repIx e.s
abbrev Pt.full (i : N.Pt) := i.budget.bump

theorem Pt.lift (i : N.Pt) : (b.bump.comp i.rr).LinLe i.full :=
  .refl _

theorem Link.lift (e : N.Link) : (e.src.full.comp e.ss).LinLe e.tgt.full :=
  .refl _

end Net
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
