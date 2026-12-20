module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Card
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

variable {K : Type} [Field K]
variable {α β ξ : Type}

/-- One record over an alphabet. -/
structure Note (α : Type) where
  p : Fan.Base
  Y : Type
  read : α → Y

def Note.pre (g : β → α) (n : Note α) : Note β :=
  ⟨n.p, n.Y, n.read ∘ g⟩

/-- Disjoint outputs for two given fresh symbols. -/
def Note.Apart (n : Note (α × ξ)) (a b : ξ) : Prop :=
  ∀ x y : α, n.read (x,a) ≠ n.read (y,b)

/-- One matrix observation over an alphabet. -/
structure Hit (K : Type) [Field K] (α : Type) where
  card : Charge.Card K
  good : card.Good
  sym : α → card.X
  col : Fan.Base
  row : Fan.Base
  width : dist col row = card.H

def Hit.pre (g : β → α) (h : Hit K α) : Hit K β :=
  { h with sym := h.sym ∘ g }

/-- A submission under packet(s) with joint alphabet `α`.
`ξ` is the fresh alphabet. Use finite nonempty `α`, `ξ`. -/
structure Show (K : Type) [Field K] (α ξ : Type) where
  I : Type
  J : Type
  [manyI : Fintype I]
  [manyJ : Fintype J]
  hit : I → Hit K ξ
  note : J → Note (α × ξ)
  separate (a b : ξ) (hne : a ≠ b) : ∃ j, (note j).Apart a b

attribute [instance] Show.manyI Show.manyJ

/-- Total budget for archimedean height excess at scale 1. -/
def Show.charge (q : Show K α ξ) : ℝ :=
  ∑ i, (q.hit i).card.budget

end OAI.NumberTheory.BSD.RADCOM.Rostrum
