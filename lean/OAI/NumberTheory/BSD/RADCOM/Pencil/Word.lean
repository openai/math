module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} [C.Tensor]

/-- Closure conditions sufficient to iterate products of systems valued in V. -/
structure WordClosed (V : C.Ob → Prop) : Prop extends KClosed V where
  one : V 1
  mul {X Y} : V X → V Y → V (X * Y)
  flat {X} : V X → X.Flat

theorem wordClosed_true [C.Biexact] : WordClosed (fun _ : C.Ob => True) where
  zero := trivial
  plus _ _ := trivial
  kernel _ _ _ _ := trivial
  one := trivial
  mul _ _ := trivial
  flat _ := Biexact.flat _

variable [C.Tag]

def Colors (F : Pen T C) (s : Set ℝ) : Prop :=
  F.All fun X => X.Colors s

variable [C.Linear KB]
variable {ι : Type} (P : Finset ι → Pen T C) (color : ι → Set ℝ)

/-- Assumptions on one finite set of letters; these suffice for
constructing the product module at S. Only refer to P on empty
and singleton sets. -/
structure WordInput (S : Finset ι) (V : C.Ob → Prop) : Prop where
  closed : WordClosed V
  unit : (P ∅).IsOne
  ex {i} : i ∈ S → (P {i}).Ex
  linear {i} : i ∈ S → (P {i}).Linear
  valued {i} : i ∈ S → (P {i}).All V
  nonempty {i} : i ∈ S → (P {i}).dom.Nonempty
  colors {i} : i ∈ S → (P {i}).Colors (color i)
  ink {i} : i ∈ S → (color i).Nonempty
  disjoint {i j} : i ∈ S → j ∈ S → i ≠ j → Disjoint (P {i}).supp (P {j}).supp
  separate {i j} : i ∈ S → j ∈ S → i ≠ j → Disjoint (color i) (color j)

variable [DecidableEq ι]

/-- Strict family of products on subsets. -/
structure StrictOn (S : Finset ι) : Prop where
  unit : (P ∅).IsOne
  ex {a} : a ⊆ S → (P a).Ex
  linear {a} : a ⊆ S → (P a).Linear
  colors {a} : a ⊆ S → (P a).Colors (⋃ i ∈ a, color i)
  product {a b} : a ⊆ S → b ⊆ S → Disjoint a b →
    (P (a ∪ b)).Product (P a) (P b)

structure WordOutput (Q : Finset ι → Pen T C) : Prop where
  empty : Q ∅ = P ∅
  singleton (i) : Q {i} = P {i}
  strict {S V} : WordInput P color S V → StrictOn Q color S
  fixed {S V} : WordInput P color S V → StrictOn P color S → Q S = P S
  valued {S V} : WordInput P color S V → (Q S).All V
  nonempty {S V} : WordInput P color S V → (Q S).dom.Nonempty

/-- Simultaneous products of words, preserving any input that's already strict. -/
def word : Finset ι → Pen T C :=
  Classical.epsilon (WordOutput P color)

/-- Existence service. -/
class WordService : Prop where
  build {T : Tower} [T.Laws] {C : Sheet} [C.Tensor] [C.Reg] [C.Tag]
      [C.Linear KB] [C.Compatible KB] {ι : Type} [DecidableEq ι]
      (P : Finset ι → Pen T C) (color : ι → Set ℝ) :
    ∃ Q, WordOutput P color Q

variable [WordService] [T.Laws] [C.Reg] [C.Compatible KB]

theorem word_spec : WordOutput P color (word P color) :=
  Classical.epsilon_spec (WordService.build ..)

theorem word_empty : word P color ∅ = P ∅ := (word_spec ..).empty

theorem word_singleton (i) : word P color {i} = P {i} := (word_spec ..).singleton i

variable {P color} {S : Finset ι} {V : C.Ob → Prop}

theorem WordInput.word_strict (h : WordInput P color S V) :
    StrictOn (word P color) color S :=
  (word_spec ..).strict h

theorem WordInput.word_fixed (h : WordInput P color S V) :
    StrictOn P color S → word P color S = P S :=
  (word_spec ..).fixed h

theorem WordInput.word_valued (h : WordInput P color S V) :
    (word P color S).All V := (word_spec ..).valued h

theorem WordInput.word_nonempty (h : WordInput P color S V) :
    (word P color S).dom.Nonempty := (word_spec ..).nonempty h

end OAI.NumberTheory.BSD.RADCOM.Pen
