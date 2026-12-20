module

public import OAI.NumberTheory.BSD.C07.Horiz.BookBasis
public import OAI.NumberTheory.BSD.C07.Horiz.Valid
public import OAI.NumberTheory.BSD.C07.OK.Basic
public import OAI.NumberTheory.BSD.AG.Metric.SupOrd
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.AG.Deck.Defined

/-!
# Literal realizations

`canon` is a choice of literal coordinates for each width. On valid
widths, we will prove this choice is good (`Book.Good`). Thus it
expresses the truncated sections in bases small in both directions.
On PD widths these are just the true ordinary sections.

`Page`s give a convenient way to compute with families of columns.
They are like homogeneous elements with a budget and a literal index
space. They correspond to *matrices* into the chosen coordinate book.
Using them makes compatibility short: apply both sides of an identity
to a typical page, then use the basis page.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

open RankCircuits RankCircuits.EC ShaFiniteness Lit Filter
open scoped ComplexOrder

-- Local: no need here for restriction of scalars along intermediate
-- fields as a fallback (can make failed typeclass searches expensive).
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

open Classical in
/-- The truncated section space: zero outside the PD cone.
Eventual closure under multiplication by sections in valid widths. -/
def trunc (E : Geo) (J : Scope) (W : Width) (D : ℕ+) : Submodule Kalg MarkVal :=
  if W.PD J then sections E false (K D • W) else ⊥

/-- A page of columns with budget `d`. -/
structure Page (E : Geo) (J : Scope) (W : Width) {X : Space}
    (v : ∀ D, X.idx D → MarkVal) (d : Budget ⊤) : Prop where
  valid : Valid J W
  grade : X.grade = J.card
  mem : ∀ᶠ D in dlarge, ∀ j, v D j ∈ trunc E J W D
  defined : ∃ F : Amb, NumberField F ∧ Complex.I ∈ F ∧
    ∀ᶠ D in dlarge, ∀ j, DefinedOrd E (K D • W) F (v D j)
  bound : ∃ u : ℕ+ → World → ℝ, Allow u d ∧
    ∀ᶠ D in dlarge, (∀ w, 0 ≤ u D w) ∧ ∀ w j, supOrd E (K D • W) w (v D j) ≤ u D w

/-- A good coordinate book. Includes validity. -/
structure Book.Good (B : Book) (E : Geo) (J : Scope) (W : Width) : Prop where
  basis : ∀ᶠ D in dlarge, B.IsBasis D (trunc E J W D)
  page : Page E J W B.vec 0
  bound : ∃ u : ℕ+ → World → ℝ, Allow u 0 ∧
    ∀ᶠ D in dlarge, (∀ w, 0 ≤ u D w) ∧ ∀ w : World, ∀ s ∈ trunc E J W D, ∀ i,
      w.v (B.read D s i) ≤ u D w * supOrd E (K D • W) w s

namespace Book

/-- One level, used to assemble books. -/
structure Entry (ι : Type) where
  vec : ι → MarkVal
  read : MarkVal →ₗ[Kalg] (ι → Kalg)

instance (ι : Type) : Nonempty (Entry ι) := ⟨⟨0, 0⟩⟩

abbrev Table (X : Space) := ∀ D, Entry (X.idx D)

@[implicit_reducible] def ofTable (X : Space) (t : Table X) : Book :=
  ⟨X, fun D => (t D).vec, fun D => (t D).read⟩

end Book

end OAI.NumberTheory.BSD.Horiz
end
end

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

open RankCircuits.EC

/-- Choice of a coordinate book. -/
def canon (E : Geo) (J : Scope) (W : Width) : Book :=
  Classical.epsilon fun B : Book => B.Good E J W

theorem canon_spec {E : Geo} {J : Scope} {W : Width} (h : ∃ B : Book, B.Good E J W) :
    (canon E J W).Good E J W :=
  Classical.epsilon_spec h

end OAI.NumberTheory.BSD.Horiz
