module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Stage semantics for positive primitive lifting rules

The representation arguments of P1 and P7 use elements built as arrows from variable
stages. Witnesses for existential formulas can be produced after **refining** the stage.
We give an abstract representation theorem allowing arbitrary such refinement data.
This is particularly close to P7, wave-presentations, proof of the lemma titled
"Representation by subgroups".
-/

@[expose] public section

universe u

namespace OAI.Logic.Langlands

open NumberTheory.Langlands

open scoped Ac

/-- A family of stages. At stage `i`, interpret `X` by arrows from `obj i` to `X`, modulo `nul`.
Witness lifting may use a refinement. -/
structure Stage (C : Ac.{u}) where
  I : Type u
  obj : I → C
  nul (i : I) (X : C) : AddSubgroup (Mor (obj i) X)
  nul_seq {i : I} {X Y : C} {a : Mor (obj i) X} (f : Mor X Y) :
    a ∈ nul i X → a ≫ₐ f ∈ nul i Y
  refines (j i : I) : Mor (obj j) (obj i) → Prop
  nul_refines {j i : I} {e} (h : refines j i e) {X} (a : Mor (obj i) X) :
    e ≫ₐ a ∈ nul j X ↔ a ∈ nul i X

namespace Stage

variable {C : Ac} (S : Stage C)

/-- Any system of subgroups compatible with refinement. -/
structure Pred (X : C) where
  sub (i : S.I) : AddSubgroup (Mor (S.obj i) X)
  nul_le (i : S.I) : S.nul i X ≤ sub i
  refines {j i} {e} (h : S.refines j i e) (a : Mor (S.obj i) X) :
    e ≫ₐ a ∈ sub j ↔ a ∈ sub i

/-- A realization of all stable predicates by subgroups.
Each rule individually requires only its premise, e.g. lifting only requires the given
local lifting. -/
structure Model extends ModelA C where
  pred {X} : S.Pred X → AddSubgroup (El X)
  map_iff {X Y} (f : Mor X Y) (p : S.Pred X) (q : S.Pred Y) :
    (∀ x, x ∈ pred p → act f x ∈ pred q) ↔
    ∀ i a, a ∈ p.sub i → a ≫ₐ f ∈ q.sub i
  mem_top {X} (p : S.Pred X) (h : ∀ i a, a ∈ p.sub i) (x) : x ∈ pred p
  mem_bot {X} (p : S.Pred X) (h : ∀ i, p.sub i ≤ S.nul i X) (x) : x ∈ pred p ↔ x = 0
  mem_inf {X} (p q r : S.Pred X)
    (h : ∀ i a, a ∈ r.sub i ↔ a ∈ p.sub i ∧ a ∈ q.sub i) (x) :
    x ∈ pred r ↔ x ∈ pred p ∧ x ∈ pred q
  mem_pre {X Y} (f : Mor X Y) (p : S.Pred X) (q : S.Pred Y)
    (h : ∀ i a, a ∈ p.sub i ↔ a ≫ₐ f ∈ q.sub i) (x) :
    x ∈ pred p ↔ act f x ∈ pred q
  lifts {X Y} (f : Mor X Y) (p : S.Pred X) (q : S.Pred Y)
    (h : ∀ i a, a ∈ q.sub i →
      ∃ j e b, S.refines j i e ∧ b ∈ p.sub j ∧ b ≫ₐ f - e ≫ₐ a ∈ S.nul j Y)
    (y) : y ∈ pred q → ∃ x, x ∈ pred p ∧ act f x = y

/-- Existence of stage models. -/
class Realization : Prop where
  exists_model {C : Ac.{u}} (S : Stage C) : Nonempty (Model.{u,u} S)

end Stage

end OAI.Logic.Langlands
