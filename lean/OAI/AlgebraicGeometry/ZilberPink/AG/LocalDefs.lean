module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Subtype
public import OAI.AlgebraicGeometry.ZilberPink.AG.QSupport

/-!
# Local morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y]

/-- Zariski neighborhoods. -/
abbrev znhds (x : X) := @nhds X (zar X) x

@[fun_prop] def MorphAt (f : X → Y) (x : X) : Prop :=
  ∃ (s : Set X) (h : ZO s), x ∈ s ∧
    letI : Fact (ZLC s) := ⟨h.zlc⟩
    Morph (s.domRestrict f)

variable [QForm X] [QForm Y]

/-- Topology pulled back from qmodel. -/
@[implicit_reducible]
def qzar (X : Type) [Var X] [QForm X] : TopologicalSpace X :=
  .induced qsupp inferInstance

/-- q-Zariski neighborhoods. -/
abbrev qnhds (x : X) := @nhds X (qzar X) x

/-- Regular and Galois-equivariant on a q-open neighborhood,
or equivalently a q-morphism on such a neighborhood. -/
@[fun_prop] def QMorphAt (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in qnhds x, MorphAt f y ∧ ∀ σ, qconj σ (f y) = f (qconj σ y)

end OAI.AlgebraicGeometry.ZilberPink.AG
