module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed

/-!
# Binding

Raw data of a coefficient system on null seams with a stagewise comparison
to an original rectangular system. Alongside the validity predicates to come,
this is a family of jackets, but integrated for seamless functorial use.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

structure Binding (D : Cadre K) (P : Packets K) where
  M : Coef → Ob D.E.R
  X : ∀ U, Paint K → Submodule D.E.R (M U)
  map : ∀ {U V : Coef}, (U →+ V) → (M U →ₗ[D.E.R] M V)
  map_id : ∀ U : Coef, map (AddMonoidHom.id U) = .id
  map_comp : ∀ {U V W : Coef} (g : V →+ W) (f : U →+ V), map (g.comp f) = (map g).comp (map f)
  map_add : ∀ {U V : Coef} (f g : U →+ V), map (f + g) = map f + map g
  goes : ∀ {U V : Coef} (f : U →+ V) (d), P.Null d → X U d ≤ (X V d).comap (map f)
  ink : ∀ U, D.M U → M U

variable {D : Cadre K} {P : Packets K}

namespace Binding

variable (L : D.Binding P)

@[instance_reducible]
def fixed : Fixed K where
  P := P
  b := D.b
  pos := D.pos
  E := D.E
  M := L.M
  X := L.X
  map := L.map
  map_id := L.map_id
  map_comp := L.map_comp
  map_add := L.map_add
  goes := L.goes

/-- Naturality of ink on stages. -/
def Natural : Prop :=
  ∀ {U V : Coef} (f : U →+ V) ⦃d x⦄, x ∈ D.X U d →
    L.ink V (D.map f x) = L.map f (L.ink U x)

end Binding
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
