module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Platform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP

/-!
# Explicit differential for Plate diagrams

A layout writes each row as a finite sum of arrows (with multiplicities).
Over ℚ, export a Plate diagram to a specification Diagram via such a Layout;
over Qbar similarly for Test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage



variable {R S : Type} [CommRing R] [CommRing S]

structure Layout (D : Dia (QP R)) where
  [fin : Fintype D.I]
  E : D.I → Type
  [edges (i : D.I) : Fintype (E i)]
  dst (i : D.I) : E i → D.I
  c (i : D.I) : E i → ℤ
  arrow (i : D.I) (e : E i) : (spaceQP (D.X i)).Hom (spaceQP (D.X (dst i e)))
  run (i : D.I) {M : Type} [AddCommGroup M] (f : (Σ j, D.X i ⟶ D.X j) → M) :
    (D.δ i).run f = ∑ e, c i e • f ⟨dst i e, unspaceQPHom (arrow i e)⟩

namespace Layout

variable {D : Dia (QP R)}

@[instance_reducible]
def bc (L : Layout D) (r : R →+* S) : Layout (D.bc r) where
  fin := L.fin
  E := L.E
  edges := L.edges
  dst := L.dst
  c := L.c
  arrow i e := (L.arrow i e).bc r
  run i _ _ f := L.run i (fun a => f ⟨a.1, a.2.bc r⟩)

@[instance_reducible]
def grid (L : Layout D) : Grid R where
  I := D.I
  fin := L.fin
  deg := D.deg
  X i := spaceQP (D.X i)
  E := L.E
  edges := L.edges
  dst := L.dst
  c := L.c
  arrow := L.arrow

@[instance_reducible]
def diagram {D : Dia (QP ℚ)} (L : Layout D) : Diagram where
  toGrid := L.grid
  nice i := space_nice (D.X i)

@[instance_reducible]
def test {D : Dia (QP Qbar)} (L : Layout D) : Test where
  toGrid := L.grid
  onSite i := onSite (D.X i)

lemma diagram_geo {D : Dia (QP ℚ)} (L : Layout D) :
    L.diagram.geo = (L.bc (algebraMap ℚ Qbar)).test := rfl

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
