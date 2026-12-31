module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Gem

/-!
# Which special issuances are needed?
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter NumberField MeasureTheory
open Real (log exp)
open scoped Topology RealInnerProductSpace Classical

set_option autoImplicit false


/-- Relative lengths on the two edges. -/
abbrev Lengths := Pole → {x : ℝ // 0 < x}

def standardLength : Lengths := fun _ => ⟨1,one_pos⟩

def Cone.hood (C : Cone) (r : Lengths) : Hood where
  side d := some ⟨(C.edge d).slope,(r d).val,(r d).property⟩
  lt _ _ l h := by rw [← Option.some.inj l,← Option.some.inj h]; exact C.lt

namespace Literal

variable [VerticalSystem] {V : Venue}

/-- Hilt for the Gem. -/
abbrev point (p : Palette) (hp : p.F ∈ V.fields) (o : Pole) (C : Cone) (r : Lengths) :
    Hilt V := ⟨V.ap,o,C.hood r,p,hp⟩

/-- Two kinds of promoted issuance for this palette.
Any outward normal lengths. Both edges finite.
The caller separately checks field access. -/
structure Stocked (P : File V → Prop) (p : Palette) : Prop where
  spark (hp : p.F ∈ V.fields) (o : Pole) (C : Cone) (b : Band) (N : ℕ) (hn : 0 < N) :
    letI := p.toGrid.die_nonempty hn
    ∃ r, P ((point p hp o C r).spark b N).file
  marker (hp : p.F ∈ V.fields) (o : Pole) (C : Cone)
      {I : Type} [Finite I] (m : Mark I) (G : ℝ) (h : m.Gap G) :
    ∃ r, P ((point p hp o C r).marker m G).file

lemma stocked_special (E : Set Palette) (p : Palette) (h : p ∈ E) :
    Stocked (V := V) (special E) p where

  spark hp o C b N hn :=
    ⟨standardLength,_,.spark (point p hp o C _) b N h hn,rfl⟩
  marker hp o C _ _ m G h :=
    ⟨standardLength,_,.marker (point p hp o C _) m G h,rfl⟩

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
