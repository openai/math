module

public import OAI.NumberTheory.Langlands.BlochKato.Mirror
public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# Geometric hypotheses for grading with an engine
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (E : Engine B)

namespace Engine

/-- Grouped split law at all sites. -/
structure SplitOK : Prop where
  base : Split E.X
  remote (i p) : Split (E.remote.H i p)
  site (i d) : Split (E.H i d)

theorem SplitOK.flip {E : Engine B} (h : E.SplitOK) : E.flip.SplitOK where
  base := h.base
  remote i p := h.remote (!i) p
  site i _ := h.site (!i) _

end Engine

/-- Thermal references given by a nonnegative translation-invariant
tone on an additive group. -/
structure Tone.Bright (A : ALab finiteKit) (t : Tone A.lab) : Prop where
  nonneg (x y : A) : 0 ≤ t x y
  add (x y z : A) : t (x + z) (y + z) = t x y

/-- Such a reference on a product group where the cold fiber covers
the first group. -/
structure Tone.Veil (A M : ALab finiteKit) (t : Tone (A.prod M).lab) : Prop
    extends Tone.Bright (A.prod M) t where
  cold (x : A) : ∃ m : M, t (x, m) (0,0) = 0

end OAI.NumberTheory.Langlands.BlochKato
