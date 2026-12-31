module

public import OAI.NumberTheory.Langlands.BlochKato.Mirror

/-!
# Orientation switch preserving state type
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Engine

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (E : Engine B)

/-- Same engine or flipped. -/
@[instance_reducible] def orient (o : Bool) : Engine B where
  X := E.X
  free := by cases o; exact E.free; exact E.flip.free
  remote := by cases o; exact E.remote; exact E.flip.remote
  rel := by cases o; exact E.rel; exact E.flip.rel
  axis := by cases o; exact E.axis; exact E.flip.axis
  ray := by cases o; exact E.ray; exact E.flip.ray
  H := by cases o; exact E.H; exact E.flip.H
  J := by cases o; exact E.J; exact E.flip.J
  pay := by cases o; exact E.pay; exact E.flip.pay
  w := by cases o; exact E.w; exact E.flip.w
  dark := by cases o; exact E.dark; exact E.flip.dark

@[simp] theorem orient_false : E.orient false = E := rfl
@[simp] theorem orient_true : E.orient true = E.flip := rfl

end OAI.NumberTheory.Langlands.BlochKato.Engine
