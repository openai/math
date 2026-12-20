module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.LabelDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Pair

/-!
# The bipartite test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Bi-invariant metric. -/
structure Bi (K : Type*) [MetricSpace K] [Group K] : Prop where
  left (a b c : K) : dist (a * b) (a * c) = dist b c
  right (a b c : K) : dist (a * c) (b * c) = dist a b

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked]
  {B H : C.Ob} {K : Type*} [MeasurableSpace K]

def TestCol (T : Label (B * B * H).End K) : Prop :=
  ((Slot.test₁ B H).lab T).Commutes ((Slot.test₂ B H).lab T)

/-- Bipartite test. -/
structure Test (T : Label (B * B * H).End K) : Prop where
  col : TestCol T
  row : TestCol ((Slot.revTest B H).lab T)

end OAI.NumberTheory.BSD.RADCOM.Split
