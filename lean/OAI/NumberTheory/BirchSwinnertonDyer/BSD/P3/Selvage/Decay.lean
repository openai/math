module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Amount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut

/-!
# A tail-cost criterion

`Decay` requires vanishing total length of the single tail slot at
each twist (left endpoint fixed). See DecayLemmas for passage to
the limit in comparisons of slots.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter Topology
open scoped ENNReal

@[expose] public section
noncomputable section
namespace BSD.P3.Selvage
open SharedCat P2

variable {C : Type*} [Category* C] [Abelian C]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {κ : Type*}

def Decay (L : Len C ℝ≥0∞) (R : ChDiagram T C) (c : κ → Cut T) (l : Filter κ) : Prop :=
  ∀ d, Tendsto (fun t => amount L ((KSlot R [c t]).obj (d + (c t).val))) l (𝓝 0)

variable (s : Cut Seam) (t : ℝ)

def core : Cut Seam := ⟨s.val.cut t, Seam.cut_nonneg s.2 t⟩
def fringe : Cut Seam := ⟨s.val - s.val.cut t, sub_nonneg.mpr (Seam.cut_le s.2 t)⟩

lemma core_le : core s t ≤ s := Seam.cut_le s.2 t
lemma core_compact : (core s t).val.Compact := s.val.cut_compact t
lemma fringe_core : fringe s t + core s t = s := Subtype.ext (sub_add_cancel ..)

end BSD.P3.Selvage

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
