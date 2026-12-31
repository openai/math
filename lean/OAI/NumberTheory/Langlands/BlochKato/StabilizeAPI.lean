module

public import OAI.NumberTheory.Langlands.BlochKato.Ambient.Stabilize
public import OAI.NumberTheory.Langlands.BlochKato.Swap

/-!
# The stabilization theorem
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections.Packet Mark EN

/-- Stabilizing a centered nominal system gives an entropy geometry;
all its state spaces are isometrically realized on any placements, with
image *exactly* all supported parallel points. It has the quantitative
swap property. -/
class StabilizeAPI : Prop where
  stabilize {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]
    [CAT0 X] [CompleteSpace X] [Compatible X] (M : Ambient X) (hm : M.Law) :
    M.StabSpec ∧ Swap M.stab ∧ (CAT0Cone X → IsCone M.stab)

namespace Ambient.Law

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]
    [CompleteSpace X] [Compatible X] {M : Ambient X} [StabilizeAPI]

theorem stabSpec [CAT0 X] (hm : M.Law) : M.StabSpec :=
  (StabilizeAPI.stabilize M hm).1

theorem swap [CAT0 X] (hm : M.Law) : Swap M.stab :=
  (StabilizeAPI.stabilize M hm).2.1

theorem cone [CAT0Cone X] (hm : M.Law) : IsCone M.stab :=
  (StabilizeAPI.stabilize M hm).2.2 inferInstance

end Ambient.Law
end OAI.NumberTheory.Langlands.BlochKato
