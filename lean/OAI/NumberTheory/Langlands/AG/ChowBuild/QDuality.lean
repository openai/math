module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QOps
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QTop
public import OAI.NumberTheory.Langlands.AG.Duality
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-!
# Ordinary smooth duality
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)]

variable (k) in
class QDuality : Prop where
  strong {X Y : Space k} [QP X] [QP Y] {f : Y ⟶ X}
    (hf : Smooth f) {d} (hd : FibersPureDim f d) :
    (qFlat f d).Strong (-d)
  top {T : Space k} [QP T] {n} : PureDim T n → Smooth (toPt T) → Duality (topClass T n) n
  iso {X Y : Space k} [QP X] [QP Y] {i : Y ⟶ X} {s} (hi : Holds i s)
    (hx : Smooth (toPt X)) {d} (hd : PureDim X d) :
    Function.Bijective (qCharge i s)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
