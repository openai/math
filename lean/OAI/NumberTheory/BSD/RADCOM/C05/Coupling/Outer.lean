module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Scales
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iteration

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

variable [UPTheory]

/-- Existence of the desired extension in a rank ultrapower. -/
def CanExtend (T : Tower)
    {C : Sheet} [C.Length] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Linear KB]
    (Y : TensorWalls C) (z p : Finset ℕ) : Prop :=
  ∃ U : Ultrafilter ℕ, FreeUl U ∧
    ∃ W : Padded T (UPow U C), W.IsExtension z p (Y.map (UP.diag U C))

/-- The preparation step. -/
class Preparation : Prop where
  prepare (T : Tower) [T.Laws] [T.CouplingInput]
      {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
      [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      {Y : TensorWalls C} {pool : Set ℕ}
      (hstd : Y.IsStd pool false)
      (htri : Y.Triangle pool)
      (k : Kinds) {c : Color}
      (hc : ∀ i ∈ pool, k i = true → color i = c) :
      ∃ U : Ultrafilter ℕ, FreeUl U ∧ ∃ W : Padded T (UPow U C),
        W.IsTwo k pool true ∧ TensorTriangles W.toTensorWalls k pool ∧
        W.toTensorWalls.Agree {i ∈ pool | k i = false} WallDom.rat (Y.map (UP.diag U C))

/-- Collapsing the paired system and averaging. -/
class PairCollapse : Prop where
  collapse {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
      [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      (scales : Scales C)
      {k : Kinds} {pool : Set ℕ} {p : Pairs} {b : ℕ} {c : Color}
      (hp : p.Valid k pool)
      (hc : ∀ i ∈ p.axes b, color i = c)
      {Y : TensorWalls C} (hstd : Y.IsStd p.pad true)
      {U : Ultrafilter ℕ} [FreeUl U] {W : ℕ → Padded T C} {r d}
      (h : Padded.CoupledLimit W k p b Y U r d) :
      CanExtend T Y (p.axisSet false b) p.pad

end OAI.NumberTheory.BSD.RADCOM.C05
