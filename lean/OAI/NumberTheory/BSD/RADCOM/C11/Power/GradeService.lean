module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Grade
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable {γ : Type} [Finite γ] {U : Type} {W V : C.Ob}

/-- Power cells in the input chart: regular endpoints and expected degree. -/
structure Words.PowerFacts (w : Words W U) (f : C.Fil γ) : Prop where
  filters {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U) :
    (w.chart p).row.Filters (f.power I)
  degree {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (p : I → U) (x : I → γ) :
    (w.chart p).row.deg ((f.power I).hi x) -
      (w.chart p).row.deg ((f.power I).lo x) =
      ∑ i, ((w.letter (p i)).row.deg (f.hi (x i)) - (w.letter (p i)).row.deg (f.lo (x i))) *
        ∏ j ∈ Finset.univ.erase i, (len (f.hi (x j)) - len (f.lo (x j)))

structure Words.GradeFacts (w : Words W U) (f : C.Fil γ) (σ : U → γ → ℝ)
    (w' : Words V U) : Prop where
  law : w'.Law
  letter (u) : Chart.GradeLink f (w.letter u) (σ u) (w'.letter u)
  scalars (K : Type) [Field K] [C.Linear K] [C.Compatible K] :
    w.Scalars K → w'.Scalars K
  spectator [Zero U] :
    (∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (p : I → U), (w.chart p).Weak) →
    w.Spectator → σ 0 = 0 → w'.Spectator

class PowerGradeService : Prop where
  powers {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
      [C.Ab] [C.Biexact] [C.PureRects] [C.Complete] [C.ProductLength]
      {γ : Type} [Finite γ] {U : Type} {W : C.Ob}
      {w : Words W U} {f : C.Fil γ} :
    w.Law → w.Filters f → w.PowerFacts f
  grades {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
      [C.Ab] [C.Biexact] [C.PureRects] [C.Complete] [C.ProductLength]
      {γ : Type} [Finite γ] {U : Type} {W V : C.Ob}
      {w : Words W U} {f : C.Fil γ} {σ : U → γ → ℝ} {w' : Words V U} :
    w.Law → w.Grades f σ w' → w.GradeFacts f σ w'

end OAI.NumberTheory.BSD.RADCOM.C11
