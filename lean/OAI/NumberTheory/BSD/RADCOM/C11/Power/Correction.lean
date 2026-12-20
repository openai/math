module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Grade
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law

/-! Compatibility of word Euler correction terms through grading. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR

structure Corr.Grades {C : Sheet} [C.Tensor] [C.Length] {X : C.Ob} {P γ : Type} [Fintype γ]
    (c : Corr P) (β : ℝ) (w : Words X P) (f : C.Fil γ) (σ : P → γ → ℝ) (c' : Corr P) : Prop where
  eq {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → P) :
    c'.val p = c.val p + (1-β) * ∑ i, (
      2 * wordShift σ p i *
        ((w.chart p).row.deg ((f.power I).hi i) - (w.chart p).row.deg ((f.power I).lo i))
      + wordShift σ p i ^ 2 * (len ((f.power I).hi i) - len ((f.power I).lo i)))

end OAI.NumberTheory.BSD.RADCOM.C11
