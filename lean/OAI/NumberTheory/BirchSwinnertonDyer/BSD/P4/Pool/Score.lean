module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Treble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.ShiftJoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.ScoreImpl.ScoreImpl


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Module Common P4
open scoped _root_.Matrix ComplexConjugate

open P5.Lie.Grade Log

variable {C : Context} (P Q : Pool C) (A : AV ℚ)

lemma arch_treble (v : A.dual.Lie) (x : A.cof.ι → ℂ) (hx : A.per x = 0)
    (y : A.dual.cof.ι → ℂ) (hy : A.dual.per y = A.dual.lieExtend ℂ v) :
    P.cCol A.primary x ≫ (P.projF A.primary).real ≫
      ((P.treble A).row (Dual.eval _ _ v)).toReal = P.cMass (chime A y x) := by
  exact ScoreImpl.arch_treble P A v x hx y hy

lemma treble_shiftF (w) :
    (P.treble A).col w ≫ (P.shiftF Q A.primary).hom = (Q.treble A).col w := by
  exact ScoreImpl.treble_shiftF P Q A w

variable (C)

lemma shows_treble :
    C.R.W.plotAQ.ShowsColumns (.basic 0) (fun P => C.R.paletteAQ.live P.supp)
      (fun P : Pool C => P.treble A) := by
  exact ScoreImpl.shows_treble C A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
