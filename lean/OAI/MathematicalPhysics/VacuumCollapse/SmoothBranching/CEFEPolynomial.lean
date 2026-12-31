module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PolyFamily
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Grading rules for polynomial-family tactic

This module specializes `poly_fam` to the CEFE by precomputing
grading rules. As examples and useful API we prove some basic
regularity facts on the operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open scoped FastInstances FastInstances.Normed
namespace CEFE
open scoped PolyFamily

poly_compile [
  row3, row4, join, tail, sum3, sum4,
  dot, cross, mdot,
  LorAlg.act, LorAlg.br, LorAlg.dual, skew,
  Tcr.dot, TAlg.act, TAlg.br, insertJ,
  two, tri, cyc, Two.get, d₁, d₂, d₃,
  legs, legsMat, Raw.cof,
  tSquare, curv, TAlg.op, opWedge, tAct, par, resF, gSource, resG,
  hWedge, hTarget, resH, unsplit, asymSource, traceSource, consError
]

poly_compile [
  push, pull₁, pull₂, pull₃, curl3, div3, RawSp.incl, Raw.spatial, Res.spatial,
  hWedgeSp, unsplitSp, applyT
]

poly_compile [
  Split.e, Split.cof, Split.spatial, ofPartials,
  insertJ₁, lSquare, rShift, Split.A, Split.rLow, Split.r, Split.raw,
  Raw.split, insertJSp, rShiftSp, SplitSp.A, SplitSp.raw, RawSp.split,
  packAct, pairCurrent, kinetic, waveCurrent, Split.ell, Split.J,
  couple, slotAct, feed, Split.m, Split.fLow, wLow, Split.wLow, Split.gLow,
  Split.hLowDiv, Split.resH, de, Split.dEll, Split.resDiv, Split.res,
  Split.gauge, SplitSp.build
]

poly_compile [
  corrH, toDiv, toUnsplit, Res.W, divOf, srcErr, algErr,
  divModel, Raw.div, currentLeak, Split.divDiv, Split.div
]

poly_compile [
  colegs, anti, lowBit, lowSlot, diracSp, dirac, dColumn,
  hBuild, untrace, readH, lowLift,
  contract3, contract4, long3, long4, cross3, wedgeK, rotA, maxSymb,
  numA, denA, solveA, diracInv, antiAt, readAt, timeSolve, completeR,
  diracFlux, buildAt, lowLiftAt, dot4, dotLor, dotHP, dotA, maxTest
]

namespace Wave
poly_compile [
  kin, quad, raiseSlot, dualVec, freq, rayInt, ray, dotPol, tracePol, screen,
  tt, polForm, polPair, waveA, waveU, waveE, inject,
  poleContract, pole, select, obstruction, traceSkewLift, sectionC,
  nullSolveFlat, nullSolve, obstructLift, readWave,
  EA, left, proj, longCoeff, Tfb, KA, Cfb, Afb, spatialGen, EAinv,
  coframeTerm, bracketTerm
]

end Wave

@[expose] public section

noncomputable section
open SmoothBranching.Extensions

open scoped _root_.ContDiff

/-! ## Regularity -/

variable {k : ℕ∞ω} {z : V 4}

theorem cd_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E}
    (hf : ContDiffAt ℝ (k+1) f z) :
    ContDiffAt ℝ k (parts f) z :=
  contDiffAt_pi.mpr fun i => hf.pd i le_rfl

variable {u : V 4 → Split} {Y : V 4 → Current}

theorem cd_splitD (hu : ContDiffAt ℝ (k+1) u z) :
    ContDiffAt ℝ k (splitD u) z := by
  poly_fam [parts]
  exact cd_parts hu

theorem cd_resAt (hu : ContDiffAt ℝ (k+1) u z) (hy : ContDiffAt ℝ k Y z) :
    ContDiffAt ℝ k (fun y => resAt u y (Y y)) z := by
  poly_fam [splitD]
  · exact hu.of_le (by simp)
  · exact cd_splitD hu
  · exact hy

def Split.divCL (u : Split) (da : Two LorAlg) (Y : Current) :
    (Res × SrcErr) →L[ℝ] DivRes :=
  (IsLinearMap.mk' (fun x => u.div da Y x.1 x.2) (by poly_fam)).toContinuousLinearMap

theorem Split.cd_divCL (k : ℕ∞ω) :
    ContDiff ℝ k
      (fun x : Split × Two LorAlg × Current => x.1.divCL x.2.1 x.2.2) := by
  refine contDiff_clm_apply_iff.mpr fun v => ?_
  change ContDiff ℝ k (fun x : Split × Two LorAlg × Current => x.1.div x.2.1 x.2.2 v.1 v.2)
  poly_fam

theorem raw_smooth (hu : ContDiffAt ℝ (k+1) u z) :
    ContDiffAt ℝ k (raw u) z := by
  poly_fam [splitD]
  · exact hu.of_le (by simp)
  · exact cd_splitD hu

theorem cd_resDivAt (hu : ContDiffAt ℝ (k+1) u z) (hy : ContDiffAt ℝ k Y z) :
    ContDiffAt ℝ k (fun y => resDivAt u y (Y y)) z := by
  poly_fam [splitD]
  · exact hu.of_le (by simp)
  · exact cd_splitD hu
  · exact hy

end
end
end CEFE

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
