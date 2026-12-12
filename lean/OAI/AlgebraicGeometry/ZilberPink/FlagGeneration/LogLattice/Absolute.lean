module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Vertical
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Regular
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AnalyticExponents
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberDerivations
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.FlatConnection
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Relative
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Resonance
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Spectra
import Mathlib.Tactic.Module

/-!
# Finite absolute log by non-resonance
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

namespace Stage

variable {s : P.Strip} {V : Coeff s.total.H n}
  {h : P.A[X]} {δ : n → ℤ} (t : Stage V h δ)

include t in
private lemma eliminate {N M : Matrix n n P.A[X]}
    (spec : Spect s.poly h M)
    (nEq : N.map s.ringMap = s.ringMap s.poly • conn V none)
    (a : Option ι) (k : ℕ)
    {T : Matrix n n P.A[X]}
    (tEq : T.map s.ringMap = s.ringMap s.poly ^ (k+1) • conn V a)
    (P' : P.A[X] →+* ℂ) (pg : P' s.poly = 0)
    (nVal : N.map P' = P' (derivative s.poly) • M.map P') :
    T.map P' = P' (s.poly ^ k) • P' (P.lineD a s.poly) • M.map P' := by
  have rel := congrArg (·.map P') (t.commutate a k nEq tEq)
  rw [act_add,act_add,mat_map_smul, Matrix.map_mul, Matrix.map_mul,
    rate_eval _ _ pg, rate_eval _ _ pg,nVal, P.lineD_none,
    Matrix.smul_mul, Matrix.mul_smul] at rel
  apply sub_eq_zero.mp
  apply spec.rigid pg (k := k+1) (by omega)
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  apply smul_right_injective _ (t.line.dg P' pg)
  dsimp only
  rw [smul_sub]
  rw [show _ = _ from (neg_add_eq_iff_eq_add.mp rel)]
  cases k with
  | zero => module
  | succ k => rw [map_pow,pg,zero_pow (by omega)]; module

/-- Finite-line numerators and residue value. -/
structure Logarithmic (t : Stage V h δ) (num : Option ι → Matrix n n P.A[X])
    (M : Matrix n n P.A[X]) : Prop where
  conn_eq (a) : (num a).map s.ringMap = s.ringMap s.poly • conn V a
  spec : Spect s.poly h M
  residue (P' : P.A[X] →+* ℂ) (pg : P' s.poly = 0) (a : Option ι) :
    (num a).map P' = P' (P.lineD a s.poly) • M.map P'

include t in
theorem logarithmic : ∃ num M, t.Logarithmic num M := by
  obtain ⟨N,M,B,e,nEq,inter⟩ := t.relative_log
  have sp := t.sat.spect t.line inter t.dvd
    (fun c hc => (t.range c hc).clean)
    (fun c hc => (t.range c hc).other)
  have val (P' : P.A[X] →+* ℂ) (pg : P' s.poly = 0) :
      N.map P' = P' (derivative s.poly) • M.map P' := by
    rw [nEq, act_add,mat_map_smul,mat_map_smul,pg,zero_smul,add_zero]
  have rep (a) : Rep s (s.ringMap s.poly • conn V a) := by
    refine remove t.line ?_
    intro k hk T eq c hc
    rw [map_pow,smul_smul, ← pow_succ] at eq
    rw [t.eliminate sp e a k eq _ hc (val _ hc),map_pow,hc,zero_pow hk,zero_smul]
  choose num eq using rep
  refine ⟨num,M,eq,sp,?_⟩
  intro P' pg a
  rw [t.eliminate sp e a 0 (by simpa using eq a) P' pg (val _ pg),pow_zero,map_one,one_smul]
