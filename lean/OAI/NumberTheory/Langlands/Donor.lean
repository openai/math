module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.Gal
public import OAI.NumberTheory.Langlands.QpBar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Evaluations and donors

For P2 & P5 (axes:placement etc.), we keep the actual evaluations at finite
primes. This module is a lightweight interface; in particular, compatibility with
the field-motion point and its stabilizer is an additional condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Labels of evaluations, with embedding and point stabilizer. -/
class Evaluators (K : Type) [Group K] where
  eval (p : Nat.Primes) : Type
  embed {p} : eval p → AlgClosure ℚ →+* QpBar p
  stab {p} : eval p → Subgroup (TimeGroup K)

abbrev MotionEval (K : Type) [Group K] [Evaluators K] (p : Nat.Primes) :=
  Evaluators.eval (K := K) p

variable {K : Type} [Group K] [Evaluators K]

def MotionEval.embed {p} (ω : MotionEval K p) : AlgClosure ℚ →+* QpBar p :=
  Evaluators.embed ω

def MotionEval.stab {p} (ω : MotionEval K p) : Subgroup (TimeGroup K) :=
  Evaluators.stab ω

/-- A rational finite prime, evaluation, and Frobenius lift fixing p-power roots of
unity. Intended as a candidate donor in P5; no exclusions are built into this type.
In particular this type does not depend on the finite set of primes or auxiliary level.
-/
structure Donor (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K] where
  p : Nat.Primes
  ω : MotionEval K p
  F : TimeGroup K
  time : F.1.toAdd = Real.log (p : ℕ)
  mem : F ∈ ω.stab
  cyclo : ∀ (x : AlgClosure ℚ) (k : ℕ), x ^ ((p : ℕ)^k) = 1 → TimeGroup.gal K F x = x

namespace Donor

variable [TopologicalSpace K] [GalCompact K]

def P (d : Donor K) : ℝ := Real.log (d.p : ℕ)

theorem P_pos (d : Donor K) : 0 < d.P :=
  Real.log_pos (by exact_mod_cast d.p.property.one_lt)

def embed (d : Donor K) : AlgClosure ℚ →+* QpBar d.p := d.ω.embed

end Donor

end OAI.NumberTheory.Langlands
