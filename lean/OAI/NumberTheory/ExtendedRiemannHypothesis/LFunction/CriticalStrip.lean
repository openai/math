module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
public import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Uniqueness
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Orders
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Hecke
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Artin
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticContinuation

/-!
# Corollary 1.2 from Theorem 1.1
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith

private theorem criticalStrips_of_criticalLine (h : CriticalLine) :
    HeckeCriticalStrip ∧ ArtinCriticalStrip := by
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  let := Artin.Euler.theory
  have hH : HeckeNonvanishing := by
    refine heckeNonvanishing_of_trivial ?_
    intro F inst s hlo hhi hoff
    have hs : s ≠ 1 := by rintro rfl; exact lt_irrefl _ hhi
    obtain ⟨g, hg₁, hg₂, hg₃, hline⟩ := h F
    have hg : IsContinuation F g := ⟨hg₁, hg₂, hg₃⟩
    rw [← hg.meromorphicZeta_eq_L, Ne, meromorphicZeta_zero_iff hs]
    exact fun hz => hoff (hline s hlo hhi hz)
  exact ⟨heckeCriticalStrip_of_nonvanishing hH,
    artinCriticalStrip_of_nonvanishing (artinNonvanishing_of_hecke hH)⟩

public theorem heckeCriticalStrip_of_criticalLine (h : CriticalLine) : HeckeCriticalStrip :=
  (criticalStrips_of_criticalLine h).1

public theorem artinCriticalStrip_of_criticalLine (h : CriticalLine) : ArtinCriticalStrip :=
  (criticalStrips_of_criticalLine h).2

end OAI.NumberTheory.ExtendedRiemannHypothesis
