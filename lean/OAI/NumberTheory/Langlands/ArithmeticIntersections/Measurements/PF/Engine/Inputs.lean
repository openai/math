module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Nodes

/-!
# Analytic and coefficient lemmas used to close the secant argument
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Filter Mask

/-- Bounding scalar penalty cost at small steps. -/
class PressureLemma : Prop where
  pressure {I J W L : Type} {K : GField}
      [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Nonempty W] [Finite L]
      {p : Plan I J W L K} (hp : p.Valid) (B : Band)
      {N : Type} [Nontrivial N] (a : Apt N)
      (q : Nat.Primes) (σ : K →+* QpBar q) (c : LocalScene q N) :
    ∀ᶠ k in atTop, (∀ i, Monotone (p.penalty k i)) ∧
      (p.mid B).Loss (p.tape.map σ) a c p.v p.u k (p.penalty k) p.charge

/-- Exponential-size budgets, integrality at good primes (applied to
primes outside E and support), archimedean bills. -/
class CreditsLemma : Prop where
  credits {I J W L : Type} {K : GField}
      [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Nonempty W] [Finite L]
      {p : Plan I J W L K} (hp : p.Valid)
      {q} (hq : q ∈ p.o.good)
      {s : OC.Scale} (f : Oscillator.Frame s) (B k n) (d : Layout I J W) :
    Credits f p.r.E q K (d.matrix f (step k) p.tape) (p.bill f B k n d)

/-- A raw implementation at scale zero, good prime, is dominated by the
origin record. -/
class ZeroLemma : Prop where
  raw_zero {I J W L : Type} {K : GField}
      [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Nonempty W] [Finite L]
      {p : Plan I J W L K} (hp : p.Valid)
      {s : OC.Scale} {f : Oscillator.Frame s} {N : Type} [Nontrivial N]
      (X : Framed f N) (a : Apt N) (q : Nat.Primes) (i : X.sample q)
      (hg : p.γ q = 0) (B k n) :
    p.raw X a B k n (.meas q) q i ≤ X.samples.record 0 id q i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
