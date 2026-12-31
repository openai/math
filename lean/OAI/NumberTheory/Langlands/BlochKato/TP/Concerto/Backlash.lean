module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Retune

/-! Fast growth deformation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)

def speedLimit (k : ℕ) : ℕ := (2^k)^16

def Gentle (w v : ℕ → ℝ≥0) : Prop :=
  ∀ᶠ k in atTop, v k ≤ w k * 2 ^ ((2^k : ℕ)^12)

structure BackAt {x y : ℕ} (e : C.Edge x y) (k : ℕ) : Prop where
  lag : C.lag e k ≤ k
  stable : E.Stable (C.gear e k)
  step (u : C.Stream x) (v : C.Stream y) (d : ℕ) :
    d ≤ speedLimit (k+1) →
    C.Compatible u → C.Compatible v →
    u (k+1) ∈ (C.voice x (k+1)).ball (w (k+1)) →
    v (C.lag e (k+1)) ∈ (C.voice y _).ball (w (C.lag e (k+1))) →
    u k ∈ (C.voice x k).ball (w k) →
    v (C.lag e k) ∈ (C.voice y _).ball (w (C.lag e k)) →
    ((2^d:ℕ) • u (k+1), (2^d:ℕ) • v (C.lag e (k+1))) ∈ C.gear e (k+1) →
    E.cost {a | (a • u k, a • v (C.lag e k)) ∈ C.gear e k ∧
      a • u (k+1) ∈ (C.voice x (k+1)).ball (w (k+1)/2)} ≤ debit (100*k)

def Backlash (S : Finset ℕ) (t : C.Test) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ e ∈ t x y, ∀ᶠ k in atTop, C.BackAt e k

/-- At fast speed, the same scores coming in **arbitrarily larger** bounded balls
fall in slow balls uniformly up to arbitrary cost. Thus the deformed system is Ready too,
with no new solutions. For converse under a weight comparison use `solution_retune_of`.
-/
structure Gentled (S : Finset ℕ) (t : C.Test)
    (v : ℕ → ℝ≥0) (hp : ∀ k, 0 < v k) : Prop where
  ready : (C.retune v hp).Ready S t
  slow {z} : (C.retune v hp).Solution S t z → C.Solution S t z
  lift (r : ℝ≥0) (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ d, E.h ((C.retune v hp).Ball S t r) (C.Ball S t d) ≤ c

def BacklashAPI : Prop :=
  ∀ {E : Point} {w v : ℕ → ℝ≥0} (C : Concerto E w) {S t},
    C.Ready S t → C.Backlash S t → Gentle w v →
      ∀ hp, C.Gentled S t v hp

end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
