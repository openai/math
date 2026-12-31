module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cargo
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing.WingInk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chassis
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spots
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bearing

/-!
# The test outcome

Seam from CROWN back to the arithmetic. A benchmark album exercising the
three tests for cofinally many S. The two Tate tests are for odd-prime
bootstrapping of compact comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open CMP Filter

universe u
variable {K : Type} [Group K] [TopologicalSpace K]
  {p : ℕ} [Fact p.Prime]
  {D I d : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]

abbrev Cargo.ink (c : Cargo K p D I d) := c.wing.ink c.R.P

abbrev Toy.ink (t : Toy p) := t.wing.ink (chassis p)

structure Cargo.Legal [GalCompact K] [Stabilizers K] [Fintype d]
    (c : Cargo K p D I d) : Prop extends c.Good.{u} where
  restriction (g) : c.R.P ((Local.base p).galMap g) = c.kit.ρ g

structure Toy.Legal (t : Toy p) : Prop extends t.Good.{u} where
  restriction (g) : chassis p ((Local.base p).galMap g) = t.kit.ρ g

variable {E : Point} {W : Nominal E.R}

/-- A legitimate trial giving rate x, leaving horizon and axes flexible. -/
def CMP.Album.Throws (B : Album W) (S : Finset VPlace)
    {α β : Type} [Fintype α] [Fintype β] (i : Ink p α β) (x : ℝ) : Prop :=
  ∃ (h : ℝ) (J : Finset ℕ) (hp : (pSpot p).toPlace ∈ S),
    Scene S h ∧ 4 ≤ J.card ∧ B.rate S h ⟨_,hp⟩ i J = x

def Tricks (B : Album W) (S : Finset VPlace)
    (c : Cargo K p D I d) (t : Toy 2) (u : Toy p) (r : ℕ) : Prop :=
  (∃ x y, B.Throws S t.ink x ∧ B.Throws S u.ink y ∧ (x = 0 → y = 0)) ∧
  (∃ z, B.Throws S c.ink z ∧ c.C.rank ≤ 2 * (z - (r : ℝ)))

/-- To be applied with **Legal** cargo and toys, and given **Seed** at
`archSpot` of rank r for `c.ink`. -/
def Euchre (c : Cargo K p D I d) (t : Toy 2) (u : Toy p) (r : ℕ) : Prop :=
  ∃ (E : Point) (W : Nominal E.R) (B : Album W) (b : ℕ → ℝ),
    B.Checked b ∧ B.Benchmark 2 ∧ B.Benchmark p ∧
    (∃ᶠ S in atTop, Tricks B S c t u r)

/-- The mission at fixed Cargo. -/
def Cargo.Wins (c : Cargo K p D I d) : Prop :=
  ∀ (t : Toy 2) (u : Toy p) (r : ℕ), t.Legal.{u} → u.Legal.{u} →
    c.ink.Seed archSpot r → Euchre c t u r

end OAI.NumberTheory.Langlands.BlochKato.TP
