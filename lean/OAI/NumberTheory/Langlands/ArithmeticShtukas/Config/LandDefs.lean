module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
public import OAI.NumberTheory.Langlands.ToriRaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plans

/-!
# Terrain of visits and exposures

Single year syntax, keeping all slots, including unused ones. At a wall
both sides use the same turns to compute the colors. The side depends on
the individual color only; for solo, always false.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup Supply

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {p : Nat.Primes} (l : g.setup.Scope p)
  (f r : Fold g.d.Leg) (v : Visit g K)
  (z : g.setup.clock.Panel → StringTag p)
  (k : g.d.High → ℤ)
  (X : Col → g.clock.Color)

/-- A terrain in original order; tags are parameters. -/
def plain : Terrain l (fun _ => g.slot l) where
  colors := X
  side _ := false
  venue := ⟨fun _ => z⟩

/-- For specialization, the terrain in original order using tags
given by high turns. Input colors already folded. -/
def plainLag : Terrain l (fun _ => g.slot l) :=
  g.plain l (g.tags p (g.d.highFold k).turn) X

variable (p) in
open Classical in
/-- Elected side: prefer the left. -/
def bankSide (t : g.clock.Color) : Bool :=
  decide (f ≠ r ∧ ¬ g.clock.Chamber p f t)

/-- A terrain by folding; tags are parameters. -/
def bank : Terrain l (fun _ => g.shape l f r) where
  colors := g.clock.fold p f ∘ X
  side := g.bankSide p f r ∘ X
  venue := ⟨fun _ => z⟩

/-- Realization of a visit: to be used at `p = v.d.p`.
Donor not required to be definitionally the one at `l`. -/
def bankVisit : Terrain l (fun _ => g.shape l v.l v.r) :=
  g.bank l v.l v.r (g.tags p v.l.turn) X

/-- Exact alias predicate (including shape). -/
def BankMatches {y} (t : Terrain l y) : Prop :=
  (⟨_, t⟩ : Sigma (Terrain l)) = ⟨_, g.bankVisit l v X⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
