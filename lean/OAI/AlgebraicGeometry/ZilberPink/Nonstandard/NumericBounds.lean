module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Scalars
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Numerical properties
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter

class NumFacts (M : World) [BaseArith M] : Prop where
  strictN : IsStrictOrderedRing (★ ℕ)
  strictZ : IsStrictOrderedRing (★ ℤ)
  strictQ : IsStrictOrderedRing (★ ℚ)
  strictR : IsStrictOrderedRing (★ ℝ)
  canonicalN : CanonicallyOrderedAdd (★ ℕ)
  subN : OrderedSub (★ ℕ)
  closedC : IsAlgClosed (★ ℂ)
  monoNZ : StrictMono (fun a : ★ ℕ => (a : ★ ℤ))
  monoNQ : StrictMono (fun a : ★ ℕ => (a : ★ ℚ))
  monoNR : StrictMono (fun a : ★ ℕ => (a : ★ ℝ))
  monoZQ : StrictMono (fun a : ★ ℤ => (a : ★ ℚ))
  monoZR : StrictMono (fun a : ★ ℤ => (a : ★ ℝ))
  monoQR : StrictMono (fun a : ★ ℚ => (a : ★ ℝ))
  discN : ∀ x y : ★ ℕ, x < y ↔ x+1 ≤ y
  discZ : ∀ x y : ★ ℤ, x < y ↔ x+1 ≤ y
  num_eq : ∀ n : ℕ, Core.num M n = n
  znum_eq : ∀ z : ℤ, Core.znum M z = z

attribute [scoped instance]
  NumFacts.strictN
  NumFacts.strictZ
  NumFacts.strictQ
  NumFacts.strictR
  NumFacts.canonicalN
  NumFacts.subN
  NumFacts.closedC

theorem NumFacts.event :
    ∀ᶠ M in World.good, ∀ [BaseArith M], NumFacts M := by
  eventually M =>
  intro _
  constructor
  · apply ‡(strictOrdered_event ℕ)
  · apply ‡(strictOrdered_event ℤ)
  · apply ‡(strictOrdered_event ℚ)
  · apply ‡(strictOrdered_event ℝ)
  · refine {
      exists_add_of_le := ?_
      le_add_self := ?_
      le_self_add := ?_ }
    · transfer; exact fun h => Nat.exists_eq_add_of_le h
    · transfer; omega
    · transfer; omega
  · constructor; transfer; omega
  · apply ‡(closed_event ℂ)
  · unfold StrictMono; transfer; intro a b h; exact_mod_cast h
  · unfold StrictMono; transfer; intro a b h; exact_mod_cast h
  · unfold StrictMono; transfer; intro a b h; exact_mod_cast h
  · unfold StrictMono; transfer; intro a b h; exact_mod_cast h
  · unfold StrictMono; transfer; intro a b h; exact_mod_cast h
  · unfold StrictMono; transfer; intro a b h; exact_mod_cast h
  · transfer; omega
  · transfer; omega
  · intro n; transfer; rfl
  · intro z; transfer; rfl

universe u v t

theorem tower_event (K : Type u) (L : Type v) (P : Type t)
    [Core.Fits.{u}] [Core.Fits.{v}] [Core.Fits.{t}]
    [SMul K L] [SMul L P] [SMul K P] [IsScalarTower K L P] :
    World.good.Eventually fun [World] => IsScalarTower (★ K) (★ L) (★ P) := by
  eventually M =>
  constructor
  transfer
  exact smul_assoc

class TowerFacts (M : World)  : Prop where
  towerNZQ : IsScalarTower (★ ℕ) (★ ℤ) (★ ℚ)
  towerNZR : IsScalarTower (★ ℕ) (★ ℤ) (★ ℝ)
  towerNZC : IsScalarTower (★ ℕ) (★ ℤ) (★ ℂ)
  towerNQR : IsScalarTower (★ ℕ) (★ ℚ) (★ ℝ)
  towerNQC : IsScalarTower (★ ℕ) (★ ℚ) (★ ℂ)
  towerNRC : IsScalarTower (★ ℕ) (★ ℝ) (★ ℂ)
  towerZQR : IsScalarTower (★ ℤ) (★ ℚ) (★ ℝ)
  towerZQC : IsScalarTower (★ ℤ) (★ ℚ) (★ ℂ)
  towerZRC : IsScalarTower (★ ℤ) (★ ℝ) (★ ℂ)
  towerQRC : IsScalarTower (★ ℚ) (★ ℝ) (★ ℂ)

attribute [scoped instance]
  TowerFacts.towerNZQ
  TowerFacts.towerNZR
  TowerFacts.towerNZC
  TowerFacts.towerNQR
  TowerFacts.towerNQC
  TowerFacts.towerNRC
  TowerFacts.towerZQR
  TowerFacts.towerZQC
  TowerFacts.towerZRC
  TowerFacts.towerQRC

theorem TowerFacts.event :
    ∀ᶠ M in World.good, TowerFacts M := by
  eventually M =>
  constructor
  · apply ‡(tower_event ℕ ℤ ℚ)
  · apply ‡(tower_event ℕ ℤ ℝ)
  · apply ‡(tower_event ℕ ℤ ℂ)
  · apply ‡(tower_event ℕ ℚ ℝ)
  · apply ‡(tower_event ℕ ℚ ℂ)
  · apply ‡(tower_event ℕ ℝ ℂ)
  · apply ‡(tower_event ℤ ℚ ℝ)
  · apply ‡(tower_event ℤ ℚ ℂ)
  · apply ‡(tower_event ℤ ℝ ℂ)
  · apply ‡(tower_event ℚ ℝ ℂ)

scoped instance charZeroC [M : World] [BaseArith M] [NumFacts M] :
    CharZero (★ ℂ) := Algebra.charZero_of_charZero (★ ℝ) _

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
