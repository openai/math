module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Value
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentAPI

/-!
# Reading upgrades in arbitrary worlds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

open VerticalSystem _root_.MeasureTheory

class VenueAPI [Engine] [VerticalSystem] : Prop where
  allows_upgrade {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
      {M : Type} [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)] [Finite M]
      {D : Stage p N κ} {w : World D}
      {P : UpgradeProgram p M} {a : Apt N} {f : L → M} {t r b} :
    w.Allows (fun n => (upgrade (D.c n) P a t r b).pull (f ∘ κ n)) ↔
      (∀ B, w.Holds (0,t) (f ⁻¹' B)) ∧ Grade (w.value P a t f r) b
  permit_upgrade {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
      {M : Type} [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)] [Finite M]
      {D : Stage p N κ} {w : World D}
      {P : UpgradeProgram p M} {a : Apt N} {f : L → M} {t r d}
      (h : ∀ B, w.Holds (0,t) (f ⁻¹' B))
      (hd : Grade (w.value P a t f r) d)
      (b : ℝ) :
    w.Permit (fun n => (upgrade (D.c n) P a t r b).pull (f ∘ κ n))
      (max (b - d) 0 * (Λ Plane).real P.target)

export VenueAPI (allows_upgrade permit_upgrade)


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
