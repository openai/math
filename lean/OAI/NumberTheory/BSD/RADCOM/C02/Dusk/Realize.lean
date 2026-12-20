module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI

/-! # Realization of triangular pulses -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace
open Bose


/-- Triangular profile with slopes ±s. -/
def tent (a b s r : ℝ) : ℝ := s * (min (r-a) (b-r))⁺

/-- Move leg sites and scale scores. -/
def fly {X Y A : Type} (d : Device X A) (g : X → Y) (t : ℝ) :
    Device Y A where
  X := d.X
  loc := d.loc.map g
  w x := t * d.w x
  isScore := (d.isScore.map g).const_mul t
  val := d.val

/-- Ledger placed along a line with direction v through x, scaling by d. -/
def flown {S : Scene} (F : Frame S) {p : Nat.Primes} {α : Type}
    (D : ℕ → Device ℝ (α → Cp p))
    (x v : F.M) (d : ℝ) : Ledger S p α :=
  pack fun i => Aero.mint i.market
    (fly (D i.t) (fun r => F.site (x + (d*r) • v)) d)


class RealizeAPI : Prop where
  realize {p : Nat.Primes} {α : Type} [Finite α] [Nonempty α]
      (f : α → Ainf p) (k : ℕ) {a b s : ℝ} (ha : 0 < a) (hb : a < b) (hs : 0 < s) (R : ℝ) :
    ∃ D : ℕ → Device ℝ (α → Cp p),
    (∀ t, Countable (D t).X) ∧
    (∀ t, (D t).loc.supp ⊆ {0,s,-s}) ∧
    ∀ {S : Scene} (F : Frame S) (x v : F.M), ‖v‖ = 1 →
      ∀ d ∈ Set.Icc 0 R,
      stamp S p (F.site x) f + flown F D x v d =
        digit F x f k (fun q => d * tent a b s ⟪v,q⟫)

export RealizeAPI (realize)
