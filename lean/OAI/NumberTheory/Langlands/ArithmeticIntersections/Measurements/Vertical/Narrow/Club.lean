module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Poly

/-!
# Narrow Venue API

At every narrow world (also inactive), an exact algebraic description
of price-freeness of an upgrade, and a price bound. Importantly, this
refers to actual grade in a single projected algebra for the narrow
readings. For proper worlds, this is `UpgradeProgram.output`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

open VerticalSystem MeasureTheory

namespace Family

/-- Upgrade expression at a narrow world. -/
def World.value {A : Family p N κ} (w : A.World)
    (X : Assembly.Model A.data)
    (R : UpgradeProgram p M) (a : Apt N) (t : ℝ) (f : L → M)
    (r : R.R → QpBar p) : X.A w t :=
  MvPolynomial.aeval (Sum.elim
    (fun j => (X.cuts w t a).proj (R.cut j) (X.bit w t (f ⁻¹' R.bit j)))
    (fun j => algebraMap _ _ (r j))) R.polynomial

def card (A : Family p N κ) [Finite M] (x : Book N) (f : L → M) : A.Cargo :=
  fun n i => (A.scene n i).D.record x (f ∘ κ n)

def raise [VerticalSystem] [Nontrivial N] (A : Family p N κ) [Finite M]
    (R : UpgradeProgram p M) (a : Apt N) (t : ℝ) (f : L → M)
    (r : R.R → QpBar p) (b : ℝ) : A.Cargo :=
  fun n i => (upgrade (A.scene n i) R a t r b).pull (f ∘ κ n)

end Family

/-- Narrow record and upgrade laws. -/
class Club [VerticalSystem] [Nontrivial N]
    (A : Family p N κ) [Sound A] : Prop where
  card {M : Type} [Finite M] (w : A.World) (x) (f : L → M) :
    w.Allows (A.card x f) ↔ ∀ U, w.Holds x (f ⁻¹' U)
  raise {M : Type} [Finite M] (w : A.World)
      (X : Assembly.Model A.data) [X.Good]
      (R : UpgradeProgram p M) (a t f r b) :
    w.Allows (A.raise R a t f r b) ↔
      (∀ U, w.Holds (0, t) (f ⁻¹' U)) ∧ Grade (w.value X R a t f r) b
  permit {M : Type} [Finite M] {w : A.World}
      {X : Assembly.Model A.data} [X.Good]
      {R : UpgradeProgram p M} {a t f r d}
      (h : ∀ U, w.Holds (0, t) (f ⁻¹' U))
      (hd : Grade (w.value X R a t f r) d) (b) :
    w.Permit (A.raise R a t f r b) (max (b - d) 0 * (Λ Plane).real R.target)

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
