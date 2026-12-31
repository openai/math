module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Sale.Operations
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene

/-!
# Addressing a state by literal sales uniformly across samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N : Type}

open Filter

universe u

variable {Ω : Type} {I : Type u} {f : Frame s}

/-- A prime's scenes (at a common frame), and outer ultrafilter.
`Ω` can index the successive scales. -/
structure River (Ω : Type) (I : Type u) (f : Frame s) (p : ℕ) [Fact p.Prime] (N : Type) where
  scene (i : I) : FixedScene f p N
  U : Ultrafilter Ω

namespace River

variable (R : River Ω I f p N) {L M : Ω → Type}
variable [∀ ω, Finite (L ω)] [∀ ω, Finite (M ω)]

abbrev Grid (L : Ω → Type) [∀ ω, Finite (L ω)] :=
  (ω : Ω) → (i : I) → State (R.scene i).D.data (L ω)

/-- Buying y after x costs robustly infinitesimal. -/
def Gap (x y : R.Grid L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in R.U, ∀ i, State.gap (x ω i) (y ω i) ≤ ENNReal.ofReal ε

variable (S : (ω : Ω) → I → Sale o s p N (L ω))

abbrev c (i : I) : LocalScene p N :=
  (R.scene i).toLocalScene

/-- Internal sale has passive price-distance from x infinitesimal,
and absorbs x (buying after sale costs robustly infinitesimal).
Equivalently: it has this price closeness and fresh duplication is free. -/
def Addresses (x : R.Grid L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in R.U, ∀ i, Carries (R.c i) (S ω i) (x ω i) ε

def Free (y : R.Grid L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in R.U, ∀ i,
    Absorbs (R.c i) (S ω i) (y ω i).val ε

def Close (x : R.Grid L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in R.U, ∀ i,
    landed (R.c i) (S ω i) ≤ (x ω i).val.shift ε ∧
    (x ω i).val ≤ (landed (R.c i) (S ω i)).shift ε

/-- Fresh installation of T is free throughout contexts of S. -/
def Gratis (T : (ω : Ω) → I → Sale o s p N (L ω)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in R.U, ∀ i,
    Compares (R.c i) (S ω i) (landed (R.c i) (T ω i)) 1 ε ∧
    Compares (R.c i) (S ω i) 1 (landed (R.c i) (T ω i)) ε

end River

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
