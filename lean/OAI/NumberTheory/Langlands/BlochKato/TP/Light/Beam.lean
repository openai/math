module

public import Mathlib.Order.ModularLattice
public import Mathlib.Basic.Real.Basic

/-!
# Light: beam data

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


/-- Active pair. `P` unary pole increments, `D` seams, `C` rectangle index. -/
structure Beam (P D C L : Type) [AddCommGroup P] [AddCommGroup C] where
  x : P →+ C
  y : P →+ C
  /-- Unary cost. -/
  mass : P →+ ℝ
  /-- Widths on x and y and length multiplier. -/
  u : C → ℝ
  v : C → ℝ
  f : C → ℝ
  μ : D → ℝ
  ν : D → ℝ
  energy : D → ℝ
  Good : D → Prop
  Rated : D → ℝ → Prop
  w : C → L
  z : D → C → L
  Small : L → Prop
  len : L → ℝ

namespace Beam

variable {P D C L : Type} [AddCommGroup P] [AddCommGroup C] (l : Beam P D C L)

/-- High does *not* assume Good. -/
def High (F : D) (d : C) : Prop :=
  ∃ r : ℝ, l.Rated F r ∧ max 0 r < l.u d ∧ max 0 r < l.v d

def Above (p : C → Prop) : Prop :=
  ∃ r : ℝ, ∀ d, r < l.u d → r < l.v d → p d

/-- Swap poles and widths, not labels `D`. -/
def swap : Beam P D C L :=
  { l with x := l.y, y := l.x, u := l.v, v := l.u, μ := l.ν, ν := l.μ }

variable [CompleteLattice L]

/-- Kernel of a marked seam read at rectangle d when high (after A). -/
def marked (F : D) (A : P) (d : C) := l.z F d ⊔ l.w (d - l.x A)

/-- `Covers F A G`: eventual y cost G forces x cost A modulo F. -/
def Covers (F : D) (A G : P) : Prop :=
  l.Above fun d => l.w (d - l.y G) ≤ l.marked F A d

variable [Lattice P]

/-- Costs A on x and B on y separate if B avoids a cover of A. -/
def Apart (F : D) (A B : P) : Prop :=
  ∃ G, l.Covers F A G ∧ G ⊓ B = 0

/-- One orientation of Beam axioms. -/
structure Side : Prop where
  u_x (d) (A) : l.u (d - l.x A) = l.u d - l.mass A
  v_x (d) (A) : l.v (d - l.x A) = l.v d
  f_x (d) (A) : l.f (d - l.x A) = l.f d
  shrink {A} (ha : 0 ≤ A) (d) : l.w (d - l.x A) ≤ l.w d
  meet {A B} (h : A ⊓ B = 0) (d) :
    l.w (d - l.x A) ⊓ l.w (d - l.x B) = l.w (d - l.x A - l.x B)
  pull {F} (g : l.Good F) {A} (ha : 0 ≤ A) (d) :
    l.w (d - l.x A) ⊓ l.z F d = l.z F (d - l.x A)

/-- Rectangle lengths, meets, seam pullbacks, wide length formula. -/
structure Valid : Prop extends l.Side where
  right : l.swap.Side
  mass_nonneg {A} : 0 ≤ A → 0 ≤ l.mass A
  f_nonneg (d) : 0 ≤ l.f d
  fresh {A} : 0 ≤ A → ∀ r : ℝ, 0 ≤ r → ∃ B, A ⊓ B = 0 ∧ l.mass B = r
  rated {F} : l.Good F → ∃ r, l.Rated F r
  small_bot : l.Small ⊥
  small_sup {a b} : l.Small a → l.Small b → l.Small (a ⊔ b)
  small_inf {a b} : l.Small a → l.Small b → l.Small (a ⊓ b)
  len_bot : l.len ⊥ = 0
  len_strict {a b} : l.Small a → l.Small b → a < b → l.len a < l.len b
  valuation {a b} : l.Small a → l.Small b →
    l.len (a ⊔ b) + l.len (a ⊓ b) = l.len a + l.len b
  small_w (d) : l.Small (l.w d)
  small_z {F} : l.Good F → ∀ d, l.Small (l.z F d)
  meet_xy {A B} : 0 ≤ A → 0 ≤ B → ∀ d,
    l.w (d - l.x A) ⊓ l.w (d - l.y B) = l.w (d - l.x A - l.y B)
  len_w (d) : l.len (l.w d) = max (l.u d) 0 * max (l.v d) 0 * l.f d
  len_z {F d} : l.Good F → l.High F d →
    l.len (l.z F d) = ((l.u d - l.μ F)*(l.v d - l.ν F) - l.energy F) * l.f d

end Beam
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
