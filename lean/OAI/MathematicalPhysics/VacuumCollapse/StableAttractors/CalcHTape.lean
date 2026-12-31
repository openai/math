module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape

/-!
# Homogeneous Taylor coefficients

`HTape ι F n` is the piece of order `n` of a `Tape`. As there, derivatives,
**not** divided by factorials; `HTape.eval` and `Tape.eval` put in the
appropriate factors to evaluate a Taylor polynomial. To represent actual
Taylor coefficients one needs symmetry (`Symm`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

abbrev HTape (ι F : Type) (n : ℕ) := (Fin n → ι) → F

variable {E F ι κ : Type} {m n : ℕ}

/-- All partial derivatives of order `n`. -/
def htape (n : ℕ) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : HTape ι F n :=
  fun a => pds (List.ofFn a) f x

namespace HTape

def Symm (T : HTape ι F n) : Prop :=
  ∀ ⦃a b⦄, (List.ofFn a).Perm (List.ofFn b) → T a = T b

/-- Formal derivative, assuming symmetry. -/
def slice (T : HTape ι F (n+1)) (i : ι) : HTape ι F n :=
  fun a => T (Fin.cons i a)

variable [AddCommGroup F] [Module ℝ F]

/-- Rank-one coefficient. -/
def pure (n : ℕ) (ξ : ι → ℝ) (v : F) : HTape ι F n :=
  fun a => (∏ j, ξ (a j)) • v

/-- Associated homogeneous polynomial. -/
def eval [Fintype ι] (T : HTape ι F n) (x : ι → ℝ) : F :=
  (n.factorial : ℝ)⁻¹ • ∑ a, (∏ j, x (a j)) • T a

/-- Action by precomposition on polynomial variable. -/
def pre [Fintype ι] (T : HTape ι F n) (A : ι → κ → ℝ) : HTape κ F n :=
  fun b => ∑ a, (∏ j, A (a j) (b j)) • T a

end HTape

namespace Tape

def Symm (T : Tape ι F n) : Prop :=
  ∀ ⦃a b⦄, (a : TapeIdx ι n).val.Perm (b : TapeIdx ι n).val → T a = T b

/-- Value, or constant coefficient. -/
def value (T : Tape ι F n) : F :=
  T ⟨[], Nat.zero_le _⟩

/-- Restrict to degrees ≤ m. -/
def trunc (T : Tape ι F n) (h : m ≤ n) : Tape ι F m :=
  fun w => T ⟨w, w.property.trans h⟩

/-- All coefficients at degree m. -/
def part (T : Tape ι F n) (h : m ≤ n) : HTape ι F m :=
  fun a => T ⟨List.ofFn a, List.length_ofFn ▸ h⟩

/-- Formal derivative, assuming symmetry; prepends the index. -/
def slice (T : Tape ι F (n+1)) (i : ι) : Tape ι F n :=
  fun w => T ⟨i :: w.val, Nat.succ_le_succ w.property⟩

/-- Taylor polynomial. -/
def eval [Fintype ι] [AddCommGroup F] [Module ℝ F]
    (T : Tape ι F n) (x : ι → ℝ) : F :=
  ∑ i : Fin (n+1), (T.part (Nat.le_of_lt_succ i.isLt)).eval x

end Tape

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
