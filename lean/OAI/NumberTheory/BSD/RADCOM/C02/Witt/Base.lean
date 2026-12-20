module

public import OAI.NumberTheory.RankCircuits.WBase

set_option autoImplicit false

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open scoped TensorProduct

variable (p : Nat.Primes)

/-- Nonnegative attained negative-log depth. -/
def Attain (w : ℝ) : Prop :=
  ∃ x : Ainf p, W.IsTeich x ∧ ‖W.ghost 0 x‖ = Real.exp (-w)

/-- At attained depths this is a scalar Teichmüller element of that depth.
We do not require a particular normalization of roots; multiplicative up to units. -/
@[no_expose] def theta (w : ℝ) : Ainf p := by
  classical
  exact if h : Attain p w then h.choose else 1

variable {p} {w : ℝ}

lemma Attain.theta_spec (h : Attain p w) :
    W.IsTeich (theta p w) ∧ ‖W.ghost 0 (theta p w)‖ = Real.exp (-w) := by
  rw [theta, dite_eq_left h]
  exact h.choose_spec

/-!
## Length

Ordinary length (`tight=False`) works without finite-generation assumptions;
tight lengths will separately capture finite presentability.
-/

section length
variable {M : Type*} [AddCommGroup M] [Module (Ainf p) M]
local notation "S" => Submodule (Ainf p) M

namespace Length

/-- Kill the subquotient by θ(w). -/
def Kills (L U : S) (w : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ U → theta p w • x ∈ L

/-- Divisibility of elements modulo L. -/
def Gen (L : S) (x y : M) : Prop := ∃ a : Ainf p, y - a • x ∈ L

/-- Layer from L to U of weight v.
Uniserial; weight the infimum scalar depth killing it.
In tight mode additionally require cyclic of annihilator (p,θ(v)).
(The latter ideal is given here by the equivalent ghost-ring depth test.) -/
structure Layer (tight : Prop) (L U : S) (v : ℝ) : Prop where
  le : L ≤ U
  total : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → Gen L x y ∨ Gen L y x
  nonneg : 0 ≤ v
  kills : ∀ ⦃a⦄, Attain p a → v < a → Kills L U a
  lower : ∀ ⦃a⦄, Attain p a → Kills L U a → v ≤ a
  strict : tight → Attain p v ∧ ∃ x ∈ U, (∀ y ∈ U, Gen L x y) ∧
    ∀ a : Ainf p, a • x ∈ L ↔ W.Deep 1 v a

/-- Filtration by layers, with total weight. -/
inductive Chain (tight : Prop) (L : S) : S → ℝ → Prop where
  | refl : Chain tight L L 0
  | step {U V : S} {a b : ℝ} (prev : Chain tight L U a) (layer : Layer tight U V b) :
      Chain tight L V (a + b)

end Length

open Length

/-- Good interval. -/
def Sized (L U : S) : Prop := ∃ v, Chain False L U v

/-- Finite-presentation version. -/
def Tight (L U : S) : Prop := ∃ v, Chain True L U v

/-- Length of good interval. -/
@[no_expose] def len (L U : S) : ℝ := by
  classical
  exact if h : Sized L U then h.choose else 0

lemma Sized.len_spec {L U : S} (h : Sized L U) : Chain False L U (len L U) := by
  rw [len, dite_eq_left h]
  exact h.choose_spec

/-- Colength of a lattice. -/
def colength (L : S) : ℝ := len L ⊤

end length

/-! ## Digit groups -/

variable (p) (D : Type*) [AddCommGroup D]

/-- Additive version of IsPGroup. -/
def Primary : Prop := ∀ d : D, ∃ k : ℕ, p.val ^ k • d = 0

/-- Total digit weight of a finite p-group. -/
def weight : ℝ := Real.log (Nat.card D) / Real.log p.val

/-- The ambient module for model lattices. -/
abbrev Amb := Ainf p ⊗[ℤ] D

/-- Submodules; lattices are represented as such, in opposite orientation. -/
abbrev Lat := Submodule (Ainf p) (Amb p D)

variable {D} {E : Type*} [AddCommGroup E]

def ambMap (f : D →+ E) : Amb p D →ₗ[Ainf p] Amb p E :=
  f.toIntLinearMap.baseChange (Ainf p)

variable {p}

/-- Scalar shift. -/
def shift (L : Lat p D) (w : ℝ) : Lat p D :=
  L.map (theta p w • LinearMap.id)

end OAI.NumberTheory.BSD.RADCOM.Witt
