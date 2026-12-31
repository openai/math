module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Exposure sheets and lines

Data for pulse:list in pulses. Interval convention left-open right-closed.

A sheet `S` records exposures without assuming that `ι` really indexes line
coordinates. The count and fold do not need any field. When used with
`L : Lines ι E`, one uses covectors `L.coeff`, permuted by Galois.

Here `ι` indexes *both* covectors and ambient coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-- Galois-permuted lines with choice of bases, expressed as the
coordinatizing isomorphism. -/
structure Lines (ι E : Type) [Fintype ι] [DecidableEq ι] [Field E] [NumberField E] where
  coeff : GL ι E
  perm : Gal(E/ℚ) →* Equiv.Perm ι
  law (σ : Gal(E/ℚ)) (i j : ι) : coeff (perm σ i) j = σ (coeff i j)

/-- Data of the exposures. Empty intervals allowed. -/
structure Sheet (ι κ : Type) where
  color : κ → ι
  lo : κ → ℝ
  hi : κ → ℝ

namespace Sheet

variable {ι κ : Type} (S : Sheet ι κ)

def band (a : κ) : Set ℝ := Set.Ioc (S.lo a) (S.hi a)
def len (a : κ) : ℝ := max (S.hi a - S.lo a) 0

/-- Translation of the intervals individually, adding to both endpoints. -/
def translate (x : κ → ℝ) : Sheet ι κ :=
  ⟨S.color, S.lo + x, S.hi + x⟩

/-- Apply a function on colors, leaving intervals unchanged. -/
def recolor {ι' : Type} (f : ι → ι') : Sheet ι' κ :=
  ⟨f ∘ S.color, S.lo, S.hi⟩

/-- Reindex. -/
def reindex {κ' : Type} (f : κ' → κ) : Sheet ι κ' :=
  ⟨S.color ∘ f, S.lo ∘ f, S.hi ∘ f⟩

/-- Small perturbation of endpoints. -/
def Near (S' : Sheet ι κ) (δ : ℝ) : Prop :=
  S.color = S'.color ∧ (∀ a, |S.lo a - S'.lo a| ≤ δ) ∧ (∀ a, |S.hi a - S'.hi a| ≤ δ)

variable [Fintype κ]

def total : ℝ := ∑ a, S.len a

open Classical in
def mass (i : ι) : ℝ := ∑ a, if S.color a = i then S.len a else 0

open Classical in
def count (u : ℝ) (i : ι) : ℕ :=
  ∑ a, if S.color a = i ∧ u ∈ S.band a then 1 else 0

def turn (P : ℝ) (θ : Equiv.Perm ι) (n : ℤ) (u : ℝ) (i : ι) : ℕ :=
  S.count (u + n * P) ((θ ^ n)⁻¹ i)

def times (P : ℝ) (θ : Equiv.Perm ι) (u : ℝ) (i : ι) : ℕ :=
  ∑ᶠ n, S.turn P θ n u i

def fold {M : Type*} [CommMonoid M] (P : ℝ) (θ : Equiv.Perm ι)
    (β : ℤ → M) (u : ℝ) (i : ι) : M :=
  ∏ᶠ n, β n ^ S.turn P θ n u i

end Sheet

namespace Lines

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Field E] [NumberField E]
variable (L : Lines ι E)

/-- Mean of f on the Galois orbit. -/
def avg (f : ι → ℝ) (i : ι) : ℝ :=
  (∑ σ : Gal(E/ℚ), f (L.perm σ i)) / Fintype.card Gal(E/ℚ)

/-- Apply covectors to a rational point. -/
def coord (x : ι → ℚ) : ι → E :=
  L.coeff.val.mulVec (fun i => x i)

end Lines

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
