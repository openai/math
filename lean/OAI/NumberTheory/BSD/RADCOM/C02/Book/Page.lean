module
public import OAI.NumberTheory.HeckeWeil.Information.Basic
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.BookData

open OAI.NumberTheory.HeckeWeil AR Information MeasureTheory ProbabilityTheory
open scoped Real

/-- Law of a balanced reading with output alphabet α. -/
abbrev readLaw (α : Type) : Measure ℝ :=
  gaussianReal 0 (Real.log (Nat.card α)).toNNReal

/-- Family of balanced readings supported on one finite alphabet. -/
structure Page (A : Type) (X : Type*) [BTCone X] (ok : X → Prop) where
  read {α : Type} : (A → α) → X
  read_map {α β : Type} {f : A → α} :
    Uniform f → ∀ e : α ≃ β, read (fun a => e (f a)) = read f
  read_joint {α β : Type} {f : A → α} {g : A → β} :
    Uniform (fun a => (f a, g a)) → read (fun a => (f a, g a)) = cadd (read f) (read g)
  read_ok {α : Type} {f : A → α} :
    Uniform f → ok (read f)
  displ_zero {α : Type} {f : A → α} :
    Uniform f → displ 0 (read f) = readLaw α
  opp {α : Type} {f : A → α} :
    Uniform f → ∃ y, ok y ∧ displ 0 y = readLaw α ∧ cadd (read f) y = 0
  displ_read {α β : Type} {f : A → α} {g : A → β} :
    Uniform f → Uniform g →
    displ (read f) (read g) = gaussianReal 0 (dist (read f) (read g) ^ 2).toNNReal
  dist_le_info {α : Type} [AddCommGroup α] {f g : A → α} :
    Uniform f → Uniform g →
    dist (read f) (read g) ≤ 8 * √(info (fun a => f a - g a))

/-! Binary words as alphabets. -/

/-- A binary word. -/
abbrev Wire (n : ℕ) := Fin n → Bool

namespace Wire

variable {n m k : ℕ}

lemma card (n : ℕ) : Nat.card (Wire n) = 2 ^ n := by
  simp [Wire, Nat.card_eq_fintype_card]

lemma eq (g : Wire n ≃ Wire m) : n = m := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
  dsimp only
  rw [← card, ← card]
  exact Nat.card_congr g

/-- Concatenation. -/
def zip (h : n + m = k) : Wire n × Wire m ≃ Wire k :=
  h ▸ Fin.appendEquiv n m

/-- Product of permutations. -/
def par (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    Equiv.Perm (Wire k) :=
  (zip h).symm.trans ((g.prodCongr f).trans (zip h))

/-- Swap prefix and suffix of specified lengths. -/
def swap (h : n + m = k) (h' : m + n = k) : Equiv.Perm (Wire k) :=
  (zip h).symm.trans ((Equiv.prodComm _ _).trans (zip h'))

/-- Suffix-extension of a reading. -/
def pad {α : Type} (h : n + m = k) (f : Wire n → α) (w : Wire k) : α :=
  f ((zip h).symm w).1

end Wire
end OAI.NumberTheory.BSD.RADCOM.BookData
