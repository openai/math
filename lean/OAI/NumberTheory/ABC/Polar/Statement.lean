module

public import OAI.NumberTheory.ABC.Polar.Moments
public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Equivariant polarization (§5)

This is the interface used by the decoders in §6. We package the required
consequence of the polynomial identity in Lemma "Equivariant polarization":
a linear map carrying jet congruences along the encoding matrix, with a degree
bound in each channel separately.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt Filter

/-- A linear polarization along the integer matrix `A`, through weight `D`,
with degree bound `d` per channel. -/
structure Polarization {I J : Type} [Fintype J] [DecidableEq I]
    (A : I → J → ℤ) (p s : ℕ) [Fact p.Prime] (D d : ℝ) where
  T : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p)
  one : T 1 = 1
  deg (f) (i : I) : Deg (fun x => if x.1 = i then wt p x else 0) d (T f)
  jet {f g z r} : Deg (wt p) D f → Deg (wt p) D g → Jet z r f g →
    Jet (fun i => ∑ j, (A i j : W p s (ZMod p)) * z j) r (T f) (T g)

/-- Required conclusion of the equivariant polarization lemma (§5). -/
def PolarStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000)
        ((s : ℝ) * q * (p : ℝ) ^ (s - 1)))

end OAI.NumberTheory.ABC.Polar
