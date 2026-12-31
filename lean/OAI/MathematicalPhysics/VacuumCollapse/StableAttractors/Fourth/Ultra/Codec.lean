module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Flow

/-!
# Retained propagation

Output interface of the short-step microlocal argument. The retained
operator is analysis, masking, synthesis. Products insert true wave
steps between these. See `tiles` in Sixth.Tiles.Theorem; compare Outer.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Slab
variable {ι : Type} [Fintype ι]

/-- Physical operations: retention and localized discrepancy.
The proofs below the interface need no access to the tile space itself. -/
structure Codec (ι : Type) [Fintype ι] where
  R : ℝ → Datum ι →ₗ[ℝ] Datum ι
  D : ℝ → Datum ι → Datum ι

/-- Retained product through seams i to j, including both endpoint
retentions if i < j; on a singleton, just retention. -/
def Codec.send (c : Codec ι) (G : Medium ι) (τ : ℕ → ℝ) (i : ℕ) :
    ℕ → Datum ι →ₗ[ℝ] Datum ι
  | 0 => c.R (τ 0)
  | j+1 => if i ≤ j then
      (c.R (τ (j+1))).comp ((U G (τ j) (τ (j+1))).comp (c.send G τ i j))
    else c.R (τ (j+1))

/-- Vanishing on the negative side of inlet with optional separation. -/
def Supported (s : Setup ι) (t a : ℝ) (p : Datum ι) : Prop :=
  Vanishes p {x | s.inlet (X.cons t x) < a}

/-- Vanishing through outlet. -/
def Beyond (s : Setup ι) (t a : ℝ) (p : Datum ι) : Prop :=
  Vanishes p {x | s.outlet (X.cons t x) < a}

/-- Single-seam requirements:
* retention vanishes at inflow;
* its output on input supported beyond a short outer collar
  is negligible (relative to input);
* for input vanishing through a bit of the inflow collar,
  we can repair on the inner domain with an inflow-vanishing
  correction; the correction is controlled by a low norm
  and has negligible tail beyond a fixed band
  (both modulo negligible fractions of input). -/
structure GoodCodec (k : Scale) (s : ℋ (Setup ι)) (n : ℕ) (C : ℝ)
    (c : ℋ (Codec ι)) : Prop where
  support : Ev (∀ t p, Supported s t (k.val ^ (-6 : ℝ)) (c.R t p))

  localizes (t : ℋ ℝ) (p : ℋ (Datum ι))
      (hp : Ev (Beyond s t (k.val ^ (-3 : ℝ)) p)) (a : ℝ) :
    k.g.Dom (Y n (c.R t p)) (k.val ^ a * Y n p)

  repair : Ev (∀ t p, Supported s t (k.val ^ (-3 : ℝ)) p →
    Supported s t (k.val ^ (-6 : ℝ)) (c.D t p) ∧
    Beyond s t (k.val ^ (-5 : ℝ)) (p - c.R t p - c.D t p))

  repair_bound (t : ℋ ℝ) (p : ℋ (Datum ι))
      (hp : Ev (Supported s t (k.val ^ (-3 : ℝ)) p)) (a : ℝ) :
    k.g.Dom (Y n (c.D t p))
      (k.val ^ (C * (n+1 : ℝ)) * Y 1 p + k.val ^ a * Y n p)

  repair_tail (t : ℋ ℝ) (p : ℋ (Datum ι))
      (hp : Ev (Supported s t (k.val ^ (-3 : ℝ)) p)) (a : ℝ) :
    k.g.Dom (Y n (high (k.val ^ C) (c.D t p))) (k.val ^ a * Y n p)

/-- Cost of retained products in the pair norm on log-length windows. -/
structure SendBound (k : Scale) (n : ℕ) (l : Lane)
    (times : ℋ (Set ℝ)) (G : ℋ (Medium ι)) (C W : ℝ)
    (c : ℋ (Codec ι)) : Prop where
  bound (τ : ℋ (ℕ → ℝ)) (i j : ℋ ℕ)
      (hg : Ev (Grid k.val τ i j))
      (hw : Ev (τ j - τ i ≤ W * Real.log k.val))
      (ht : Ev (Set.Icc (τ i) (τ j) ⊆ times))
      (p : ℋ (Datum ι)) :
    k.g.Dom (Y n (c.send G τ i j p))
      (k.val ^ (l.cost C n) * Real.exp (l.rate n * (τ j - τ i)) * Y n p)

/-- Transport of band inputs by retained products on log-length windows
leaves negligible tails in the pair norm above any larger band. -/
structure SendTail (k : Scale) (n : ℕ)
    (times : ℋ (Set ℝ)) (G : ℋ (Medium ι)) (C W : ℝ)
    (c : ℋ (Codec ι)) : Prop where
  tail (τ : ℋ (ℕ → ℝ)) (i j : ℋ ℕ)
      (hg : Ev (Grid k.val τ i j))
      (hw : Ev (τ j - τ i ≤ W * Real.log k.val))
      (ht : Ev (Set.Icc (τ i) (τ j) ⊆ times))
      (p : ℋ (Datum ι)) (x b : ℝ) (hx : C ≤ x) (hb : YBand k x b p)
      (y : ℝ) (hy : x < y) :
    k.Negl (Y n (high (k.val ^ y) (c.send G τ i j p)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
