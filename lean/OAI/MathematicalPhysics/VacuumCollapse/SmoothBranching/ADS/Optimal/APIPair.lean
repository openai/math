module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIArena

/-!
# Paired quadratic observables for the doubled Dirac evolution

`PairAPI` is the spatial operator calculus step in exponent optimality.
This file is its interface, stated entirely for classical piecewise fields;
in particular it does not require any extra assumptions about operators,
propagators, or spectral decompositions.

If `x` and `y` are approximate Dirac solutions and `y` a temporal derivative
of `x`, then

* `x` has a spacetime parity to first order.
* Quadratic observables of the **top** field `y`, with small and
  approximately odd coefficients, gain a factor of smallness upon pairing
  times separated by π. The output includes a small correction derivative
  (temporal integration by parts). Spatial derivatives of the lower field
  `x` can appear in one of the slots.

By decoupling the linear parity and top-order cancellation results,
the coefficient parity requirement only enters the latter result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set MeasureTheory
open scoped InnerProductSpace Real
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

namespace Song

def free (c : Clifford) (y : Side Fiber) : Side Fiber :=
  fun s p => (∑ i, c.γ i (freq i y s p)) - y s p

def defect (c : Clifford) (P : Play) (y : Side Fiber) : Side Fiber :=
  fun s p => Complex.I • diff 0 y s p -
    ((∑ i, P.G c i s p (freq i y s p)) - y s p)

def bracket (t : ℝ) (x y : Side Fiber) : ℂ :=
  ∑ s : Bool, ∫ q in Action.Height.north, ⟪x s (t,q), y s (t,q)⟫_ℂ ∂area3

/-- Real part suffices, since coefficients may be complex. -/
def obs (x y : Side Fiber) (K : Side Endo) (N : Fin 3 → Side Endo) (t : ℝ) : ℝ :=
  (bracket t y (fun s p => K s p (y s p) + ∑ i, N i s p (freq i x s p))).re

def both (a b t : ℝ) : Prop := a ≤ t ∧ t + π ≤ b

def Rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b ε : Hy ℝ) (u : Hy (Side E)) : Prop :=
  ∀ (w : List (Fin 4)), w.length ≤ 12 →
    ∀ s : Bool, ∀ p : Hy ESU, Ev (p ∈ iSlab (Icc a b)) → ‖dw w u s p‖ ≲ ε

structure Tempo (c : Clifford) (P : Hy Play) (a b ε : Hy ℝ) : Prop where
  pos : Ev (0 < (ε : ℝ))
  tiny : ε ≺ 1
  plays : Ev (Plays c (Icc a b) P)
  g (i) : Rate a b ε ((P : Play).g i)
  s : Rate a b ε (P : Play).s
  r (i) : Rate a b ε ((P : Play).r i)
  e (i j) : Rate a b ε ((P : Play).e i j)

structure Note (c : Clifford) (P : Hy Play) (a b ε : Hy ℝ)
    (y : Hy (Side Fiber)) : Prop where
  stitch : Ev (Stitched 0 (Icc a b) y)
  size (s : Bool) (t : Hy ℝ) : Ev ((t : ℝ) ∈ Icc a b) → slice t (y s) ≲ ε
  error (s : Bool) (t : Hy ℝ) : Ev ((t : ℝ) ∈ Icc a b) → slice t (defect c P y s) ≲ ε^2

structure Accent (a b ε : Hy ℝ) (K : Hy (Side Endo)) : Prop where
  stitch : Ev (Stitched 1 (Icc a b) K)
  rate : Rate a b ε K
  odd (t : Hy ℝ) (ht : Ev (both a b t)) (s : Bool)
    (q : Hy S3) (hq : Ev (q ∈ Action.Height.north)) :
      ‖Δ K s (t,q)‖ ≲ ε^2

end Song

open Song

class PairAPI : Prop where
  ibp {x y : Side Fiber} {I : Set ℝ}
      (hx : Stitched 0 I x) (hy : Stitched 0 I y) {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    bracket t (freq i x) y = bracket t x (freq i y)

  elliptic (c : Clifford) {y : Side Fiber} {I : Set ℝ}
      (hy : Stitched 0 I y) {t : ℝ} (ht : t ∈ I) (i : Fin 3) (s : Bool) :
    slice t (freq i y s) ≤ ∑ s : Bool, slice t (free c y s)

  parity {c : Clifford} {P : Hy Play} {a b ε : Hy ℝ}
      (h : Tempo c P a b ε) {x : Hy (Side Fiber)}
      (hx : Note c P a b ε x)
      (hy : Note c P a b ε (diff 0 x))
      (t : Hy ℝ) (ht : Ev (both a b t)) (s : Bool) :
    slice t (Δ x s) ≲ ε^2

  correct {c : Clifford} {P : Hy Play} {a b ε : Hy ℝ}
      (h : Tempo c P a b ε) {x y : Hy (Side Fiber)}
      (hx : Note c P a b ε x)
      (hy : Note c P a b ε y)
      (j : ℕ) (hxy : Ev (diff 0 x = (j : ℝ) • (y : Side Fiber)))
      {K : Hy (Side Endo)} {N : Hy (Fin 3 → Side Endo)}
      (hK : Accent a b ε K)
      (hN : ∀ i : Fin 3, Accent a b ε (N i)) :
    ∃ g : Hy (ℝ → ℝ), ∀ t : Hy ℝ, Ev (both a b t) →
      Ev (DifferentiableAt ℝ (g : ℝ → ℝ) t) ∧ |g t| ≲ ε^4 ∧
      |obs x y K N t + obs x y K N (t + π) - deriv g t| ≲ ε^4

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal
