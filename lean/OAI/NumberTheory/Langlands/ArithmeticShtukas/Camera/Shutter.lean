module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Spool

/-!
# Exposing negatives

The sensors below give a rank approximation at the level of an invoice.
For finitely many requested cash dimensions (pixels), ask that all but
a small joint kernel be exposed by rectangles, which are pairs of
individual-wire sensors. The reconstruction factor from each cash page
to a rectangle sensor (a moved pair product) is a morphism, and agrees
on requested masks after weighting the rectangle sensor by 0 or 1.

A stamp is allowed to cost as many coordinates as desired on the left;
on the right impose a subexponential bound in stage bits. The output
rank bounds are aggregate on each side separately and uniform through
the dynamic mask requests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} {x : K} {M A : Type}

variable {G : Sweep.Grid}

structure Shutter (Iva : Invoice G W x M A) where
  L : Type
  J : Type
  [fl : Fintype L]
  [fj : Fintype J]
  neg : L → K
  paper : Pixel G → J → K
  left (i) : W.arr x (neg i)
  right (u : Pixel G) (j) : W.arr (Iva.page u).y (paper u j)
  sel : L → J → M → Bool
  req : J → A

attribute [instance] Shutter.fl Shutter.fj

def Small {C : Ac.{0}} [Abel C] [Measured C] {T : C}
    {ι : Type*} {N : ι → C}
    (w : ∀ k, Mor T (N k)) (ε : ℝ) : Prop :=
  ∀ U : Sb T, (∀ k, U ≤ (w k).ker) → len C U.obj ≤ ε

namespace Shutter

variable {Iva : Invoice G W x M A} (Sht : Shutter Iva)

def Captures (u : Pixel G) (p : Stock.Tandem S) (basis : Set M) (ε : ℝ) : Prop :=
  ∃ w : ∀ k : Sht.L × Sht.J,
    W.arr (Iva.page u).z (Sht.neg k.1 ⊗ₒ Sht.paper u k.2),
    Small w ε ∧
    ∀ m ∈ basis, ∀ i j,
      (Iva.page u).cash m ≫ₐ w (i,j) = if Sht.sel i j m then
        W.join p (Sht.left i) (Sht.right u j) else 0

structure Exposed (s : Finset (Pixel G)) (basis : Set M) (ε c : ℝ) (d g : ℕ) : Prop where
  left : ∑ i, W.rank (Sht.neg i) ≤ c
  right : ∀ u ∈ s, ∑ j, W.rank (Sht.paper u j) ≤ c
  count : d * Fintype.card Sht.J ≤ 2 ^ bits g
  tag (u j) : Iva.tag u (Sht.req j) (Sht.right u j)
  captures : ∀ u ∈ s, ∀ p, Sht.Captures u p basis ε

end Shutter

structure Invoice.Pays (Iva : Invoice G W x M A) (schedule : ℕ → Set M)
    (n : ℕ → ℕ) : Prop where
  generates (u : Pixel G) (U : Sb (W.F (Iva.page u).z)) :
    (∀ m, ((Iva.page u).cash m).range ≤ U) → U = ⊤
  issue (s : Finset (Pixel G)) (b : Finset M) (ε : ℝ) (d : ℕ) : 0 < ε →
    ∃ c, ∀ᶠ t in atTop, ∃ Sht : Shutter Iva,
      Sht.Exposed s (b ∪ schedule t) ε c d (n t)
