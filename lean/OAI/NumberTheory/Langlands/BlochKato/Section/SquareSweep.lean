module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scene
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Square sweeping input to S8

The additional counts property used to deduce slope behavior on tensor products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet

variable {D : DivSys} {A : Type} [CompleteLattice A]

/-- Length at equal widths, on finite families. -/
def sweepLen (ell : Width → Gap A) (p : ℝ) (x : A) : ℝ :=
  (ell (fun _ => p) x ⊥).toReal

/-- Families generated up to a cutoff. With the two inputs on separate supports,
products on widths p and q map to width p+q. An ordered list of pairs contributes
at least the normalized rank product over each first-input increment. -/
structure Sweep (ell : Width → Gap A) (cut : D.pr → A → A)
    (free : A) (apart : A → A → Prop) where
  gen : Bool → A → ℝ → A
  le (i) {x} (hx : x ≤ free) (u) : gen i x u ≤ x
  spans (i) {x} (hx : x ≤ free) (u) : SpansDir ell cut i u (gen i x u)
  full (i) {x} (hx : x ≤ free) {u} (w : Width) (hu : w i < u) : ell w x (gen i x u) = 0
  zero (i) {x} (hx : x ≤ free) : gen i x 0 = ⊥
  count (i) {x y z} (hx : x ≤ free) (hy : y ≤ free) (hz : z ≤ free)
      (hle : x ⊓ y ≤ z) (h : apart x y)
      {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) (t : ℝ)
      (u : ℕ → ℝ) (hu : Monotone u) :
    ∑ k ∈ Finset.range n,
      (sweepLen ell p (gen i x (u (k+1))) - sweepLen ell p (gen i x (u k))) *
        sweepLen ell q (gen i y (t - u (k+1))) ≤
    sweepLen ell (p+q) (gen i z t) * q ^ 2

/-- Existence of sweep in a scene. -/
def Fam.Swept (F : Fam D) [Scene F] : Prop :=
  Nonempty (Sweep F.ell (fun d => F.cut d) (F.scalar 0) Apart)

end OAI.NumberTheory.Langlands.BlochKato.Section
