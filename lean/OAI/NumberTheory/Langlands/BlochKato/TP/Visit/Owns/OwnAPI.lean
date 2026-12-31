module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APISun

/-!
# Ownership of invisibility

TP Section AV (part of our alternative proof).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit

open Studio Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {J : Type} [Fintype J]

/--
Two properties of our analytic solutions, with no quantitative growth costs in the conclusion.

- `own`: invisibility (vanishing at finite shaves) propagates y → x between active vertices.
- `dawnRise`: how an ∞ prefix of an invisible active x rises through an x suffix (width increase
  at ∞). Suppose we have such solutions both before and after the suffix, and a second
  shared active vertex y whose pages match. Then if we add the width increase also to the depth
  of the ∞ prefix at x, we know exactly what new x prefix we have.
-/
structure Owns (B : Braid D dye) (T : TanShift D.E) (r : Echo.Radar K J) : Prop where
  own {d : Desk K} {A : Finset ℕ} {z} {x y : ℕ} :
    d.Plays D r.S → x ∈ A → y ∈ A → z ∈ ((d.orchestra B T r).auditorium A).tame →
    (∀ j, d.Blind B T y (fun k => z y k j)) →
    (∀ j, d.Blind B T x (fun k => z x k j))
  dawnRise {d d' : Desk K} {A A' : Finset ℕ} {z z'} {x y : ℕ} {t h : ℝ} :
    d.Plays D r.S → x ∈ A → y ∈ A → z ∈ ((d.orchestra B T r).auditorium A).tame →
    d'.Plays D r.S → x ∈ A' → y ∈ A' → z' ∈ ((d'.orchestra B T r).auditorium A').tame →
    x ≠ y → d.Suffix x h d' → 0 ≤ t →
    (∀ j, d.Blind B T x (fun k => z x k j)) → (∀ j, d'.Blind B T x (fun k => z' x k j)) →
    (∀ k j, B.rise T (d.page y k) (d'.page y k) (z y k j) = z' y k j) →
    ∀ j, B.rise T (d.sun x t) (d'.sun x (t + h)) (d.crop B T x t (fun k => z x k j)) =
      d'.crop B T x (t + h) (fun k => z' x k j)

end Visit
end OAI.NumberTheory.Langlands.BlochKato.TP
