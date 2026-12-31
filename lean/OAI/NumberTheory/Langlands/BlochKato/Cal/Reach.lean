module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tame
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tapestry

/-!
# Long range calibration

Interface for deriving `RingsAt`.

Here parameters are nets on one base `U : UFrame I`, which in use
can already vary over a spot. `Paced U L` means tame covariances,
depending only on long length L, not otherwise on the point of the
net. This proviso lets us verify estimates even over spots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands
open Cov EN Filter
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {I : Type} (U : UFrame I) (L : I → ℝ)

/-- Tame and a function only of length. -/
structure Paced {m : Type} [Fintype m] [DecidableEq m] (Q : I → Point m) : Prop where
  tame : Tame (U.cls (fun i => Real.exp (L i))) Q
  follows : ∃ f : ℝ → Point m, ∀ i, Q i = f (L i)

variable {κ : Type} {E : κ → Type}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {X : I → Geo finiteKit} {Ω : I → Type}
  (c : Tapestry E W X) (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i)

/-- Alongside `Weighs`. -/
structure Wings : Prop where
  long : Tendsto L U.f atTop
  heat {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m) :
    Tendsto (fun i => dist (warm (c i S 1) (L i))
      (c i S (Cov.scale (-L i) 1)) / L i) U.f (𝓝 0)
  /-- Absolute-scale agreement of squared distances under a common shear. -/
  far {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (S : Stack E (m ⊕ n)) (B : Matrix n m ℂ)
      (P Q : I → Point (m ⊕ n)) (hP : Paced U L P) (hQ : Paced U L Q) :
    Tendsto (fun i =>
      dist (c i S (lower B • P i)) (c i S (lower B • Q i)) ^ 2 -
      dist (c i S (P i)) (c i S (Q i)) ^ 2) U.f (𝓝 0)
  /-- Vanishing solar deficit (with radii factor). -/
  solar {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m)
      (P Q : I → Point m) (hP : Paced U L P) (hQ : Paced U L Q)
      (t : ℝ) (ht : 0 < t) :
    Tendsto (fun i =>
      let x := c i S (P i)
      let y := c i S (Q i)
      ((t * dist x y)^2 - ((e i).δ x y t (w i))^2) *
        (1 + dist x 0 + dist y 0)^2) U.f (𝓝 0)

/-- Columns put side by side. -/
def flank {m n z R : Type} (A : Matrix n m R) (C : Matrix n z R) :
    Matrix n (m ⊕ z) R := Matrix.of fun i => Sum.elim (A i) (C i)

variable {m n z : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Fintype z] [DecidableEq z]

/-- Relative to one auxiliary-source stack, linking physical graph A to M.
Here `dm` is minus the complex coefficient actually used on the main source. -/
structure Reaches (S : Stack E m) (T : Stack E n) (R : Stack E z)
    (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ)
    (D : Matrix z m ℂ) (dm : I → Matrix n m ℂ) : Prop where
  /-- Small auxiliary corrections matching the moving complex shear `dm`
  to high precision. -/
  correction (α : ℝ) (ha : 0 < α) :
    ∃ (C : ∀ i, Matrix n z (W i)) (dc : I → Matrix n z ℂ),
      Tendsto dc U.f (𝓝 0) ∧
      Tendsto (fun i => Real.exp (L i) • (M - dm i + dc i * (α • D))) U.f (𝓝 0) ∧
      -- Just the correction: vanishing generic displacement for fixed covariances.
      (∀ Q : Point ((m ⊕ z) ⊕ n),
        Tendsto (fun i =>
          let x := c i ((S.sum R).sum T) Q
          dist (push (Strip.shear (flank 0 (C i))) x) x) U.f (𝓝 0)) ∧
      -- Combined move: if it carries P to Q in covariance distance, the
      -- solar gap of the move between the chart points is o(L).
      (∀ P Q : I → Point ((m ⊕ z) ⊕ n), Paced U L P → Paced U L Q →
        Tendsto (fun i => dist (lower (flank (-dm i) (dc i)) • P i) (Q i)) U.f (𝓝 0) →
        Tendsto (fun i =>
          let x := c i ((S.sum R).sum T) (P i)
          let y := c i ((S.sum R).sum T) (Q i)
          (e i).δ (push (Strip.shear (flank (-A i) (C i))) x) y 1 (w i) / L i)
          U.f (𝓝 0))

end OAI.NumberTheory.Langlands.BlochKato.Cal
