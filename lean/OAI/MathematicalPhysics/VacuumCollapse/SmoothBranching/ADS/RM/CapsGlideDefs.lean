module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Two conditions for annular estimates

* `ZoomPDO`: smooth operator with symbol and estimates of every order at
  the indicated frequency scale. Typical example: a smooth spectral
  cutoff to the corresponding annulus.
* `Fresco`: structural description of order zero operator where coefficient
  regularity across the wall can be lowered at lower orders. This is useful
  in getting bounds not just through a single annulus but across annuli,
  even with the jumps at the wall.

For use e.g. in the flat and ray estimates, ADS Xflat, Xray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J : Type}

/-- Smooth PDO estimates concentrated at a single scale. -/
def ZoomSmooth [HPeriod] (b : Budget) (A p : Hy ℝ) (X : Hy (COp I J)) : Prop :=
  ∀ m : ℝ, Smooth b (A / p^m) m X

/-- PDO estimates with principal symbol, at a single scale. The symbol
uses unscaled frequency, as in `Principal`. -/
def ZoomPDO [HPeriod] [Fintype I] [Fintype J] (b : Budget) (A p : Hy ℝ)
    (X : Hy (COp I J)) (a : Hy (FSym I J)) : Prop :=
  ∀ m : ℝ, Principal b (A / p^m) m X a

/-- A finite sum of a smooth operator and terms factoring through a
multiplication with limited smoothness at the wall. For a multiplier
at leading order we ask the two smooth side values to agree up to a
term divisible by the square of the wall coordinate. With each smoothing
factor (order −1) this requirement relaxes by one. At most one such gain
on each side of the multiplication.

Yields also two smooth completions: the operators using the two side
values of each multiplier. -/
inductive Fresco [HPeriod] (b : Budget) :
    Hy ℝ → Hy (COp I J) → Hy (Bool → COp I J) → Prop where
  | smooth {A : Hy ℝ} {X : Hy (COp I J)} (h : Smooth b A 0 X) :
      Fresco b A X (fun _ => X)
  | piece {K L : Type} [Fintype K] [Fintype L] {j k : ℕ}
      {f : Hy (Bool → ESU → Matrix K L ℂ)}
      {g : Hy (ESU → Matrix K L ℂ)}
      {A B C : Hy ℝ} {P : Hy (COp K J)} {Q : Hy (COp I L)}
      (hj : j ≤ 1) (hk : k ≤ 1)
      (hp : Smooth b A (- (j:ℝ)) P) (hq : Smooth b C (- (k:ℝ)) Q)
      (hf : ∀ s : Bool, Coeff b B (f s)) (hg : Coeff b B g)
      (match_eq : Ev (∀ x, f true x - f false x = ESU.z x ^ (2-j-k) • g x)) :
      Fresco b (A * B * C)
        (P ⊚ matrixOp (fun x => f (decide (0 ≤ ESU.z x)) x) ⊚ Q)
        (fun s => P ⊚ matrixOp (f s) ⊚ Q)

  | add {A : Hy ℝ} {X X' : Hy (COp I J)} {Y Y' : Hy (Bool → COp I J)}
      (h : Fresco b A X Y) (h' : Fresco b A X' Y') :
      Fresco b A (X + X') (Y + Y')
  | mono {A B : Hy ℝ} {X : Hy (COp I J)} {Y : Hy (Bool → COp I J)}
      (h : Fresco b A X Y) (hA : A ≲[b] B) :
      Fresco b B X Y
  | congr {A : Hy ℝ} {X X' : Hy (COp I J)} {Y Y' : Hy (Bool → COp I J)}
      (h : Fresco b A X Y) (hx : Ev (X = X')) (hy : Ev (Y = Y')) :
      Fresco b A X' Y'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
