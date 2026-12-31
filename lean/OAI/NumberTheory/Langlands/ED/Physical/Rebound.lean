module

public import OAI.NumberTheory.Langlands.ED.Physical.Gimbal

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

variable {X : Cargo R Bool} (x : Loaded s X)
include x

lemma rebound :
    (shift (liftTest X)).rk = X.rk := by
  unfold shift liftTest
  rw [(x.ride (-reset)).ride_rk,x.ride_rk]
  ext W
  simp

private lemma undo {Y : Cargo R d} (y : Loaded s Y)
    (i j : Ray d) (h : j.step + i.step = 0)
    (z : Loaded s (drift i Y)) (a : Loaded s (drift j (drift i Y))) :
    (pair s (shift (liftTest X)) (drift j (drift i Y))).rk = (pair s X Y).rk ∧
    (pair s (shift (liftTest X)) (drift j (drift i Y))).deg = (pair s X Y).deg := by
  unfold shift liftTest
  have t (W : Matrix (Bool ⊕ d) (Bool ⊕ d) ℂ) :
      W + ((blow reset).step.sum j.step).mat + ((blow (-reset)).step.sum i.step).mat = W := by
    change W + (reset.sum _).mat + ((-reset).sum _).mat = W
    rw [add_assoc,← Width.mat_add,← Width.sum_add,h]
    simp
  have b := x.ride (-reset)
  have c := b.ride reset
  rw [b.rk_drift _ _ z c a,b.deg_drift _ _ z c a,x.rk_drift _ _ y b z,x.deg_drift _ _ y b z]
  simp [t]

lemma rebound_pair {Y : Cargo R d} (y : Loaded s Y) :
    (pair s (shift (liftTest X)) Y).rk = (pair s X Y).rk ∧
    (pair s (shift (liftTest X)) Y).deg = (pair s X Y).deg :=
  undo x y (calm d) (calm d) (zero_add _) y y

lemma rebound_two {Y : Cargo R Bool} (y : Loaded s Y) :
    (pair s (shift (liftTest X)) (shift (liftTest Y))).rk = (pair s X Y).rk := by
  have z := y.ride (-reset)
  exact (undo x y _ _ (add_neg_cancel reset) z (z.ride reset)).1

end OAI.NumberTheory.Langlands.ED.Physical
