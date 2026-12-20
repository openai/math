module
public import OAI.NumberTheory.HeckeWeil.G.Scaled
public import OAI.NumberTheory.HeckeWeil.AR.WithTop
public import OAI.NumberTheory.HeckeWeil.AR.Transfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Scaling a stage -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ} [RescaleAPI.{1}]

/-- Uniform scaling; height scales quadratically. -/
@[implicit_reducible] def Stage.scaled (S : Stage ν) (c : ℝ) : Stage ν where
  toBare := S.toBare.scaled c
  h := Rescale.cost c S.h
  isHeight := {
    arith := Rescale.arithmetic c S.arith
    h_act := fun g x => congrArg (_ * ·) (S.isHeight.h_act g x.val)
    h_ten := fun x y =>
      (congrArg (_ * ·) (S.isHeight.h_ten x.val y.val)).trans (WT.mul_add ..)
    h_stack := fun I x => (congrArg (_ * ·) (S.isHeight.h_stack I (fun i => (x i).val))).trans (by
      rw [mul_left_comm, WT.mul_sum]
      rfl)
    h_mix := fun I g x => congrArg (_ * ·) (S.isHeight.h_mix I g x.val)
  }

namespace Scaled

variable (S : Stage ν) (c : ℝ) {A : S.F}

lemma height (x : (S.scaled c).X A) :
    (S.scaled c).h x = ↑(Rescale.factor c ^ 2 : ℝ) * S.h x.val := rfl

lemma val_R (v : P) (x : (S.scaled c).X A) :
    ((S.scaled c).R v x).val = S.R v x.val := rfl

lemma charge_eq (v : P) (x : (S.scaled c).X A) (z : (S.scaled c).Y v A) :
    charge ((S.scaled c).R v) x z = Rescale.factor c ^ 2 * charge (S.R v) x.val z.val :=
  Rescale.charge_map c (S.solar v).toIsSolar x z

end OAI.NumberTheory.HeckeWeil.G.Scaled
