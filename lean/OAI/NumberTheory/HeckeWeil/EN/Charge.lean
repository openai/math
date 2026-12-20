module
public import OAI.NumberTheory.HeckeWeil.AR.Charge
public import OAI.NumberTheory.HeckeWeil.EN.Tensor
public import OAI.NumberTheory.HeckeWeil.EN.System

/-!
# Tensor and gate laws for charge

They follow by the corresponding laws for pairing (at finite
ray length). Thus augmented cost respects gates and adds under
tensor (also tensoring references).
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {A B : Reg s}

namespace Mor

variable {G H : Geo s} [Conical G] (f : Mor G H)

lemma solar : AxialSolar (f.apply (A := A)) where
  size x := f.size x
  dist_le x y := f.dist_le x y
  shift x t := f.shift x t

lemma charge_act (g : Gate A B) (x : G A) (y : H A) :
    charge f.apply (g.act x) (g.act y) = charge f.apply x y := by
  apply tendsto_nhds_unique_of_eventuallyEq (f.solar.tendsto_pair ..) (f.solar.tendsto_pair ..)
  filter_upwards with t
  rw [← Gate.act_dil, act, Gate.pair_act]

lemma charge_tensor (x : G A) (y : G B) (z : H A) (w : H B) :
    charge f.apply (x ⊗ₑ y) (z ⊗ₑ w) = charge f.apply x z + charge f.apply y w := by
  apply tendsto_nhds_unique_of_eventuallyEq (f.solar.tendsto_pair ..)
    ((f.solar.tendsto_pair ..).add (f.solar.tendsto_pair ..))
  filter_upwards with t
  rw [dil_tensor, tensor, pair_tensor, add_div]

end Mor

namespace Sys

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

lemma charge_act (v) (g : Gate A B) (x : S.G A) (y : S.L v A) :
    charge (S.R v) (g.act x) (g.act y) = charge (S.R v) x y :=
  Mor.charge_act ..

lemma charge_tensor (v) (x : S.G A) (y : S.G B) (z : S.L v A) (w : S.L v B) :
    charge (S.R v) (x ⊗ₑ y) (z ⊗ₑ w) = charge (S.R v) x z + charge (S.R v) y w :=
  Mor.charge_tensor ..

variable (V : Finset ι)

lemma reward_act (p : Gate A B) (z : ∀ v, S.L v A) (f x : S.G A) :
    reward ν S.R V (fun v => p.act (z v)) (p.act f) (p.act x) = reward ν S.R V z f x := by
  simp only [reward, Gate.pair_act, charge_act]

lemma reward_tensor (z : ∀ v, S.L v A) (w : ∀ v, S.L v B)
    (f x : S.G A) (g y : S.G B) :
    reward ν S.R V (fun v => z v ⊗ₑ w v) (f ⊗ₑ g) (x ⊗ₑ y) =
      reward ν S.R V z f x + reward ν S.R V w g y := by
  simp only [reward, pair_tensor, charge_tensor, mul_add, Finset.sum_add_distrib]
  abel

lemma aug_act (p : Gate A B) (z : ∀ v, S.L v A) (f x : S.G A) :
    aug ν S.R S.h V (fun v => p.act (z v)) (p.act f) (p.act x) =
      aug ν S.R S.h V z f x := by
  rw [aug, reward_act, h_act, aug]

lemma aug_tensor (z : ∀ v, S.L v A) (w : ∀ v, S.L v B)
    (f x : S.G A) (g y : S.G B) :
    aug ν S.R S.h V (fun v => z v ⊗ₑ w v) (f ⊗ₑ g) (x ⊗ₑ y) =
      aug ν S.R S.h V z f x + aug ν S.R S.h V w g y := by
  rw [aug, reward_tensor, h_tensor, neg_add, WithTop.coe_add, aug, aug, add_add_add_comm]

end Sys

end OAI.NumberTheory.HeckeWeil.Ent
