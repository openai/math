module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Woven
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Rim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Looking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Ribbon

/-!
# Reflection window through UV
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector _root_.Filter
open scoped Ac
variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}

variable (s : Shadow u p p') (t : Shadow u q q') (h : P.Plugged)
local notation "bill" => ballot x.U x.v.lamp
local notation "pay" => ballot y.U y.v.lamp

def Neighborly (X : Sides x.v.lamp p) (Y : Sides x.v.lamp q) : Prop :=
  ∀ᶠ i in x.U.f,
    spur (woven s t) (rect _ p q X Y) i = rect _ _ _ (spur s X) (spur t Y) i

def mirror (ws : Holds x p) (wt : Holds x q) (w : Holds x (p.mul q))
    (g : Gilt P) :
    Looking x.U y.U x.v.lamp y.v.lamp p q p' q' where
  left := rim s h ws
  right := rim t h wt
  prism := rim (woven s t) h w
  domain := Neighborly s t
  mirrors := by
    choose tx hx using fun X => exists_tints s.strip (spur s X)
    choose ty hy using fun Y => exists_tints t.strip (spur t Y)
    refine ⟨tx, ty, fun X => rim_spur _ _ _ (hx X), fun Y => rim_spur _ _ _ (hy Y), ?_⟩
    intro X Y d
    exact rim_spur_congr (woven s t) h w d
      (tints_rect _ _ g (hx X) (hy Y))


end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
