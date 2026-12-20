module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.ByLeft
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P]
    (i : SlotV) (v : W.Place) (h : ℝ)

/-- Evaluation on reduction at v, duration h, vertex i. -/
abbrev localV : (W.R P).Map W.C :=
  (W.vertex P i).byLeft (v.tape h) (fun X => (W.bundle_vertex i X).flat)

theorem ob_localV (X) : (W.localV P i v h).ob X = v.red h ((W.vertex P i).ob X) :=
  Sheet.Map.ob_byLeft ..

theorem arr_localV (f) : (W.localV P i v h).arr f = v.redArr h ((W.vertex P i).arr f) :=
  Sheet.Map.arr_byLeft ..

theorem cut_localV (U) :
    (W.localV P i v h).cut U = (v.tape h).full * (W.vertex P i).cut U :=
  Sheet.Map.cut_byLeft ..

variable [Wide W.Neutral] [WideTensor W.Neutral]
local notation "N₀" => W.C.narrow W.Neutral

theorem point_localV :
    (W.ract P).Point (W.localV P i v h) (W.C.narrowIncl W.Neutral) where
  arr f g := by
    rw [arr_localV, arr_vertex_star, arr_localV, Place.redArr, Place.redArr, mul_assoc]
    rfl

theorem ob_localV_star (X : (W.R P).Ob) (Y : (N₀).Ob) :
    (W.localV P i v h).ob (X ⋆[W.ract P] Y) =
      (W.localV P i v h).ob X * Y.widen :=
  (W.point_localV P i v h).ob X Y

theorem arr_localV_star (f : (W.R P).Arr) (g : (N₀).Arr) :
    (W.localV P i v h).arr (f ⋆[W.ract P] g) =
      (W.localV P i v h).arr f * g.widen :=
  (W.point_localV P i v h).arr f g

theorem cut_localV_star (U : (W.R P).Cut) (V : (N₀).Cut) :
    (W.localV P i v h).cut (U ⋆[W.ract P] V) =
      (W.localV P i v h).cut U * V.widen :=
  (W.point_localV P i v h).cut U V

end OAI.NumberTheory.BSD.RADCOM.Coh
