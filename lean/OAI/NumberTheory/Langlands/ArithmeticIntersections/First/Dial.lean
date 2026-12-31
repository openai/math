module
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
import OAI.NumberTheory.Langlands.SectorAPI

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Console
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BX.BX
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenLoc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid

/-! # Ordinary model selection on the sectors of a screen -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open EN Meters

variable {o : OrdFrame} {T : PlaceTower} {B : Base}

structure Dial (o : OrdFrame) (T : PlaceTower) (B : Base)
    (N : Sky o.kit B.R) where
  rated : Rated N
  C : GField → ℝ
  P : Case o → Prop
  M : Sky.Screen B N (script T C P)

namespace Dial

variable {N : Sky o.kit B.R} (D : Dial o T B N)

abbrev S : Console T N where
  rated := D.rated
  model _ := Ordinary.model (D.M.loc ..)
  C := D.C

abbrev On (E : Set Nat.Primes) := D.M.Valid E o.labScale.rate 1

def install {C P} {M : Sky.Screen B N (script T C P)}
    {E} (hm : M.Valid E o.labScale.rate 1) :
    Dial o T B N :=
  ⟨fun A => (hm.rate_eq A).trans (one_mul _),C,P,M⟩

variable [B.Regular] [N.Good] [N.Grouped]
    {D} {E : Set Nat.Primes} (h : D.On E)

include h

theorem On.valid [Fire] : D.S.Valid E := by
  intro p hp n v
  refine Ordinary.valid_of_laws ?_ (h.good_loc hp (B.subsector_prime v.prop))
    zero_lt_one (h.rate_loc _)
  intro d _
  have := o.finiteRate d
  unfold OrdFrame.digit
  infer_instance

variable {p : Nat.Primes} (hp : p ∈ E) {n : ℕ} (v : AbovePrime (T.K n) p)
    (i : Label D.P) {t : ℝ}
include hp

local notation "u" => B.place _ v.val.toPlace
local notation "z" => N.sun u (dilate t (D.M.shot i))

theorem On.low (ht : 0 < t) : Emits i.val.tape z 0 := by
  rw [← anchor_zero]
  exact (h.good_loc hp (B.subsector_prime v.prop)).eq (.inr (.low i ⟨t,ht.le⟩ ht))

theorem On.aim [B.R.Grouping] [B.R.GroupingEval] (ht : 0 < t) (k : i.val.F ≤ T.K n) :
    Emit (vecLab i.val.F i.val.m (i.val.gauge p t)) (readMap _ _ _ _) z
      ((D.M.loc p u).sample (i.val.name (through T k v) t)) := by
  have hv := B.subsector_prime v.prop
  have g := h.goodAt_loc hp hv (c:=.sector (T.K n) v.1)
    (fun ω => B.sector_eq_iff.mpr (hv.eval.picks_expand ω))
  exact g.eq (.inr (.aim i ⟨t,ht.le⟩ ht k v))

end Dial
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
