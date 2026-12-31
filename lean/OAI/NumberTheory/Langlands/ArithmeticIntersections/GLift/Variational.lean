module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.EN.PrintWorld.OK.WorldPrintCost
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.EN.AugCost
public import OAI.NumberTheory.Langlands.EN.IsHN

/-! # Gaussian lift: minimization statement in the full target -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
open Arith EN

variable {K : LabelKit} {R : Arith} [HaveSun] [Full R]
  {N : Sky K R} (G : GLift N) [G.Good]
  {V : Type} (f : V → R.Place)
  (hc : Pairwise fun i j => (f i).Coprime (f j))
  (hd : (R.setup f).Good)
  {S : RefSpec V} (hs : S.Valid (N.world f).wt)
  {A : Lab K} (z : (N.world f).Refs S A)
  (t : PosReal)

include hd

lemma objective (x : State N.gen A) :
    EN.obj ((R.setup f).cost S ((G.world f t).refs z)) (G.gen t x) =
      ↑t.val * EN.obj ((N.world f).cost S z) x := by
  have := G.blue
  have := hd.cone
  unfold EN.obj
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr t.prop.le)
      (EReal.coe_ne_top _),← EReal.coe_mul, ← mul_div_assoc]
  erw [(G.ok f t).cost z x, (G.gen t).norm_sq x]

include hc hs

/-- Simultaneous minimizer, for all multipliers. See `IsHN.min` for
minimality, `IsHN.unique` for uniqueness, `IsHN.obj_value` for finiteness. -/
theorem variational :
    ∃ x, IsHN ((N.world f).cost S z) x ∧
      ∀ t, IsHN ((R.setup f).cost S ((G.world f t).refs z)) (G.gen t x) := by
  have := G.blue
  have : GoodWorld (N.world f) := Sky.Good.good_world f hc
  refine ⟨_, World.isHN _ hs _, fun t => ?_⟩
  have := hd.cone
  erw [G.mapsMin f hc t hs z]
  exact (hd.goodHeight ((G.ok f t).neutral A)).isHN_aug hs _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
