module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.IntervalTheorem.BandTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.ScreenBandsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Access.Access
import OAI.NumberTheory.Langlands.PlaceTower.Enlarge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Rated.Dynamo

/-! # Short standalone interval theorem -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith

lemma views_apply (T : PlaceTower) (n p v x) :
    views T n p v x = algebraMap (QpBar p) (Cp p) (T.cast (T.K n) v x) := by
  simp [views,through,PlaceTower.emb]

lemma views_ok (T : PlaceTower) (n) : (views T n).OK := by
  intro p v x
  rw [views_apply, norm_algebraMap, norm_one, mul_one,T.norm_cast]

theorem interval_of_access [HaveSun] [HaveBase] [ScreenBandsAPI] [Access] :
    IntervalTheorem := by
  intro o F ι ok
  obtain ⟨B,hB⟩ := HaveBase.valid
  obtain ⟨T,rfl,he⟩ := PlaceTower.enlarge F ι ok
  have e : views T 0 = ι :=
    funext fun p => funext fun v => DFunLike.ext _ _ fun x =>
      (views_apply ..).trans (he p v x)
  subst ι
  obtain ⟨C,N,G,S,_,_,h⟩ := Access.narrow o T B
  have := G.blue
  have g := ScreenBandsAPI.bands G S h
  exact ⟨_,_, Rated.goodWorld .., N.replicates _, g.pp 0, g.intervals 0⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
