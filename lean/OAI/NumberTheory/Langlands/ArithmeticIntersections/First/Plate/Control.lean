module

public import OAI.NumberTheory.Langlands.Reactor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CompartmentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveMinimize.MinAPI

/-! # Control from arithmetic lift -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

open Geometry.Langlands
open Arith Search

variable [HaveSun] [Fire] [HaveMinimize]
    {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
    {N : Sky o.kit B.R} [B.Regular] [Full B.R] [Ambient B.R] [N.Good]
    (P : Plate N T C) (X : o.plan.rows)

local notation "g" => P.console.rated.indicators
local notation "M" => P.machine

attribute [local instance] Rated.goodWorld

private lemma reactor {Λ A H} (h : GLift.Posted N g X Λ A H) :
    (M).Reactor B X Λ A H := by
  have hn (k : ℕ) (v : FinPlace (T.K k)) :
      0 < (Rated.world T N k).wt v := (B.place _ v.toPlace).weight_pos
  have go k := h _ (B.coprimeFinite (T.K k))
    (HaveMinimize.strong inferInstance _ (B.coprimeFinite _)) (hn k)
    (fun v => P.console.rated.windows _)
  refine ⟨(go 0).1,fun k v Q => ?_⟩
  rw [← Base.Regular.weight (B := B)]
  exact (go k).2 v Q

variable [RecognitionAPI.{0}] [GLift.CompartmentAPI]
    (G : GLift N) [G.Good]

public theorem control (hx : 0 < den (Sb ((M).gen X))) {Λ} (hΛ : 0 < Λ) :
    ∃ t H, (M).Reactor B X Λ (G.row t (o.plan.label X).lab) H ∧
      ∀ f : Score2 (Sb ((M).gen X)), H f = (G.flag t ((g).genState f)).toScore := by
  change 0 < rk (⊤ : Sb ((g).gen X)) at hx
  rw [Sb.rk_top] at hx
  obtain ⟨t,H,h,e⟩ := G.postActual g X hΛ hx
  exact ⟨_,_,P.reactor X h,e⟩

include G in
public theorem active (hx : 0 < den (Sb ((M).gen X))) : (M).Active B X := by
  intro _ hp
  obtain ⟨_,_,h,-⟩ := P.control X G hx hp
  exact ⟨_,_,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
