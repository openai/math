module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScalesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.Adjoin

/-!
# Exact descent from upstream inputs
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open Elim Spectator

variable {R : Arith}

private theorem input [Ambient R] : Input R := by
  let := ChargeTensorAPI.proved
  constructor
  · intro A B J K
    rw [CutTilt.degree_append, ← add_assoc]
    exact A.conv_bonus ..
  · intro A B h one x
    rw [h.d_tRight, one, EReal.coe_one, one_mul]
  · intro A B h one J
    funext t
    rw [h.profit_bonus_tRight, one, one_mul]

private theorem ambient [HaveTiltTrick] (h : R.DescentScope) : Ambient R := by
  obtain ⟨⟨Λ,ec⟩,⟨v,vp⟩,_⟩ := h
  let := ec.full
  exact HaveTiltTrick.ambient v vp

variable [HaveTiltTrick] [ECRetAPI] [PriceAPI] [ModelAPI]

/-- Cut-only version. -/
public theorem cuts_api (h : R.DescentScope) : DescendsCuts R := by
  obtain ⟨⟨Λ,ec⟩,⟨v,vp⟩,rk⟩ := h
  let := ec.full
  let := HaveTiltTrick.ambient v vp
  let : Input R := input
  exact cuts ⟨Λ,ec⟩ ⟨v,vp⟩ rk

public theorem descent [WrapAPI] [WireLiftAPI] : DescentAPI := by
  refine ⟨cuts_api, ?_, ?_, ?_⟩
  · intro S h
    let := ambient h
    let : Input S := input
    let : FormScales S := formScales
    let := h.1.choose_spec.full
    exact forms h.1 (cuts_api h) h.2.2
  · intro S h
    let := ambient h
    exact formScales
  · intro S h A H n p U e r
    obtain ⟨V,rfl⟩ := cuts_api h A.gen H n p U e
    refine ⟨V,rfl,?_⟩
    let := ambient h
    let := ChargeTensorAPI.proved
    replace r := Bundle.d_ne_bot.mpr r
    refine Bundle.d_ne_bot.mp (fun b => r ?_)
    rw [n.d_tRight, b, EReal.mul_bot_of_pos (by exact_mod_cast p)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
