module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian.Recipe
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Revenue.Unit

/-!
# Cooked yaw earns its fee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Emission Cuisine Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable [Serre.Available.{0}]

namespace Radian

namespace Cooked

variable {U : UFrame I} {F : Face} {σ : Bay F} {m : T.Records}
variable {r : Radian x} {vol : Qty → ℝ}
variable (k : r.Cooked U m σ vol) (h : Calories (m.station U F) (x.lamp m) vol)
include k h

lemma colength {w a y p c} (hw : σ.Wide w)
    (ha : Swell (x.machine m) (m.station U F) w a y p c) :
    len _ (r.portion U m w a).quot = c * r.cents := by
  have e := (len _).sb_add_quot (r.portion U m w a)
  erw [(k.flavor hw).length (ha.swarm h.pad.ge), h.worthy.price ha,
    mul_sub, mul_one, mul_assoc, mul_div_cancel₀ _ (h.pos hw.1).ne'] at e
  exact add_left_cancel (e.trans (sub_add_cancel _ _).symm)

lemma good :
    Recipe.Good (m.station U F) (r.recipe U m) σ.Wide (fare r.cents) where
  earns hw ha := by
    refine Revenue.of_unit (r.recipe_empty ..) ?_ ?_
    · simp only [Set.bot_eq_empty, fare_empty, mul_zero]
    · rw [recipe_univ, fare_univ]
      exact k.colength h hw ha
  sends hw ha hw' ha' le _ f s := by
    rcases Revenue.unit_cases s with rfl|rfl
    · exact le_trans le_top (r.recipe_empty ..).ge
    · rw [recipe_univ, recipe_univ]
      exact k.sends hw hw' le (ha.swarm h.pad.ge) (ha'.swarm h.pad.ge) f

end Cooked

end Radian

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
