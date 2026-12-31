module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Kite
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Race
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
Absolute headroom for *all* the wider mixer palettes allowed for Windrose.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open Aero Windrose

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

lemma Sky.of_porch {v : Vista g K} {c : g.clock.Color}
    (h : porch v c) : Sky g v.clear.p c := by
  refine ⟨⟨(porch_fits h).range.regular, ?_⟩,(porch_fits h).rat⟩
  obtain ⟨p,k,x,hk,hx,i,rfl⟩ := h
  rw [Pole.atLag,Spark.atTurn_colors]
  rintro ⟨j | j, l⟩
  · exact (add_lt_add_left ((hx.short i).range.lt _) _).trans_le (hk.margin j)
  · exact isEmptyElim j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
