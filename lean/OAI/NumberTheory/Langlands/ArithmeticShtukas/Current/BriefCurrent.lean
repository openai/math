module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Briefing
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Ratio through a mission with known current

The year-to-year limiting displacement gives the corresponding
limiting ratio of width prices within any finite palette, the
same for every name.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply

variable {L : Type} [Fintype L] {c : ClockData L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {b : U.Branch V} {F : Face} {s : I → Schedule c} {t : J → Schedule c} {d : L → ℝ}

lemma Current.briefing (h : Current b F s t d) :
    Schedule.Briefing s b t F (c.vol d) := by
  obtain ⟨k, hk, hl⟩ := h
  refine ⟨c.vol_pos _, _, (c.continuous_vol.tendsto _).comp hk, ?_⟩
  refine (eventually_all_finite F.finite_toSet).mpr fun a ha => ?_
  filter_upwards [hl a ha] with i hi
  exact Schedule.ratio_compare_lim (s := fun _ => s i) (t := t)
    (b := { (default : Badge) with col := a }) hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas
