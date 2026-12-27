module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aims
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weather
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Steady

/-! # Estimates for the recurrence -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4
open Rec Shore _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Paired

variable {R : P2.Realization} {X Y : ℤ → Shore R} {z a b : ℝ} {f : ∀ i, X i ⟶ Y i}

private lemma Chases.cost (h : Chases z a b f) :
    ChargedLo a (fun i => (fog R).map (f i).betti) := by
  exact charge_of_surf h.betti h.le

private lemma Chases.drift (h : Chases z a b f)
    {S : Finset Nat.Primes} (m : ∀ i, (f i).In S) : Drift intParam f :=
  ⟨h.cut,TidyLift.of_in S.finite_toSet m h.forward,_,h.cost⟩

private lemma drift_basic (p : ∀ i, (X i).QPilot) (h : Fair intParam p) (j : Tag) :
    Drift intParam ((Blocks.basic X).get j) := by
  have t := ((h.reindex _).mono (poly_tag j)).fleet
  cases j
  · exact .zero h.fleet t
  · exact .zero h.fleet t
  · exact .zero h.fleet t
  · exact .id h.fleet

public theorem Basin.chorus (B : Basin) (Y : Primary) : B.Chorus Y := by
  have h : PierHigh 0 jetty := raised.quality
  obtain ⟨S,x,y⟩ := (eventually_guarded.and (eventually_entry Y)).exists
  refine ⟨B.fair_lane Y,B.fair_pier Y,?_,⟨(B.fair_lane Y).fleet,fun j =>
    (B.delta_chases Y h j).cost.weaken (by norm_num)⟩,?_,?_,
    (B.readOld_chases Y h).drift (B.readOld_in x y),
    (B.readNew_chases Y h).drift (B.readNew_in x y)⟩
  · exact fun {s t} l => Along.of_dev (fun j => (B.delta_chases Y h j).reaches l)
      (by linarith [T₀_pos, le_max_left s jetty])
  · intro j
    refine (((B.delta_chases Y h j).drift (B.delta_in x y j)).add
      (drift_basic _ (B.fair_lane Y) j)).congr (fun i => ?_)
    rw [Basin.delta, Blocks.sub_get]
    exact sub_add_cancel ..

  · obtain ⟨z,g⟩ := (eventually_pierHigh (tier Y)).exists
    rintro (_|_)
    · exact (B.spotOld_chases Y g).drift (B.spotOld_in x y _)
    · exact (B.spotNew_chases Y g).drift (B.spotNew_in x y _)

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
