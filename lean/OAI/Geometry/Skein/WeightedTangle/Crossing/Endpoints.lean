import OAI.Geometry.ExoticSphere.Disk.BarrelCharts
import OAI.Geometry.Skein.WeightedTangle.Crossing.Model

/-!
Permutations encode the standard endpoint configurations and the resolutions of a crossing.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open ExoticSphere.Disk.Barrel

def permutation (t : Bool) (i : Fin 2) := if i = 0 then !t else t

private lemma permutation_surj (t) : Surjective (permutation t) := by
  cases t
  · rintro (_|_)
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  rintro (_|_)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

lemma permutation_footprint (t i) :
    footprint t (permutation t i) = pair (if i = 0 then -(1/8) else 1/8, 0) := by
  cases t <;> fin_cases i <;> rfl

private lemma yCoord_endpoints (t i) :
    SignedDisk.yc ((endpoints standardFraming t).pt (permutation t i)) = if i =
      0 then -(1/8) else 1/8 := by
  change ((endpoints standardFraming t).points _).y 0 = _
  rw [endpoints_y, permutation_footprint]
  rfl

def endConfig (t : Bool) : ExoticSphere.Disk.Barrel.Boundary where
  config := (endpoints standardFraming t).spots
  ord := {
    n := 2
    atIndex := (endpoints standardFraming t).pt ∘ permutation t
    hits := by
      rw [range_comp, (permutation_surj t).range_eq, image_univ]
      exact fun _ => (Set.finite_range _).mem_toFinset
    inc := by
      intro i j h
      rw [comp_apply, comp_apply, comp_apply, comp_apply, yCoord_endpoints, yCoord_endpoints]
      fin_cases i <;> fin_cases j <;> try exact (not_lt_of_ge (by decide) h).elim
      norm_num
    positiveFraming := by
      intro x h
      change 0 < SignedDisk.vertical 1 ∧ -(SignedDisk.vertical 0) = 0
      simp [SignedDisk.vertical]
  }
  level := by
    intro x h
    obtain ⟨i, rfl⟩ := (Set.finite_range _).mem_toFinset.mp h
    change ((endpoints standardFraming t).points i).y 1 = 0
    rw [endpoints_y]
    rfl

lemma endConfig_y (t) (i : Fin 2) :
    (endConfig t).y i = if i = 0 then -(1/8) else 1/8 := yCoord_endpoints t i

def standardEnds : Ends := ⟨endConfig false, endConfig true⟩

lemma standardEnds_sig : standardEnds.sig = boundary (endpoints standardFraming) := rfl

def resolution : Option Bool → DecoratedTangle standardEnds.sig
  | none => straight
  | some false => underlyingCrossing standardFraming minus minus_neg.ne
  | some true => underlyingCrossing standardFraming plus plus_pos.ne'

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
