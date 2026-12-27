module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Toll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Events
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

/-!
# Reduction depth schedules for the two types of events
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 P2.H

namespace Drum

universe u

variable {k : Knob} {s : Stage k} {K K' : Level} {p : Nat.Primes}
variable (d : Drum s p K') (A : Arith.{u}) [Shifts A]

abbrev depth (i : d.Point) : Depth A := A.shiftAt K' i.1.1 (d.len i)

lemma cost_depth (i : d.Point) : (d.depth A i).cost = i.1.mass * d.len i := by
  rw [Shift.cost_apply _ (d.len_pos i).le, Arith.weight_shiftAt]

lemma cost_pos (i : d.Point) : 0 < (d.depth A i).cost := by
  rw [cost_depth]
  exact mul_pos i.1.mass_pos (d.len_pos i)

lemma depth_coprm : Pairwise (fun i j => (d.depth A i).Coprm (d.depth A j)) :=
  fun _ _ h => A.shiftAt_coprm _ (fun e => h (Subtype.ext (Subtype.ext e))) _ _

lemma depth_le (i : d.Point) :
    d.depth A i ≤ A.shiftAt K' i.1.1 s.P :=
  Shift.monotone _ (d.len_le i)

lemma depth_le_down (i : d.Point) (h : K ≤ K') :
    d.depth A i ≤ A.shiftAt K (i.1.down h).1 s.P :=
  (d.depth_le A i).trans (A.shiftAt_le h i.1.1 s.P)

lemma depth_le_shiftP (i : d.Point) :
    d.depth A i ≤ A.shiftP p s.P := by
  refine (d.depth_le A i).trans ?_
  conv_rhs => rw [Arith.shiftP, ← i.1.2]
  exact A.shiftAt_le_shiftBase ..

lemma depth_coprm_shiftP (i : d.Point) {q : Nat.Primes} (h : p ≠ q) (t : ℝ) :
    (d.depth A i).Coprm (A.shiftP q t) :=
  (A.shiftP_coprm h _ t).of_le_left (d.depth_le_shiftP A i)

lemma sum_side (b : Bool) : ∑ i with d.bit i = b, (d.depth A i).cost = s.θ := by
  simp_rw [cost_depth, sum_len]

def events : Terminal.Events A d.Point where
  side := d.bit
  depth := d.depth A
  θ := s.θ
  θ_pos := s.θ_pos
  coprm := d.depth_coprm A
  sum_side := d.sum_side A

lemma depth_events : (d.events A).depth = d.depth A := rfl
lemma side_events : (d.events A).side = d.bit := rfl
lemma θ_events : (d.events A).θ = s.θ := rfl
lemma sum_cost : ∑ i : d.Point, (d.depth A i).cost = 2 * s.θ :=
  (d.events A).sum_cost

end Drum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
