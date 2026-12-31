module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Crop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorResMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek

/-!
# Crop at sector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate
open Arith First
open scoped Ac

variable {R : Arith} [HaveSys] [R.Complete] [R.GroupingKit] [SystemGrouping R]
  {u v : R.Place} {A B : Row R.B}

theorem restrict_pull (h : v.SectorOf u) {i : Mor A.bdl.obj B.bdl.obj}
    (hi : i.SatMono) (x : u.system B) :
    u.res v (u.pull hi x) = v.pull hi (u.res v x) := by
  refine (u.denseRange_pt B).induction_on x ?_ ?_
  · exact isClosed_eq (h.continuous_res.comp (u.continuous_pull hi))
      ((v.continuous_pull hi).comp h.continuous_res)
  · intro y
    obtain ⟨a,b,hy⟩ := y.exists_between
    rw [← hy.grow_peek, u.pull_grow, h.res_pt, h.res_pt, h.system.resLat_grow,
      h.system.resLat_grow, v.pull_grow, h.partOut_push, h.partOut_push,
      ← Mor.seq_pull, ← Mor.seq_pull, u.partIn_natural]

theorem restrict_cap (h : v.SectorOf u) (c : Crop A) (x : u.system A) (b : ℝ) :
    u.res v (c.cap u x b) = c.cap v (u.res v x) b := by
  unfold Crop.cap Crop.localize
  rw [h.system.res_inf, h.system.res_shift, h.system.res_mul, restrict_pull h,
    h.system.res_zero, h.system.res_zero]

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
