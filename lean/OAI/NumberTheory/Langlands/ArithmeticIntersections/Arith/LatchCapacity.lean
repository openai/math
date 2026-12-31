module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Latch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.OwesBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.KoszulTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Capacity estimate for a three-way constraint
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) {A B C X Y : R.C}

theorem deltaLatch_eq [IsBundle C]
    (c : Mor A C) (d : Mor B C) {S : Sb X} (g : Mor S.obj Y) :
    deltaLatch c d S (S.incl.push g.ker) =
      (bip.map (A ◁ₐ S.incl) (B ◁ₐ S.incl)).push
        ((bip.map (A ◁ₐ g) (B ◁ₐ g)).pull (deltaPair c d Y).ker) := by
  have hc : (C ◁ₐ S.incl).pull ((tLeft C).sub (S.incl.push g.ker)) = (C ◁ₐ g).ker :=
    calc
      _ = (tLeft C).sub (S.incl.pull (S.incl.push g.ker)) :=
        ((R.exact_left C).sub_pull ..).symm
      _ = _ := by
        rw [S.incl_monic.pull_push]
        exact (R.exact_left C).sub_ker _
  unfold deltaLatch
  change latch _ (A ◁ₐ S.incl).range (B ◁ₐ S.incl).range _ = _
  rw [latch_range (deltaPair_natural c d S.incl), hc,
    ← Mor.ker_seq, ← deltaPair_natural, Mor.ker_seq]

variable [R.Coherent] (w : ℝ)

theorem capacity_prod (S : Sb X) (T : Sb Y) :
    R.capacity w (S.prod T).obj = R.capacity w S.obj + R.capacity w T.obj := by
  simpa [bip.range_map] using
    R.capacity_range_of_monic w (bip.monic_map S.incl_monic T.incl_monic)

variable [IsBundle A]

theorem capacity_ker_wl {S : Sb X} (g : Mor S.obj Y) :
    R.capacity w (A ◁ₐ g).ker.obj = R.capacity w (A ⊗ₒ (S.incl.push g.ker).obj) := by
  rw [← R.capacity_tLeft, (R.exact_left A).sub_push,
    R.capacity_push_of_monic _ ((R.exact_left A).map_monic S.incl_monic),
    (R.exact_left A).sub_ker]
  rfl

theorem capacity_deltaLatch_le [IsBundle B] [IsBundle C]
    {c : Mor A C} {d : Mor B C} {O : R.C} {a : Mor O A} {b : Mor O B}
    (h : ShortExactA (bip.lift a b) (bip.desc c (-d)))
    {S T : Sb X} {g : Mor S.obj Y} (hg : S.incl.push g.ker = T) :
    R.capacity w (deltaLatch c d S T).obj ≤
      R.capacity w (O ⊗ₒ Y) + (R.capacity w (A ⊗ₒ T.obj) + R.capacity w (B ⊗ₒ T.obj)) := by
  have m : (bip.map (A ◁ₐ S.incl) (B ◁ₐ S.incl)).Monic :=
    bip.monic_map ((R.exact_left A).map_monic S.incl_monic)
      ((R.exact_left B).map_monic S.incl_monic)
  rw [← hg, R.deltaLatch_eq, R.capacity_push_of_monic _ m]
  refine (R.capacity_pull_le ..).trans_eq ?_
  rw [bip.ker_map, R.capacity_prod, R.capacity_ker_wl, R.capacity_ker_wl]
  have s := koszul_wr h Y
  rw [deltaPair, ← s.exact.range, R.capacity_range_of_monic _ s.monic]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
