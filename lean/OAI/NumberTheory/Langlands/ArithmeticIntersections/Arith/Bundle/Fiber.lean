module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Generic fiber on subobjects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B : R.Bundle)

theorem monotone_fiber : Monotone A.fiber :=
  fun _ _ h => sup_eq_right.mp (by rw [← fiber_sup, sup_eq_right.mpr h])

theorem fiber_push (f : Mor A.obj B.obj) (U : Sb A.obj) :
    B.fiber (f.push U) = (A.map B f).push (A.fiber U) := by
  rw [fiber, fiber, R.exact.sub_push, ← Mor.seq_push, ← Mor.seq_push, iso_seq_map]

theorem fiber_pull (f : Mor A.obj B.obj) (V : Sb B.obj) :
    A.fiber (f.pull V) = (A.map B f).pull (B.fiber V) := by
  rw [fiber, fiber, R.exact.sub_pull, A.iso.push_eq_pull, B.iso.push_eq_pull,
    ← Mor.seq_pull, ← Mor.seq_pull, map]
  simp

theorem fiber_range (f : Mor A.obj B.obj) :
    B.fiber f.range = (A.map B f).range := by
  simpa using A.fiber_push B f ⊤

theorem fiber_ker (f : Mor A.obj B.obj) :
    A.fiber f.ker = (A.map B f).ker := by
  simpa using A.fiber_pull B f ⊥

@[simp] theorem monic_map_iff (f : Mor A.obj B.obj) : (A.map B f).Monic ↔ f.Monic := by
  rw [Mor.monic_iff_ker, ← fiber_ker, fiber_eq_bot, ← Mor.monic_iff_ker]

theorem epic_map {f : Mor A.obj B.obj} (h : f.Epic) : (A.map B f).Epic := by
  rw [Mor.epic_iff_range, ← fiber_range, h.range, fiber_top]

theorem map_reframe_left {P : R.G} (e : IsoA A.gen P) (f : Mor A.obj B.obj) :
    (A.reframe e).map B f = e.inv ≫ₐ A.map B f := by
  simp [map, reframe]

theorem map_reframe_right {P : R.G} (e : IsoA B.gen P) (f : Mor A.obj B.obj) :
    A.map (B.reframe e) f = A.map B f ≫ₐ e.hom := by
  simp [map, reframe]

variable (U : Sb A.obj) {P : R.G}

/-- Bundle of a subobject; specify the generic inclusion. -/
@[instance_reducible]
def sub (i : Mor P A.gen) (hi : i.Monic) (hr : A.fiber U = i.range) : R.Bundle :=
  (of U.obj).reframe
    ((((of U.obj).monic_map_iff A U.incl).mpr U.incl_monic).iso hi
      (by rw [← fiber_range, Sb.range_incl, hr]))

@[simp] theorem sub_map (i : Mor P A.gen) (hi : i.Monic) (hr : A.fiber U = i.range) :
    (A.sub U i hi hr).map A U.incl = i :=
  (map_reframe_left ..).trans (Mor.Monic.iso_inv ..)

/-- Bundle of a torsionfree quotient; specify the generic projection. -/
@[instance_reducible]
def quotient (_h : IsBundle U.quot) (p : Mor A.gen P) (hp : p.Epic)
    (hk : A.fiber U = p.ker) : R.Bundle := by
  exact (of U.quot).reframe ((A.epic_map (of U.quot) U.proj_epic).iso hp
    (by rw [← fiber_ker, Sb.ker_proj, hk]))

@[simp] theorem quotient_map (h : IsBundle U.quot) (p : Mor A.gen P) (hp : p.Epic)
    (hk : A.fiber U = p.ker) :
    A.map (A.quotient U h p hp hk) U.proj = p :=
  (map_reframe_right ..).trans (Mor.Epic.iso_hom ..)

theorem rank_eq_rk : A.rank = R.rk A.obj := (R.rank_iso A.iso).symm

theorem rank_fiber : R.rank (A.fiber U).obj = R.rk U.obj :=
  (A.sub U _ (A.fiber U).incl_monic (A.fiber U).range_incl.symm).rank_eq_rk

theorem fiber_top_iff_rk :
    A.fiber U = ⊤ ↔ R.rk U.obj = R.rk A.obj := by
  rw [← rank_fiber, ← rank_eq_rk]
  change _ ↔ (len R.G).sb (A.fiber U) = len R.G A.gen
  rw [← (len R.G).sb_top A.gen]
  exact ⟨fun h => congrArg _ h, (len_faithful R.G).sb_eq le_top⟩

theorem fiber_eq_top : A.fiber U = ⊤ ↔ IsTorsion U.quot := by
  rw [fiber_top_iff_rk, ← R.rk_eq_zero, R.rk_exact U.short]
  exact (eq_comm.trans add_eq_left)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
