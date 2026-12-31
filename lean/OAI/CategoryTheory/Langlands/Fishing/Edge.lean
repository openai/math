module

public import OAI.CategoryTheory.Langlands.Fishing.Bare
public import OAI.NumberTheory.Langlands.CocycleBasic
public import OAI.NumberTheory.Langlands.Meter.MulBasic
public import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Beaconing edge events
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {e : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X e)

variable {U V : Set G}

abbrev test (h : S.IsCocycle X e) (hU : MeasurableSet U) : Buoy S X where
  Y := X
  pos := h.pos
  p := e.cell U
  q := e.cell Uᶜ
  compl := e.cell_isCompl hU

include h in
theorem triangle : (e.cyl12 X).HasMul (e.lcyl X) (e.cyl13 X) := h.triangle

theorem test_reads (hU : MeasurableSet U) (V : Set G) :
    (test h hU).Reads ⟨X, h.pos, e.cell V⟩ := by
  apply (Buoy.reads_left ..).mpr
  exact ((triangle h).left.commute.splits_cell V).binary hU

variable [S.Attained]

def lamp (hU : MeasurableSet U) : (test h hU).Beacon :=
  (Buoy.beacon ⟨test_reads h hU _, test_reads h hU _⟩).some

theorem signal_left (hU : MeasurableSet U) :
    ((lamp h hU).signal.cyl X).Commute e := by
  intro V _
  apply splits_bool
  rw [cyl, cell_push, cell_push, Buoy.Beacon.cell_true, Buoy.Beacon.cell_false]
  exact (lamp h hU).reads _ (test_reads h hU V)


theorem signal_commute (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (lamp h hU).signal.Commute (lamp h hV).signal := by
  intro B _
  apply splits_bool
  rw [Buoy.Beacon.cell_true, Buoy.Beacon.cell_false]
  apply (lamp h hU).reads_bare
  exact ((signal_left h hV).symm.splits_cell B).binary hU

end OAI.CategoryTheory.Langlands.Fishing
