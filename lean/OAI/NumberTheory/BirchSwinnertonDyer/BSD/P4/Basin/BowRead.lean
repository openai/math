module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RowsRow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

namespace Basin
open Shore P3.Raw Rec Filter Topology P3.Vol

attribute [local instance_reducible] Rect.Lens.nominal P2.Box.base

open Category Preadditive Limits

variable (B : Basin) (Y : Primary)
variable (s : Bead.Spec)

abbrev pearl : Bead B.toContext :=
  ⟨s, B.axis 0, B.park_axes (B.axis_park _)⟩

lemma pearl_fresh : (B.pearl s).x.val ∉ B.pool.active :=
  fun e => Set.disjoint_left.mp B.pool_free e (B.axis_park 0)

/-- Reading on singleton Betti, in the lane-one gauge. -/
def string :
    (B.buoy Y B.bow).skyB ⟶ (low B.R).obj ((B.lanePilot Y 1).chart.K s.lt.le) :=
  (cirrus B.R).map (B.draw Y).carry.betti ≫
    (B.lanePilot Y 1).chart.row s.lt.le

/-- The same, in nominal step coordinates. -/
def notch : (B.buoy Y B.bow).skyB ⟶ (B.pearl s).deck Y :=
  B.string Y s ≫ (low B.R).map (B.nock Y (I := (B.pearl s).slab) s.lt.le).inv

lemma notch_nock :
    B.notch Y s ≫ (low B.R).map (B.nock Y (I := (B.pearl s).slab) s.lt.le).hom =
      B.string Y s := by
  rw [notch, assoc, ← Functor.map_comp, Iso.inv_hom_id, (low B.R).map_id, comp_id]

lemma opn_string (d : (B.lanePilot Y 1).chart.Azure) {c a}
    (p : ((B.buoy Y B.bow).X c).High a) :
    (B.buoy Y B.bow).opn p ≫ B.string Y s =
      (low B.R).map ((Raw.baseChange B.R.W.aqΛ).map
        (B.canopy.see Y B.bow.val (B.pearl s).slab c p) ≫
          (B.nock Y (I := (B.pearl s).slab) s.lt.le).hom) := by
  rw [string, (B.legal_draw Y).opn_row d, Chart.look, ← Functor.map_comp, nock_hom]
  exact congrArg (low B.R).map
    (B.canopy.see_gauge_assoc Y B.bow_here (B.pearl s).slab s.lt.le c p _).symm

lemma notch_records (d : (B.lanePilot Y 1).chart.Azure) :
    (B.pearl s).Records Y (B.notch Y s) := by
  intro c _ p
  change (((B.buoy Y B.bow).opn p.high) ≫ B.notch Y s) () () = _
  rw [notch, ← assoc, opn_string _ _ _ d]
  erw [← Functor.map_comp, assoc,
    Iso.hom_inv_id, comp_id]
  rfl

variable {Y} (m : Marking Y)

-- Banach realization.
abbrev harp := WX.Radio.ear B.toContext

lemma low_core {X Z : Cloud R} {T : Raw R.W.Λ}
    (f : X ⟶ (low R).obj T) (g : (low R).obj T ⟶ Z) (z x) :
    (f ≫ g) z x = (f () x) ≫ (g z ()) :=
  MixedCat.comp_core_apply (A := (realΛ R).obj T) f g z x

/-- Arch column on inclusion into extension Lie. -/
abbrev harpCol :=
  B.harp.map (B.pool.wickCol m) ≫ B.harp.map (B.pool.mapJ m.ι).real

abbrev bowInk :=
  (cirrus B.R).map (m.inkB (Sheet.base _) (B.rock_valid B.bow))

variable (d : (B.lanePilot m.E 1).chart.Azure)
include d

lemma ink_notch :
    (B.bowInk m ≫ B.notch m.E s) () () =
      B.harpCol m ≫ B.harp.map (B.lightUp m.E (B.pearl s).slab).toReal := by
  erw [harpCol, assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact (B.pearl s).mark Y m (B.notch_records m.E s d) B.pool (B.pearl_fresh s)

lemma ink_string :
    (B.bowInk m ≫ B.string m.E s) () () =
      B.harpCol m ≫
        ((low B.R).map (B.kindle m.E (I := (B.pearl s).slab) s.lt.le)) () () := by
  rw [kindle, Functor.map_comp, low_core]
  erw [← B.notch_nock, ← assoc, low_core, B.ink_notch s m d,
    assoc]

lemma ink_lane :
    (B.bowInk m ≫ (cirrus B.R).map (B.draw m.E).carry.betti ≫
      (B.lanePilot m.E 1).chart.row iris_lt.le ≫ (low B.R).map (B.snuff m.E)) () () =
    B.harpCol m := by
  let spec : Bead.Spec := ⟨iris.lo, iris.hi, iris_lt, le_rfl⟩
  erw [← assoc _ _ ((low B.R).map _), ← assoc,
    low_core, B.ink_string spec m d, assoc, ← low_core, ← Functor.map_comp,
    kindle_snuff, (low B.R).map_id, MatSystem.mat_id, Mat.id_self, comp_id]

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
