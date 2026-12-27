module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinLane

/-! # The singleton entering lane one -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Basin
open Rope P3.Stars

variable (B : Basin)

/-- Actual singleton on the first axis. -/
abbrev bow : B.Coast :=
  ⟨Aster.single (B.axis 0), (B.stars_valid _).mpr (by
    simpa only [Aster.single, Finset.coe_singleton, Set.singleton_subset_iff] using B.live 0)⟩

/-- First cell at tier zero (same axis). -/
abbrev bowCell : B.Coast :=
  B.land (P₀.cell 0 1 first)

lemma bowCell_face : B.bowCell.1.face = {B.axis 0} := by
  change (Relay.initial 1).map _ = _
  rw [show Relay.initial 1 = {0} by decide, Finset.map_singleton]
  rfl

lemma bowCell_center : B.bowCell.center = B.axis 0 := rfl

lemma bow_cell : B.bow ≤ B.bowCell :=
  Aster.le_root B.bowCell_face.ge rfl (fun _ h => False.elim (h.2 (Finset.mem_singleton.mp h.1)))

lemma cell_bow : B.bowCell ≤ B.bow :=
  Aster.le_root B.bowCell_face.le rfl (fun i h => False.elim (h.2 (Finset.mem_singleton.mp
    ((congrArg (i ∈ ·) B.bowCell_face).mp h.1))))

variable (Y : Primary)

def draw : B.buoy Y B.bow ⟶ B.hub D₀ Y 1 :=
  B.cArr Y B.bow_cell rfl ≫ B.give D₀ Y first

def loose : B.hub D₀ Y 1 ⟶ B.buoy Y B.bow :=
  B.take D₀ Y first ≫ B.cArr Y B.cell_bow rfl

lemma fits_draw : Calm.Fits (B.draw Y) 0 := by
  have t := (B.fits_cArr Y B.bow_cell rfl).comp (B.fits_give D₀ Y first)
  rwa [add_zero] at t

lemma fits_loose : Calm.Fits (B.loose Y) 0 := by
  have t := (B.take_free D₀ Y first).comp (B.fits_cArr Y B.cell_bow rfl)
  rwa [add_zero] at t

@[reassoc] lemma draw_loose : B.draw Y ≫ B.loose Y = 𝟙 _ := by
  rw [draw, loose, assoc, give_haul_one_assoc, B.cArr_cArr, B.cArr_id]

@[reassoc] lemma loose_draw : B.loose Y ≫ B.draw Y = 𝟙 _ := by
  rw [loose, draw, assoc, B.cArr_cArr_assoc, B.cArr_id, id_comp]
  exact B.haul_give_one D₀ Y first false

variable {Y} {Z : Primary}

@[reassoc] lemma draw_coeff (f : Y ⟶ Z) :
    B.draw Y ≫ B.hubCoeff D₀ f 1 = B.cCoeff f B.bow ≫ B.draw Z := by
  rw [draw, draw, assoc, give_coeff, ←assoc, ← assoc _ _ (B.give D₀ Z first)]
  rw [← B.cArr_coeff]; rfl

@[reassoc] lemma loose_coeff (f : Y ⟶ Z) :
    B.loose Y ≫ B.cCoeff f B.bow = B.hubCoeff D₀ f 1 ≫ B.loose Z := by
  rw [← comp_id (B.cCoeff f _), ← B.draw_loose Z, ← B.draw_coeff_assoc, loose_draw_assoc]

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
