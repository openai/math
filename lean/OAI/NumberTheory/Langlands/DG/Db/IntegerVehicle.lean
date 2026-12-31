module
public import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
public import OAI.NumberTheory.Langlands.CatExact

/-! Degree-preserving vehicles induced by exact maps on (measured) hearts. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Db
open CategoryTheory Functor

variable [Law] {A B C : Ac.{0}} [QLinear A] [QLinear B] [QLinear C]
  {D : DGCat.{0}} [Stable D]

theorem hom_ext {F G : Db A ⟶ D} (f : A ⥤ D.Obj)
    (n : ∀ X Y, D.NoNeg (f.obj X) (f.obj Y))
    (e : up A ⋙ F.h ≅ f) (d : up A ⋙ G.h ≅ f) : F = G := by
  rw [← DMap.mk_rep F, ← DMap.mk_rep G]
  refine DMap.mk_eq.mpr ?_
  obtain ⟨i, _⟩ := (Law.control A D).lift_iso (F := F.rep) (G := G.rep)
    (fun X Y ↦ (n X Y).of_iso (e.symm.app X) (d.symm.app Y)) (e ≪≫ d.symm)
  exact ⟨i⟩

theorem hom_ext_into {F G : Db A ⟶ D} {P : Cuts D.triCat} {p : ℝ} (f : AF A (P.heart p))
    (e : up A ⋙ F.h ≅ Cuts.into f) (d : up A ⋙ G.h ≅ Cuts.into f) : F = G :=
  hom_ext _ (fun X Y ↦ P.noNeg_heart (f X) (f Y)) e d


variable [Abel A] [Abel B] [Abel C]

section realize
variable {P : Cuts D.triCat} {p : ℝ} (f : AF A (P.heart p)) (h : f.Exact)

/-- Chosen setting of Db.realize. -/
def vehicleEnh : Enh (Db A) D := (realize h).choose

theorem vehicleEnh_up : up A ⋙ (vehicleEnh f h).h = Cuts.into f :=
  (realize h).choose_spec

/-- The unique enhanced realization class. -/
@[expose] def vehicle : Db A ⟶ D := DMap.mk (vehicleEnh f h)

def vehicleUp : up A ⋙ (vehicle f h).h ≅ Cuts.into f :=
  isoWhiskerLeft _ (DMap.hMk _) ≪≫ eqToIso (vehicleEnh_up f h)
theorem mk_vehicleEnh : DMap.mk (vehicleEnh f h) = vehicle f h := rfl
end realize


section drive
variable [Measured B] (f : AF A B) (h : f.Exact)

/-- Chosen realization for f, target measured heart. -/
abbrev driveEnh := vehicleEnh (f.seq (unit B)) (h.seq (unit_exact B))

theorem driveEnh_up : up A ⋙ (driveEnh f h).h = f.cat ⋙ up B :=
  vehicleEnh_up _ _

@[expose] def drive : Db A ⟶ Db B := DMap.mk (driveEnh f h)

def driveUp : up A ⋙ (drive f h).h ≅ f.cat ⋙ up B :=
  vehicleUp _ _

theorem eq_drive (F : Db A ⟶ Db B) (e : up A ⋙ F.h ≅ f.cat ⋙ up B) :
    F = drive f h :=
  hom_ext_into _ e (vehicleUp _ _)


theorem drive_vehicle {P : Cuts D.triCat} {p : ℝ} (g : AF B (P.heart p)) (k : g.Exact) :
    drive f h ≫ vehicle g k = vehicle (f.seq g) (h.seq k) := by
  refine hom_ext_into _ ?_ (vehicleUp _ _)
  exact isoWhiskerLeft _ (DMap.hComp ..) ≪≫
    (associator ..).symm ≪≫ isoWhiskerRight (driveUp f h) _ ≪≫
    associator .. ≪≫ isoWhiskerLeft _ (vehicleUp ..)

theorem drive_seq [Measured C] (g : AF B C) (k : g.Exact) :
    drive (f.seq g) (h.seq k) = drive f h ≫ drive g k :=
  (drive_vehicle f h _ (k.seq (unit_exact C))).symm

theorem drive_congr {g : AF A B} (k : g.Exact) (i : AI f g) :
    drive f h = drive g k :=
  eq_drive _ _ _ (driveUp .. ≪≫ isoWhiskerRight i.cat _)

theorem drive_id (l : (AF.id B).Exact) :
    drive (AF.id B) l = 𝟙 (Db B) :=
  (eq_drive _ _ _ (isoWhiskerLeft _ (DMap.hId ..) ≪≫ (up B).rightUnitor)).symm


theorem mk_driveEnh : DMap.mk (driveEnh f h) = drive f h := rfl

theorem drive_shows [Measured A] {r : ℝ} (s : f.Scales r) (r0 : 0 < r) :
    (drive f s.exact).Shows (price A) (price B) r := by
  refine shows_realize (integral B) ?_ r0 (vehicleEnh_up _ _)
  let := (integral B).iMeasured
  simpa only [mul_one] using s.seq (unit_scales B)
end drive
end OAI.NumberTheory.Langlands.DG.Db
