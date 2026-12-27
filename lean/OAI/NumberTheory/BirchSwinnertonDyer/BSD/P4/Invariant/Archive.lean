module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkArchive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake

/-!
# The lifted analytic archive

Forgetting the flags recovers the original recurrence (`archive_U`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

open Rope P3.Paired FlagBan

variable {B : Basin} (d : Datum B)

/-- Flagged slot prescription. -/
abbrev slot (X : L B.R) : PropCat (FlagBan ℝ B.R.P.up) where
  out := X.seq.map d.raw

abbrev slotPM (X : L B.R) := (PMCat.static _).obj (slot d X)

theorem Ink.pres {X Y : L B.R} {f} (h : Ink B.toContext X Y f) :
    PropPres (slot d X) (slot d Y) f :=
  fun i j => d.raw_pres_of_corner_mem (h i j)

theorem PMInk.pres {X Y : L B.R} {f} (h : PMInk B.toContext X Y f) :
    PMPres (slotPM d X) (slotPM d Y) f :=
  fun i j n => (h n).pres d i j

namespace InkPM

/-- Lift the supported matrices to flags. -/
@[instance_reducible]
def flags : InkPM B.toContext ⥤ PMCat (FlagBan ℝ B.R.P.up) where
  obj X := slotPM d X.raw
  map f := ((ink f).pres d).lift
  map_id _ := (pmU ℝ _).map_injective (by rw [CategoryTheory.Functor.map_id]; rfl)
  map_comp _ _ := (pmU ℝ _).map_injective (by rw [Functor.map_comp]; rfl)

instance : (flags d).Additive where
  map_add := (pmU ℝ _).map_injective (by rw [(pmU ℝ _).map_add]; rfl)

theorem flags_U : flags d ⋙ pmU ℝ _ = ambient _ := by rfl

theorem flags_trivial :
    flags (Datum.trivial B) = ambient _ ⋙ pmTriv ℝ _ :=
  functor_ext (pmU ℝ _) (fun _ => by rfl) (by rfl)

end InkPM

theorem regroup {A C D E : Type*} [Category* A] [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    (X : A ⥤ Pair C ℤ) (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    (H : C ⥤ E) [H.Additive] (h : F ⋙ G = H) :
    (X ⋙ Pair.mapFunctor ℤ F) ⋙ Pair.mapFunctor ℤ G = X ⋙ Pair.mapFunctor ℤ H := by
  subst H; rfl

/-!
## The flag archive
-/

variable (F : Fleet B) (U : Entries F.S)

abbrev sys := (InkPM.sys F U).map (InkPM.flags d)

abbrev lines := (InkPM.lines F U).map (InkPM.flags d)

abbrev coeff {U V : Entries F.S} (f : U ⟶ V) : sys d F U ⟶ sys d F V :=
  (InkPM.coeff F f).map _

/-- The recurrence archive on flags. -/
abbrev archive := InkPM.archive F ⋙ Pair.mapFunctor ℤ (InkPM.flags d)

theorem archive_U : archive d F ⋙ Pair.mapFunctor ℤ (pmU ℝ _) = F.archive :=
  (regroup _ _ _ _ (InkPM.flags_U d)).trans (InkPM.archive_ambient F)

theorem archive_trivial :
    archive (Datum.trivial B) F = F.archive ⋙ Pair.mapFunctor ℤ (pmTriv ℝ _) :=
  (regroup (InkPM.archive F) _ _ _ InkPM.flags_trivial.symm).symm.trans
    (congrArg (· ⋙ Pair.mapFunctor ℤ (pmTriv ℝ _)) (InkPM.archive_ambient F))

theorem laws : (sys d F U).Laws := (InkPM.laws F U).map _

theorem split : (sys d F U).Split := (InkPM.split F U).map _

theorem realizes : (program F.P).Realizes ((archive d F).obj U) (lines d F U) :=
  (InkPM.realizes F U).map _

theorem inter {U V : Entries F.S} (f : U ⟶ V) :
    (lines d F U).Inter (lines d F V) (coeff d F f) ((archive d F).map f).f :=
  (InkPM.inter F f).after _

theorem splits : OpenPort.Splits (archive d F) := (InkPM.splits F).map _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
