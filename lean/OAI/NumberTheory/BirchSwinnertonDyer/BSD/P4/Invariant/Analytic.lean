module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Stars
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Circuit


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Limits Depth P3.Vol P3.Paired P3.Stars OpenPort SharedCat
open FlagBan ObjectProperty

abbrev pairAdd {A C D : Type*} [Category* A] [Category* C] [Category* D]
    [Preadditive A] [Preadditive C] [Preadditive D]
    (F : A ⥤+ Pair C ℤ) (J : C ⥤ D) [J.Additive] :
    A ⥤+ Pair D ℤ :=
  ⟨F.obj ⋙ Pair.mapFunctor ℤ J, inferInstanceAs (F.obj ⋙ Pair.mapFunctor ℤ J).Additive⟩

attribute [local irreducible] FlagBan.instPreadditive

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)

/-- Complex analytic recurrence on flags. -/
noncomputable def analyticLiftAdd (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S) :
    Entries S ⥤+ Pair (EntCat (FlagBan ℂ B.R.P.up)) ℤ := by
  exact record d (shortFleet B S hs)

/-- Stars on real flags. -/
noncomputable def starsLift (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S) :
    Subtype (B.stars.Short (1/2)) ⥤ EntCat (FlagBan ℝ B.R.P.up) := by
  exact array d S hs U

abbrev analyticLift := (analyticLiftAdd d S hs).obj
abbrev analyticYAdd := pairAdd (analyticLiftAdd d S hs) (entQ ℂ _)
abbrev analyticY := (analyticYAdd d S hs).obj
abbrev starsY (U) := starsLift d S hs U ⋙ entQ ℝ _

theorem analyticLift_U :
    pairAdd (analyticLiftAdd d S hs) (entU ℂ _) = analyticAdd B S hs := by
  rw [analyticAdd_eq]; exact FullSubcategory.ext (record_U d (shortFleet B S hs))

theorem analyticLift_splits : Splits (analyticLift d S hs) := by
  exact record_splits d (shortFleet B S hs)

theorem analyticY_trivial (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    analyticYAdd (Datum.trivial B) S hs = analyticAdd B S hs := by
  rw [analyticAdd_eq]; exact FullSubcategory.ext (record_trivial (shortFleet B S hs))

theorem analyticY_ready : Ready (analyticY d S hs) := by
  exact record_ready d (shortFleet B S hs)

variable (U : Entries S)

theorem starsLift_U : starsLift d S hs U ⋙ entU ℝ _ = stars B S hs U := by
  exact array_U d S hs U

theorem starsY_trivial (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S) :
    starsY (Datum.trivial B) S hs U = stars B S hs U := by
  exact array_trivial S hs U

variable {C : Type*} [Category* C]

theorem starsLift_subdivision [Preadditive C]
    (H : EntCat (FlagBan ℝ B.R.P.up) ⥤ C) [H.Additive] :
    Subdivision (starsLift d S hs U ⋙ H) := by
  exact array_subdivision d S hs U H

theorem starsY_subdivision [Preadditive C]
    (H : EntCat (Ban ℝ B.R.P.up) ⥤ C) [H.Additive] :
    Subdivision (starsY d S hs U ⋙ H) :=
  starsLift_subdivision d S hs U (entQ ℝ _ ⋙ H)

variable [Abelian C] [HasLimitsOfSize.{0,0} C]

theorem starsLift_compare
    (H : EntCat (FlagBan ℂ B.R.P.up) ⥤ C) [H.Additive]
    (F : FaceLimit
      ((starsRoute B).stars ⋙ starsLift d S hs U ⋙ entComplexify _ ⋙ H))
    (n : ℤ) :
    Nonempty (((cube ℕ).cochain F.diagram).homology n ≅
      (coho H n).obj ((analyticLift d S hs).obj U)) := by
  exact array_compare d S hs U H F n

theorem starsY_compare
    (H : EntCat (Ban ℂ B.R.P.up) ⥤ C) [H.Additive]
    (F : FaceLimit
      ((starsRoute B).stars ⋙ starsY d S hs U ⋙ EntCat.complexify _ ⋙ H))
    (n : ℤ) :
    Nonempty (((cube ℕ).cochain F.diagram).homology n ≅
      (coho H n).obj ((analyticY d S hs).obj U)) :=
  starsLift_compare d S hs U (entQ ℂ _ ⋙ H) F n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
