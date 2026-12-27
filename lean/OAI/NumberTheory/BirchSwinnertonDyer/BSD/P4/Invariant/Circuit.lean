module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Archive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.CompareProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.Licence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Rank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Limits P3.Vol P3.Paired Depth OpenPort

open FlagBan

variable {P : Probe} [P.Saturated]

theorem ticks_Q {I : Type} {u v a b : I → ℝ} {X Y : I → PMCat (FlagBan ℝ P)}
    (f : ∀ i, X i ⟶ Y i)
    (h : Ticks u v a b (fun i => ((pmU ℝ P).map (f i)).mat)) :
    Ticks u v a b (fun i => ((pmQ ℝ P).map (f i)).mat) := by
  have h' : Ticks u v a b (fun i => (f i).mat) := (pmU_reflects ℝ P).dRuns h
  exact h'.map (Q_preserves ℝ P).pmoment

theorem slender_Q {I : Type*} {v n : I → ℝ} (X : I → DSeq (FlagBan ℝ P))
    (h : Slender Ban.rank v n (fun i => (X i).map (U ℝ P).obj)) :
    Slender Ban.rank v n (fun i => (X i).map (Q ℝ P).obj) :=
  have h' : Slender (Ban.rank ∘ (U ℝ P).obj) v n X := h
  h'.map _ (fun _ _ => Y_rank_le _)

private theorem get_sub_map {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (X : Pair C ℤ) (F : C ⥤ D) [F.Additive]
    (t : Tag) (n) :
    F.map ((X.blocks - Blocks.basic _).get t n) =
      ((X.map F).blocks - Blocks.basic _).get t n := by
  rw [← Blocks.map_get,Blocks.map_sub,Blocks.map_basic]
  rfl

theorem beacon_Q {S : Set Nat.Primes} {A : Entries S ⥤ Pair (PMCat (FlagBan ℝ P)) ℤ}
    (h : Beacon (A ⋙ Pair.mapFunctor ℤ (pmU ℝ P))) (s : Splits A) :
    Beacon (A ⋙ Pair.mapFunctor ℤ (pmQ ℝ P)) where
  zero X n hn := by
    refine (pmQ ℝ P).map_isZero (X := (A.obj X).R n) ?_
    rw [IsZero.iff_id_eq_zero]
    apply (pmU ℝ P).map_injective
    rw [Functor.map_zero,CategoryTheory.Functor.map_id]
    exact (h.zero X n hn).eq_of_src _ _
  splits := s.map _
  nonneg X n := h.nonneg X n
  slender X := slender_Q (fun n => ((A.obj X).R n).seq.base) (h.slender X)
  ticks X := by
    obtain ⟨D,hD⟩ := h.ticks X
    refine ⟨D,fun t => ?_⟩
    refine (ticks_Q (fun n => ((A.obj X).blocks - Blocks.basic _).get t n)
      ((hD t).congr fun n => congrArg MatSystem.Hom.mat
        (get_sub_map _ (pmU ℝ P) t n).symm)).congr fun n =>
      congrArg MatSystem.Hom.mat (get_sub_map _ (pmQ ℝ P) t n)
  ticks_map f := ticks_Q (A.map f).f (h.ticks_map f)

/-!
## Complexification and subquotient
-/

attribute [local irreducible] FlagBan.instPreadditive

abbrev lamp (P : Probe) [P.Saturated] : PMCat (FlagBan ℝ P) ⥤ EntCat (FlagBan ℂ P) :=
  PMCat.entire _ ⋙ entComplexify P

section
variable {S : Set Nat.Primes} (A : Entries S ⥤ Pair (PMCat (FlagBan ℝ P)) ℤ)

theorem lamp_U :
    (A ⋙ Pair.mapFunctor ℤ (lamp _)) ⋙ Pair.mapFunctor ℤ (entU ℂ _) =
    shine (A ⋙ Pair.mapFunctor ℤ (pmU ℝ _)) := by rfl

theorem lamp_Q :
    (A ⋙ Pair.mapFunctor ℤ (lamp _)) ⋙ Pair.mapFunctor ℤ (entQ ℂ _) =
    shine (A ⋙ Pair.mapFunctor ℤ (pmQ ℝ _)) := by rfl

theorem lamp_triv (A : Entries S ⥤ Pair (PMCat (Ban ℝ P)) ℤ) :
    ((A ⋙ Pair.mapFunctor ℤ (pmTriv ℝ _)) ⋙ Pair.mapFunctor ℤ (lamp _)) ⋙
      Pair.mapFunctor ℤ (entQ ℂ _) = shine A := by rfl

end

variable {B : Basin} (d : Datum B) (F : Fleet B)

/-- Bundled additive complex archive on flags. -/
abbrev record : Entries F.S ⥤+ Pair (EntCat (FlagBan ℂ B.R.P.up)) ℤ :=
  ⟨archive d F ⋙ Pair.mapFunctor ℤ (lamp _),
    inferInstanceAs (archive d F ⋙ Pair.mapFunctor ℤ (lamp _)).Additive⟩

theorem record_U : (record d F).obj ⋙ Pair.mapFunctor ℤ (entU ℂ _) = F.register.obj :=
  (lamp_U (archive d F)).trans (congrArg shine (archive_U d F))

theorem record_splits : Splits (record d F).obj :=
  (splits d F).map _

theorem record_trivial :
    (record (Datum.trivial B) F).obj ⋙ Pair.mapFunctor ℤ (entQ ℂ _) = F.register.obj := by
  change ((archive _ F ⋙ _) ⋙ _) = _
  rw [archive_trivial]
  exact lamp_triv F.archive

theorem beacon : Beacon (archive d F ⋙ Pair.mapFunctor ℤ (pmQ ℝ _)) :=
  beacon_Q (by rw [archive_U]; exact F.beacon) (splits d F)

theorem record_ready : Ready ((record d F).obj ⋙ Pair.mapFunctor ℤ (entQ ℂ _)) := by
  change Ready ((archive d F ⋙ _) ⋙ _)
  rw [lamp_Q]
  exact (beacon d F).ready

/-- Star implementation. -/
abbrev array (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S) :
    Subtype (B.stars.Short (1/2)) ⥤ EntCat (FlagBan ℝ B.R.P.up) :=
  (InkPM.slice_laws (inlet B S hs) U).system ⋙ InkPM.flags d ⋙ PMCat.entire _

section
variable (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S)

theorem array_U : array d S hs U ⋙ entU ℝ _ = stars B S hs U := by
  rw [stars_eq]; rfl

theorem array_trivial : array (Datum.trivial B) S hs U ⋙ entQ ℝ _ = stars B S hs U :=
  have e : array (Datum.trivial B) S hs U = stars B S hs U ⋙ entTriv ℝ _ :=
    functor_ext (entU ℝ _) (fun _ => by rw [stars_eq]; rfl) (array_U _ _ _ _)
  congrArg (· ⋙ entQ ℝ _) e

theorem array_subdivision {C : Type*} [Category* C] [Preadditive C]
    (H : EntCat (FlagBan ℝ B.R.P.up) ⥤ C) [H.Additive] :
    P3.Stars.Subdivision (array d S hs U ⋙ H) :=
  ((InkPM.slice_laws (inlet B S hs) U).map (InkPM.flags d ⋙ PMCat.entire _ ⋙ H)).subdivision

end

/-!
## Comparisons via formal faces

All fleets restrict to the common small span; also through
any further additive functors.
-/

open Rope P3.Stars SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
namespace InkPM

variable (J : InkPM B.toContext ⥤ C) [J.Additive]

@[instance_reducible]
def muster : Muster F.P (archive F ⋙ Pair.mapFunctor ℤ J) where
  sys x := (sys F x).map J
  laws x := (laws F x).map _
  split x := (split F x).map _
  lines x := (lines F x).map _
  realizes x := (realizes F x).map _
  op f := (coeff F f).map _
  inter f := (inter F f).after _

variable [Linear ℂ C]
variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]

variable (H : C ⥤ D) [H.Additive]

@[instance_reducible]
def commonWake (S : Finset Nat.Primes) (hs : Guarded S) :
    Wake narrow (Entries S) D :=
  ((muster (shortFleet B S hs) J).wake H).restrict (narrow_le _)

def reading (n) :
    FromFace (commonWake J H F.S F.guarded) (archive F ⋙ Pair.mapFunctor ℤ J) H n :=
  ((muster F J).fromFace H n).restrict (domain F.P) narrow_domain (narrow_le F.P)

end InkPM

variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]

theorem array_compare (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S)
    (H : EntCat (FlagBan ℂ B.R.P.up) ⥤ D) [H.Additive]
    (P : FaceLimit
      ((B.route le_rfl).stars ⋙ array d S hs U ⋙ entComplexify _ ⋙ H)) (n : ℤ) :
    Nonempty (((cube ℕ).cochain P.diagram).homology n ≅
      (coho H n).obj ((record d (shortFleet B S hs)).obj.obj U)) := by
  change Nonempty (_ ≅ (coho H n).obj
    (((InkPM.archive (shortFleet B S hs) ⋙ _) ⋙ _).obj U))
  rewrite [regroup _ _ _ _ rfl]
  exact ⟨(InkPM.reading (shortFleet B S hs) (InkPM.flags d ⋙ lamp _) H n).iso U P⟩

end BSD.P4.Invariant

/-!
## Coordinates

Read off the slots of the recurrence and star system on invariant
coefficients. This and the fact that the arrows lift determine all
matrices on Y.
-/

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory P3.Vol Depth OpenPort

variable {B : Basin} (d : Datum B)

/-- Along with `laneTag_over`, certifies that the recurrence uses precisely
the flag lift of the supported arithmetic lanes. -/
theorem coordinates (F : Fleet B) (U : Entries F.S) (n) :
    (((record d F).obj.obj U).R n).seq.base =
      (laneTag F U n).seq.map (fun X => (FlagBan.complexify _).obj (d.raw X)) := by rfl

/-- Likewise with `seat_over` for the small stars. -/
theorem star_coordinates (S : Finset Nat.Primes) (hs : Guarded S)
    (U : Entries S) (a) :
    ((array d S hs U).obj a).seq.base =
      (seatTag (inlet B S hs) U a).seq.map d.raw := by rfl

end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
