module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.StarsAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake

/-!
# Changing analytic recurrence windows

The short and long fleets restrict to a common slice on smaller span.
Thus they have the same formal faces. This identifies the paired
cohomologies, naturally. Here cohomology means in each additive
realization in a complete abelian category.

We simultaneously compare with the underlying short star system
as used in the precision comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Limits Rope P3.Stars P3.Paired P3.Vol Depth SharedCat

variable {B : Basin}
variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]
variable (H : EntCat (Ban ℂ B.R.P.up) ⥤ D) [H.Additive]

@[instance_reducible]
def Fleet.muster (F : Fleet B) : Muster F.P F.manifest where
  sys x := (F.sys x).map (beam _)
  laws x := (F.laws x).map _
  split x := (F.split x).map _
  lines x := (F.lines x).map _
  realizes x := (F.realizes x).map _
  op f := (F.coeff f).map _
  inter f := (F.inter f).after _

abbrev narrow := base.Short (1/2)

lemma narrow_domain : Domain base narrow :=
  .short _ (by norm_num)

lemma narrow_le (P : Config) : narrow ≤ short P :=
  fun _ ha => ⟨ha.1,fun i hi => (ha.2 i hi).mono (by linarith [P.large])⟩

@[instance_reducible]
def small (S : Finset Nat.Primes) (hs : Guarded S) :
    Wake narrow (Entries S) D :=
  ((shortFleet B S hs).muster.wake H).restrict (narrow_le _)

/-- The wake of every fleet restricts to `small`. -/
def reads (F : Fleet B) (n : ℤ) : FromFace (small H F.S F.guarded) F.manifest H n :=
  (F.muster.fromFace H n).restrict (domain F.P) narrow_domain (narrow_le F.P)

lemma compare_stars (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S) (n : ℤ)
    (F : FaceLimit
      ((B.route le_rfl).stars ⋙ stars B S hs Y ⋙ EntCat.complexify _ ⋙ H)) :
    Nonempty (((cube ℕ).cochain F.diagram).homology n ≅
      (coho H n).obj ((analytic B S hs).obj Y)) := by
  revert F
  unfold analytic
  rw [stars_eq, analyticAdd_eq]
  intro F
  exact ⟨(reads H (shortFleet B S hs) n).iso Y F⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
