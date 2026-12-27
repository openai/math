module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Advance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Stage.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Stars
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FKar.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialPro
import OAI.NumberTheory.BirchSwinnertonDyer.Presentation

/-!
# From telescope to potentials

Compare disk cohomology of translated analytical recurrence via
a finite block of the chosen axes and the mirror to the spark.
Thus the telescope lemma for spark cohomology gives Tate translation
of potentials.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
noncomputable section
open _root_.CategoryTheory CategoryTheory Limits SharedCat Depth P3 Vol P4 Stars Gear Reflect
open scoped ENNReal
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-! ## Finite-star computation of analytic paired cohomology
-/

section

variable {C : Type*} [Category* C] [Abelian C]
    [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

open OpenPort Functor

theorem via_sample
    (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (X : Entries S)
    (H : EntCat (Ban ℂ B.R.P.up) ⥤ C) [H.Additive]
    (K : FKar (EntCat (Ban ℝ B.R.P.up)) ⥤ C) [K.Additive]
    (e : FKar.of _ ⋙ K ≅ EntCat.complexify _ ⋙ H)
    {i : ℕ} {n : ℤ} (hn : n < i)
    {Z : Epoch.Short (sample B i) ⥤ C}
    (z : B.Zone (sample B i))
    (w : Z ≅ (B.epoch S hs X).spark z none 0 ⋙ PCat.evalEntire _ () ⋙ K)
    (F' : FaceLimit Z) :
    Nonempty ((((faceCochain 0 (sample B i)).obj F'.diagram).homology n) ≅
      (coho H n).obj ((analytic B S hs).obj X)) := by
  refine (via_zone S hs X (stars_subdivision B S hs X (EntCat.complexify _ ⋙ H))
    (fun _ => PCat.evalEntire _ () ⋙ K) (fun _ => inferInstance)
    (fun z => isoWhiskerRight (Mirror.spark_iso B S hs X z).some K ≪≫
      isoWhiskerLeft ((restrict _).obj _) e) hn w F').elim fun F t =>
      ⟨t.some.symm ≪≫ (stars_compare B S hs X H F n).some⟩

end

/-! ## Paying the cohomology bills by pro-constant disk homology -/

open Functor Paired Relative OpenPort Germ

-- As Gear.Scene.factors_trans
def ofMap {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [FDel C] [FDel D]
    (F : C ⥤ D) [PreservesDel F] :
    FKar.of C ⋙ FKar.map F ≅ F ⋙ FKar.of D := by
  have h (X) : (FKar.of C ⋙ FKar.map F).obj X = (F ⋙ FKar.of D).obj X :=
    FKar.ext rfl (by change F.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rw [F.map_id])
  refine NatIso.ofComponents (fun X => eqToIso (h X)) ?_
  intro X Y f
  apply FKar.hom_ext
  change FKar.Hom.f (_ ≫ eqToHom (h Y)) = FKar.Hom.f (eqToHom (h X) ≫ _)
  rw [FKar.comp_f, FKar.comp_f,FKar.eqToHom_f,FKar.eqToHom_f]
  change F.map f ≫ F.map (𝟙 _) ≫ 𝟙 _ = (F.map (𝟙 _) ≫ 𝟙 _) ≫ F.map f
  simp


theorem pro_length {D : Type*} [Category* D] [Abelian D] [LengthInf D]
    (A : Pair D ℤ) (n : ℤ) :
    plen ((A.map Pro.const).complex.homology n) = elen (A.complex.homology n) := by
  let e : (Pro.const.mapHomologicalComplex _).obj A.complex ≅ (A.map Pro.const).complex :=
    (Pair.complexCompare ℤ Pro.const).app A
  let d : Pro.const.obj (A.complex.homology n) ≅ (A.map Pro.const).complex.homology n :=
    ((A.complex.sc n).mapHomologyIso Pro.const).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso e
  exact (plen_iso d.symm).trans (plen_const _)

variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)
    (H V : Entries S) (w : V.obj.obj ≅ H.obj.obj.tensor Coeff.tate)

@[instance_reducible] def afternoon (i : ℕ) : Stage where
  C := B.toContext
  S := S
  hs := hs
  H := H
  V := V
  iso := w
  s := sample B i
  y := B.axis i
  t := sample B (i+1)
  zone := sample_zone B (i+1)
  split := ⟨by simp [sample], by simp [sample, Finset.range_add_one]⟩

theorem afternoon_compare
    (i : ℕ)
    (c : (afternoon B S hs H V w i).Certificate)
    (L : (afternoon B S hs H V w i).Ledger)
    {D : Type*} [Category* D] [Abelian D] [LengthInf D]
    [HasLimitsOfSize.{0,0} (Pro D)] [AB5StarOfSize.{0,0} (Pro D)]
    (U : EntCat (Ban ℂ B.R.P.up) ⥤ D) [U.Additive] (n : ℤ) (hn : n < i)
    (h : elen ((coho U n).obj (advance ((analytic B S hs).obj H))) ≠ ∞) :
    elen ((coho U n).obj ((analytic B S hs).obj V)) =
      elen ((coho U n).obj (advance ((analytic B S hs).obj H))) := by
  let X := afternoon B S hs H V w i
  let K := FKar.extend (EntCat.complexify _ ⋙ U ⋙ Pro.const)
  apply X.compare_bills c L K
  · intro Y a F
    obtain ⟨e⟩ := via_sample B S hs V (U ⋙ Pro.const) K (FKar.extendIso _) hn
      X.starZone a F
    exact (plen_iso e).trans (pro_length (Pair.map U _) n)
  · intro Y a F
    let T := EntCat.center (C := Ban ℝ B.R.P.up) (1:ℝ) 1
    let T' := EntCat.center (C := Ban ℂ B.R.P.up) (1:ℂ) 1
    let r : FKar.of _ ⋙ X.east K ≅ EntCat.complexify _ ⋙ T' ⋙ U ⋙ Pro.const :=
      isoWhiskerRight (ofMap T) K ≪≫
      isoWhiskerLeft T (FKar.extendIso _) ≪≫
      isoWhiskerRight (complexCenter _) (U ⋙ Pro.const)
    obtain ⟨e⟩ := via_sample B S hs H (T' ⋙ U ⋙ Pro.const)
      (X.east K) r hn X.starZone a F
    exact (plen_iso e).trans (pro_length (Pair.map U (advance _)) n)
  · exact h

open Filter MeasureTheory

public theorem reduction (cert : ∀ X : Stage, Nonempty X.Certificate)
    (ledger : ∀ X : Stage, Nonempty X.Ledger) (B : Basin) :
    ∀ (S : Finset Nat.Primes) (hs : Guarded S) (H V : Entries S)
      (_ : V.obj.obj ≅ H.obj.obj.tensor Coeff.tate),
      let Q := OpenPort.analytic B S hs
      EqualLengths (Q.obj V) (advance (Q.obj H)) := by
  intro S hs H V w Q D _ _ _ U _ n h
  have : HasLimitsOfSize.{0,0} (Pro D) := ⟨fun _ => inferInstance⟩
  have : AB5StarOfSize.{0,0} (Pro D) := ⟨fun _ => inferInstance⟩
  exact afternoon_compare B S hs H V w (n.toNat + 1)
    (cert _).some (ledger _).some U n (by omega) h

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
