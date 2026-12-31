module

public import OAI.NumberTheory.Langlands.AG.High
public import OAI.NumberTheory.Langlands.AG.QC.FiniteSES
public import OAI.NumberTheory.Langlands.AG.FTSep
public import OAI.NumberTheory.Langlands.AG.QC.Free
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.ExactPair.Image
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Finiteness of higher direct images: dévissage
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace SerreProof

open Space QC Filter

variable {k : Type} [CommRing k] {X Y Z : Space k}
    {M N T : QC X} {f : X ⟶ Y}

lemma noeth [IsNoetherianRing k] (X : Space k) [FTSep X] : NoethCharts X :=
  noethCharts_of_finiteType (FTSep.finiteType X).locallyFiniteType

lemma finite_exact [IsNoetherianRing k] [FTSep X] {u : M ⟶ N} {v : N ⟶ T}
    (h : ExactPair u v) (hm : M.IsFinite) (ht : T.IsFinite) :
    N.IsFinite :=
  IsFinite.extension h.image_both (hm.quotient (factorThruImage u))
    (ht.subobject (noeth X) (image.ι v))

def Coherent (f : X ⟶ Y) (M : QC X) : Prop :=
  ∀ i, ((rpush f i).obj M).IsFinite

lemma Coherent.iso (h : Coherent f M) (e : M ≅ N) : Coherent f N :=
  fun i => (h i).quotient ((rpush f i).mapIso e).hom

lemma finite_free (X : Space k) (ι : Type) [Finite ι] : (free X ι).IsFinite :=
  fun {A} _ => inferInstanceAs (Module.Finite A (ι →₀ A))

variable [HigherAPI] [QcSepScheme X]

section
variable [IsNoetherianRing k] [FTSep Y] {u : M ⟶ N} {v : N ⟶ T}

lemma Coherent.left (h : SEPair u v)
    (hn : Coherent f N) (ht : Coherent f T) : Coherent f M := by
  let D := (HigherAPI.les f).data
  rintro (_|i)
  · have := D.mono h
    exact (hn 0).subobject (noeth Y) ((rpush f 0).map u)
  · exact finite_exact (D.exact₁ h i) (ht _) (hn _)

lemma Coherent.middle (h : SEPair u v)
    (hm : Coherent f M) (ht : Coherent f T) : Coherent f N :=
  fun i => finite_exact ((HigherAPI.les f).data.exact₂ h i) (hm _) (ht _)

lemma Coherent.right (h : SEPair u v)
    (hm : Coherent f M) (hn : Coherent f N) : Coherent f T :=
  fun i => finite_exact ((HigherAPI.les f).data.exact₃ h i) (hn _) (hm _)

end

variable [QcSepScheme Y]

lemma Coherent.push [QcSepScheme Z] (hf : M.AcyclicOver f) (g : Y ⟶ Z) :
    Coherent g ((QC.push f).obj M) ↔ Coherent (f ≫ g) M :=
  ⟨fun h i => (h i).quotient (HigherAPI.leray hf g i).some.inv,
   fun h i => (h i).quotient (HigherAPI.leray hf g i).some.hom⟩

lemma Coherent.zero (f : X ⟶ Y) (h : IsZero M) : Coherent f M := by
  intro i
  have := (HigherAPI.les f).data.add i
  exact IsFinite.zero ((rpush f i).map_isZero h)

lemma proj_free (f : X ⟶ Y) (M : QC X) (ι : Type) (i : ℕ) :
    Nonempty (((rpush f i).obj M).tensor (free Y ι) ≅
      (rpush f i).obj ((free X ι).tensor M)) := by
  have e := (HigherAPI.projection f (free Y ι)
    (fun {A} _ => inferInstanceAs (Module.Flat A (ι →₀ A))) i).some
  exact ⟨e.app M ≪≫ (rpush f i).mapIso (tensorComm _ _)⟩

lemma vanishes_free {i} (h : IsZero ((rpush f i).obj M)) (ι : Type) :
    IsZero ((rpush f i).obj ((free X ι).tensor M)) :=
  ((tensorRight (free Y ι)).map_isZero h).of_iso (proj_free f M ι i).some.symm

lemma Coherent.free_left (h : Coherent f M) (ι : Type) [Finite ι] :
    Coherent f ((free X ι).tensor M) :=
  fun i => ((h i).tensor (finite_free Y ι)).quotient (proj_free f M ι i).some.hom

end SerreProof
end OAI.NumberTheory.Langlands.AG
