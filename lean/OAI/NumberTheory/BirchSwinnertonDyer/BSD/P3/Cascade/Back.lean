module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Duo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Pages.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Main
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geo

/-!
# Raw surfaces on rectangles

Both conventions on interiors. Use with (e.g.) geographic
comparison and geographic partitions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}

open Raw
open Layers.Pages (trim coefficient finiteRep compact_low)
open scoped Formal.Lengths

lemma face_high {B : Type*} [Category* B] [Preadditive B] [HasFiniteBiproducts B]
    (J : Finset ℝ) (X : Finset ℝ ⥤ B) (i : ℤ) (h : J.card ≤ i) :
    IsZero (((faceCochain (-1) J).obj X).X i) := by
  rw [IsZero.iff_id_eq_zero]
  exact faceCochain.π_ext _ _ _ fun s e ↦ by
    have := Finset.card_le_card s.property.1
    omega

lemma wide {B L : Type*} [Category* B] [Abelian B] [LengthInf B]
    [Category* L] [Abelian L] [PartialLength L]
    {F : B ⥤ L} {X Y : L} {f : X ⟶ Y} (h : Vast F f)
    (length : ∀ Z, plen (F.obj Z) = elen Z) : Wide Y := by
  intro b
  obtain ⟨Z,fin,w,p,ep,_⟩ := h b
  exact ⟨_, by simpa [FinLen,length], by simpa [flen,length],p,ep⟩

lemma depth {B : Type*} [Category* B] [Abelian B]
    {X Y : CochainComplex B ℤ} {f : X ⟶ Y} {d : ℤ}
    (h : Attains d (fun i ↦ homologyMap f i)) : Cascade.Depth d f where
  mono := h.mono
  epi i hi := by have := h.iso i hi; infer_instance

lemma rep_nontrivial (x : EFin K S ℤ) (h : ¬ IsZero x) :
    Nontrivial (finiteRep x).obj :=
  not_subsingleton_iff_nontrivial.mp (fun e ↦ h (EFin.zero_of_sub x e))

section Builder

variable {B : Type*} [Category* B] [Abelian B] (r : Ref K)
    (W : Modules ℤ ⥤ B) [W.Additive]
    (X : FRep (GalS K S) ⥤ CochainComplex B ℤ) [X.Additive]

def make (d : ℤ)
    (ζ : ∀ x i, i < 0 → IsZero ((X.obj x).X i))
    (σ : ∀ {x y z} {f : x ⟶ y} {g : y ⟶ z}, FRep.SES f g → IsSES (X.map f) (X.map g))
    (e : ∀ x : FRep (GalS K S), (W.mapHomologicalComplex _).obj (x.obj.ambientCompact r) ⟶ X.obj x)
    (nat : ∀ {x y} (f : x ⟶ y), e x ≫ X.map f =
      (W.mapHomologicalComplex _).map (f.hom.ambientCompact r) ≫ e y)
    (low : ∀ x : FRep (GalS K S), Admissible S x.obj → Attains d (fun i ↦ homologyMap (e x) i)) :
    Surface S r W d where
  pages := {
    F := trim X
    add := inferInstance
    ge x := (isStrictlyGE_iff _ _).mpr (ζ (finiteRep x))
  }
  ses h := σ (FRep.ses_iff_strict.mpr h)
  eval := ⟨{
    app x := e (finiteRep x)
    naturality _ _ f := (nat (coefficient f)).symm
  }⟩
  low x := depth (low (finiteRep x) (EFin.adm x))

end Builder

variable {C : P4.Context} {A : Atlas K S} {D : Sheet C} {J : Finset ℝ}

/-- Homogeneous evaluation — actual interiors. -/
def actual (h : A.Comparison D J) : Surface S A.ref D.PW J.card :=
  make _ _ (A.compactFunctor D J) _ (Layers.Pages.Real.short_center A D J)
    (A.compact_isSES D J) (A.eval D J) (A.eval_naturality D J) h.compact_eval

lemma actual_verge (h : A.Comparison D J) (p : A.Partitions)
    (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) :
    (actual h).Verge where
  finite M i := (D.measures.reads M i _ (.refl _)).1
  wide x n := wide (p.vast D live ne (finiteRep x) (EFin.adm x) (rep_nontrivial x n)) plen_const
  above x := ExactAt.isZero_homology (.of_isZero
    (compact_low _ (A.placesParts D J (finiteRep x)) _
      (face_high J _ _ (by omega))
      (fun _ ↦ face_high J _ _ (by omega))))

/-- Homogeneous evaluation — formal interiors. -/
def formal (h : A.FComparison D J) : Surface S A.ref (D.PWC .f) J.card :=
  make _ _ (A.compactFunctorC .f D J) _ (Layers.Pages.Formal.short_center A D J)
    (A.compact_isSESC .f D J) (A.evalC .f D J) (A.eval_naturalityC .f D J) h.compact_eval

lemma formal_verge (h : A.FComparison D J) (p : A.Partitions)
    (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) :
    (formal h).Verge where
  finite M i := (D.measuresF.reads M i _ (.refl _)).1
  wide x n := wide (p.fvast D live ne (finiteRep x) (EFin.adm x) (rep_nontrivial x n))
    Formal.guest_length
  above x := ExactAt.isZero_homology (.of_isZero
    (compact_low _ (A.placesPartsC .f D J (finiteRep x)) _
      (face_high J _ _ (by omega))
      (fun _ ↦ face_high J _ _ (by omega))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
