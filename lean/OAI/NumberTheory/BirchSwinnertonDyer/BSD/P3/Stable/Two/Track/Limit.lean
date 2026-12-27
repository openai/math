module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Contractible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology

/-!
# Homology limits within a full exact subcategory

If the terms are good there, then homology has a limit there in
either of the cases used here:
* tower limits are exact there;
* the terms are clean and homology of the stages stays in a class
  guaranteeing Milnor acyclicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite _root_.HomologicalComplex HomologicalComplex

namespace BSD.P3.Stable.Two.Track

open SharedCat

variable {A B : Type*} [Category* A] [Category* B]

def ofCone {X : ℕᵒᵖ ⥤ A} (s : Cone X) : Track A where
  obj n := X.obj (op n)
  step n := Tower.step X n
  apex := s.pt
  stem n := s.π.app (op n)
  comm _ := s.w _

lemma test_cone {X : ℕᵒᵖ ⥤ A} (s : Cone X) :
    (∀ P, (ofCone s).Test P) ↔ Nonempty (IsLimit s) := by
  constructor
  · intro h
    choose y m u using fun t : Cone X => h t.pt (fun n => t.π.app (op n)) (fun _ => t.w _)
    exact ⟨⟨y,fun t n => m t n.unop, fun t f e => u t f (fun n => e (op n))⟩⟩
  · rintro ⟨h⟩ P b e
    let t : Cone X := ⟨P,NatTrans.ofOpSequence b (fun n =>
      (Category.id_comp _).trans (e n).symm)⟩
    exact ⟨h.lift t,fun n => h.fac t (op n), fun _ g => h.uniq t _ (fun n => g n.unop)⟩

lemma cone_exists (X : Track A) : ∃ (Y : ℕᵒᵖ ⥤ A) (s : Cone Y), ofCone s = X := by
  let Y := Functor.ofOpSequence X.step
  have e (n) : Tower.step Y n = X.step n := Functor.ofOpSequence_map_homOfLE_succ X.step n
  refine ⟨Y,⟨X.apex,NatTrans.ofOpSequence X.stem ?_⟩,?_⟩
  · intro n
    change 𝟙 _ ≫ _ = _ ≫ Tower.step Y n
    rw [Category.id_comp, e]
    exact (X.comm n).symm
  · change Track.mk X.obj (Tower.step Y) X.apex X.stem _ = _
    congr
    exact funext e

variable [Abelian A]

lemma acyclic_cone [HasCountableLimits A] {X : ℕᵒᵖ ⥤ A} (s : Cone X)
    (c : ∀ P, (ofCone s).Clean P) : Tower.Acyclic X := by
  obtain ⟨y,e⟩ := c (Tower.prod X) (Tower.π X)
  have h : Pi.lift y ≫ Tower.delta X = 𝟙 _ := by
    apply Pi.hom_ext
    intro n
    erw [Category.assoc,Tower.delta_π,Preadditive.comp_sub,Pi.lift_comp_π,Pi.lift_comp_π_assoc,
      Category.id_comp]
    exact e n
  exact epi_of_epi_fac h

variable [Abelian B] {F : A ⥤ B} [F.Additive]

def term (X : Track (CochainComplex A ℤ)) (k) := X.post (eval A (ComplexShape.up ℤ) k)
def coh (X : Track (CochainComplex A ℤ)) (k) :=
  X.post (homologyFunctor A (ComplexShape.up ℤ) k)

namespace Over

variable {X : Track (CochainComplex A ℤ)} {Y : Track (CochainComplex B ℤ)}
variable (o : Over (F.mapHomologicalComplex (ComplexShape.up ℤ)) X Y)

def onTerm (k) : Over F (X.term k) (Y.term k) where
  bodies n := (eval _ _ k).mapIso (o.bodies n)
  peaks := (eval _ _ k).mapIso o.peaks
  steps n := congrArg (fun f => f.f k) (o.steps n)
  stems n := congrArg (fun f => f.f k) (o.stems n)

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev across (k : ℤ) {U : CochainComplex A ℤ} {V : CochainComplex B ℤ}
    (i : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj U ≅ V) :
    F.obj (U.homology k) ≅ V.homology k :=
  (U.mapHomologyIso F k).symm ≪≫ homologyMapIso i k

lemma across_eq (k : ℤ) {U U' : CochainComplex A ℤ} {V V' : CochainComplex B ℤ}
    {i : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj U ≅ V}
    {j : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj U' ≅ V'}
    {a : U ⟶ U'} {b : V ⟶ V'}
    (h : i.hom ≫ b = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫ j.hom) :
    (across k i).hom ≫ homologyMap b k = F.map (homologyMap a k) ≫ (across k j).hom := by
  change (_ ≫ homologyMap _ _) ≫ _ = _ ≫ _ ≫ _
  erw [Category.assoc, ← homologyMap_comp,h,homologyMap_comp,
    mapHomologyIso_inv_naturality_assoc]
  rfl

def onCoh (k) : Over F (X.coh k) (Y.coh k) where
  bodies n := across k (o.bodies n)
  peaks := across k o.peaks
  steps n := across_eq k (o.steps n)
  stems n := across_eq k (o.stems n)

end Over

variable [F.Full] [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [HasCountableLimits A]

lemma good_coh_of (Y : Track (CochainComplex B ℤ)) (k : ℤ) {full : Prop}
    (h : ∀ i, (Y.term i).Good F full)
    (criterion : ∀ (X : ℕᵒᵖ ⥤ CochainComplex A ℤ),
      (∀ i n, Nonempty (F.obj ((X.obj (op n)).homology i) ≅ (Y.obj n).homology i)) →
      (full → ∀ i, Tower.Acyclic (X ⋙ eval A _ i)) →
      PreservesLimit X (homologyFunctor A _ k)) :
    (Y.coh k).Good F False := by
  obtain ⟨X',⟨o⟩⟩ := exists_lift (F.mapHomologicalComplex (ComplexShape.up ℤ)) Y
    (fun n => complex_image F _ (fun i => (h i).body n))
    (complex_image F _ (fun i => (h i).peak))
  obtain ⟨X,s,rfl⟩ := X'.cone_exists
  let t (i) := (eval A _ i).mapCone s
  have l (i) : Nonempty (IsLimit (t i)) := by
    refine (test_cone _).mp (fun P => ?_)
    exact ((o.onTerm i).test_iff (.refl (F.obj P))).mpr ((h i).test _ ⟨_,⟨.refl _⟩⟩)
  have c (r : full) (i) : Tower.Acyclic (X ⋙ eval A _ i) := by
    refine acyclic_cone (t i) (fun P => ?_)
    exact ((o.onTerm i).clean_iff (.refl (F.obj P))).mpr ((h i).clean r _ ⟨_,⟨.refl _⟩⟩)
  have := criterion X (fun i n => ⟨(o.onCoh i).bodies n⟩) c
  exact (o.onCoh k).good ((test_cone _).mpr
    ⟨isLimitOfPreserves (homologyFunctor A _ k)
      (isLimitOfEval _ _ (fun i => (l i).some))⟩) False.elim

lemma good_coh_exact [HasExactLimitsOfShape ℕᵒᵖ A]
    (Y : Track (CochainComplex B ℤ)) (k : ℤ)
    (h : ∀ i, (Y.term i).Good F False) :
    (Y.coh k).Good F False := by
  have := HomologyLimit.preserves_of_exact (C := A) (J := ℕᵒᵖ) (c := ComplexShape.up ℤ) k
  exact Y.good_coh_of k h (fun _ _ _ => inferInstance)

lemma good_coh_milnor [CountableAB4Star A]
    (Y : Track (CochainComplex B ℤ)) (k : ℤ)
    (h : ∀ i, (Y.term i).Good F True)
    (tame : ∀ (X : ℕᵒᵖ ⥤ A),
      (∀ n, Nonempty (F.obj (X.obj (op n)) ≅ (Y.obj n).homology (k-1))) → Tower.Acyclic X) :
    (Y.coh k).Good F False :=
  Y.good_coh_of k h fun X e c =>
    HomologyLimit.preserves_of_acyclic k X (show k-1+1=k by omega) (c trivial) (tame _ (e _))

end BSD.P3.Stable.Two.Track

end OAI.NumberTheory.BirchSwinnertonDyer
