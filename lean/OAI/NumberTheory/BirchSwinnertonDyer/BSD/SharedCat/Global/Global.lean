module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TotalSingle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech.CechAug
public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TermBounds

/-!
# The global Čech totalization

Projections, single complexes, shifts, bounds and quasi-isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Global

open HomologicalComplex Functor
open ComplexShape (up)

variable {J : Type*} [Category* J]
  {C : Type*} [Category* C]
  {I : Type*} [LinearOrder I] [Finite I]

section
variable [Preadditive C] [HasZeroObject C] (X : J ⥤ C) (k : ℤ)

def asSingleAt (j) :
    (((single _ (up ℤ) k).obj X).asFunctor.obj j) ≅ (single C _ k).obj (X.obj j) :=
  (singleMapHomologicalComplex ((evaluation J C).obj j) _ k).app X

@[reassoc]
lemma asSingleAt_f (j) :
    (asSingleAt X k j).hom.f k =
      (singleObjXSelf (up ℤ) k X).hom.app j ≫ (singleObjXSelf (up ℤ) k _).inv :=
  singleMapHomologicalComplex_hom_app_self ((evaluation J C).obj j) _ k X

def asSingle : ((single _ (up ℤ) k).obj X).asFunctor ≅ X ⋙ single C _ k :=
  NatIso.ofComponents (asSingleAt X k) (by
    intro i j f
    refine to_single_hom_ext ?_
    erw [comp_f,comp_f,asSingleAt_f,asSingleAt_f,Functor.comp_map,single_map_f_self,
      Category.assoc,Iso.inv_hom_id_assoc,← NatTrans.naturality_assoc]
    rfl)

variable {X} in
@[reassoc]
lemma asSingle_naturality {Y : J ⥤ C} (a : X ⟶ Y) :
    complexOfFunctorsToFunctorToComplex.map ((single _ (up ℤ) k).map a) ≫ (asSingle Y k).hom =
      (asSingle X k).hom ≫ whiskerRight a _ := by
  ext j : 2
  exact (singleMapHomologicalComplex ((evaluation J C).obj j) _ k).hom.naturality a

def asSingleNat :
    single (J ⥤ C) (up ℤ) k ⋙ complexOfFunctorsToFunctorToComplex ≅
      (whiskeringRight J _ _).obj (single C _ k) :=
  NatIso.ofComponents (fun X => asSingle X k) (fun a => asSingle_naturality k a)

end

section
variable [Preadditive C] [HasFiniteBiproducts C]
  (R : ChDiagram J (Chart I ⥤ C))

def π (j n q c) :
    (((globalTotal J I).obj R).obj j).X n ⟶ ((R.obj j).X q).obj c :=
  (cech I).totalπ (R.obj j).asFunctor n q c

lemma π_zero (j) {n q c} (h : n - (cech I).deg c ≠ q) : π R j n q c = 0 :=
  (cech I).totalπ_zero _ h

lemma π_ext (j) {n} {A : C} {a b : A ⟶ (((globalTotal J I).obj R).obj j).X n}
    (h : ∀ q c, n - (cech I).deg c = q → a ≫ π R j n q c = b ≫ π R j n q c) :
    a = b :=
  (cech I).totalπ_ext _ h

@[reassoc]
lemma map_π {i j} (f : i ⟶ j) (n q c) :
    (((globalTotal J I).obj R).map f).f n ≫ π R j n q c =
      π R i n q c ≫ ((R.map f).f q).app c :=
  (cech I).totalMap_totalπ (complexOfFunctorsToFunctorToComplex.map (R.map f)) n q c

variable {R} in
@[reassoc]
lemma app_π {S : ChDiagram J (Chart I ⥤ C)} (a : R ⟶ S) (j n q c) :
    (((globalTotal J I).map a).app j).f n ≫ π S j n q c =
      π R j n q c ≫ ((a.app j).f q).app c :=
  (cech I).totalMap_totalπ (complexOfFunctorsToFunctorToComplex.map (a.app j)) n q c

def project (c : Chart I) : (globalTotal J I).obj R ⟶
    R ⋙ ((evaluation _ _).obj c).mapHomologicalComplex _ where
  app j := Cech.project (R.obj j).asFunctor c
  naturality _ _ f := Cech.project_naturality (complexOfFunctorsToFunctorToComplex.map (R.map f)) c

@[reassoc]
lemma project_f (c : Chart I) (j n) :
    ((project R c).app j).f n =
      π R j n n c.vertex ≫ ((R.obj j).X n).map (homOfLE c.vertex_le) := rfl

variable {R} in
@[reassoc]
lemma project_naturality {S : ChDiagram J (Chart I ⥤ C)} (a : R ⟶ S) (c : Chart I) :
    (globalTotal J I).map a ≫ project S c = project R c ≫ whiskerRight a _ := by
  ext j : 2
  exact Cech.project_naturality (complexOfFunctorsToFunctorToComplex.map (a.app j)) c

def shift (k : ℤ) :
    (globalTotal J I).obj R ⋙ shiftFunctor _ k ≅
      (globalTotal J I).obj (R ⋙ shiftFunctor _ k) :=
  NatIso.ofComponents (fun j => (cech I).totalShift (R.obj j).asFunctor k)
    (fun f => (cech I).totalShift_naturality
      (complexOfFunctorsToFunctorToComplex.map (R.map f)) k)

@[reassoc]
lemma shift_π (k j n q c) :
    ((shift R k).hom.app j).f n ≫ π _ j n q c =
      (((cech I).deg c * k).negOnePow : ℤ) • π R j (n+k) (q+k) c :=
  (cech I).totalShift_totalπ (R.obj j).asFunctor k n q c

variable {R} in
@[reassoc]
lemma shift_naturality {S : ChDiagram J (Chart I ⥤ C)} (a : R ⟶ S) (k : ℤ) :
    whiskerRight ((globalTotal J I).map a) _ ≫ (shift S k).hom =
      (shift R k).hom ≫ (globalTotal J I).map (whiskerRight a _) := by
  ext j : 2
  exact (cech I).totalShift_naturality (complexOfFunctorsToFunctorToComplex.map (a.app j)) k

def single₀Nat :
    (whiskeringRight J _ _).obj (single _ (up ℤ) 0) ⋙ globalTotal J I (C := C) ≅
      globalComplex J I :=
  (whiskeringRight J _ _).mapIso
    (isoWhiskerRight (asSingleNat 0) (cech I).totalFunctor ≪≫ (cech I).totalSingle₀Nat)

variable (X : J ⥤ Chart I ⥤ C)

def single₀ :
    (globalTotal J I).obj (X ⋙ single _ (up ℤ) 0) ≅ (globalComplex J I).obj X :=
  single₀Nat.app X

variable {X} in
@[reassoc]
lemma single₀_naturality {Y : J ⥤ Chart I ⥤ C} (a : X ⟶ Y) :
    (globalTotal J I).map (whiskerRight a (single _ _ 0)) ≫ (single₀ Y).hom =
      (single₀ X).hom ≫ (globalComplex J I).map a :=
  single₀Nat.hom.naturality a

@[reassoc]
lemma single₀_π (j n c) :
    ((single₀ X).hom.app j).f n ≫ (cech I).π (X.obj j) n c =
      π _ j n 0 c ≫ (singleObjXSelf (up ℤ) 0 (X.obj j)).hom.app c := by
  change (((cech I).totalMap (asSingle (X.obj j) 0).hom).f n ≫
    ((cech I).totalSingle₀ (X.obj j)).hom.f n) ≫ _ = _
  erw [Category.assoc, Cell.totalSingle₀_π, Cell.totalMap_totalπ_assoc]
  conv_lhs =>
    rhs
    erw [asSingleAt_f (X.obj j) 0 c, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

def ofSingleNat (k : ℤ) :
    (whiskeringRight J _ _).obj (single _ (up ℤ) k) ⋙ globalTotal J I (C := C) ≅
      globalComplex J I ⋙ (whiskeringRight J _ _).obj (shiftFunctor _ (-k)) :=
  (whiskeringRight J _ _).mapIso
    (isoWhiskerRight (asSingleNat k) (cech I).totalFunctor ≪≫ (cech I).totalSingleNat k)

def ofSingle (k : ℤ) :
    (globalTotal J I).obj (X ⋙ single _ (up ℤ) k) ≅
      (globalComplex J I).obj X ⋙ shiftFunctor _ (-k) :=
  (ofSingleNat k).app X

variable {X} in
@[reassoc]
lemma ofSingle_naturality {Y : J ⥤ Chart I ⥤ C} (a : X ⟶ Y) (k : ℤ) :
    (globalTotal J I).map (whiskerRight a (single _ _ k)) ≫ (ofSingle Y k).hom =
      (ofSingle X k).hom ≫ whiskerRight ((globalComplex J I).map a) _ :=
  (ofSingleNat k).hom.naturality a

lemma deg_le (c : Chart I) : (cech I).deg c ≤ Nat.card I := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using Finset.card_le_univ c.both

lemma isStrictlyGE (j a) (h : (R.obj j).IsStrictlyGE a) :
    (((globalTotal J I).obj R).obj j).IsStrictlyGE a := by
  rw [← zero_add a]
  refine (cech I).isStrictlyGE_total_add (R.obj j).asFunctor 0 a Chart.deg_nonneg fun c => ?_
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun n hn => ((evaluation _ _).obj c).map_isZero ((R.obj j).isZero_of_isStrictlyGE a n hn)

lemma isStrictlyLE (j b) (h : (R.obj j).IsStrictlyLE b) :
    (((globalTotal J I).obj R).obj j).IsStrictlyLE (b + Nat.card I) := by
  rw [add_comm]
  refine (cech I).isStrictlyLE_total_add (R.obj j).asFunctor _ b deg_le fun c => ?_
  rw [CochainComplex.isStrictlyLE_iff]
  exact fun n hn => ((evaluation _ _).obj c).map_isZero ((R.obj j).isZero_of_isStrictlyLE b n hn)

lemma strictlyBounded (j) (h : (R.obj j).StrictlyBounded) :
    (((globalTotal J I).obj R).obj j).StrictlyBounded := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨_,_,isStrictlyGE R j a ha, isStrictlyLE R j b hb⟩
end

variable [Abelian C] [HasFiniteBiproducts C]
  (R : ChDiagram J (Chart I ⥤ C))

lemma exactAt (j) (n : ℤ)
    (h : ∀ m, n - Nat.card I ≤ m → m ≤ n → (R.obj j).ExactAt m) :
    (((globalTotal J I).obj R).obj j).ExactAt n := by
  refine (cech I).exactAt_total (R.obj j).asFunctor n fun c => ?_
  exact ShortComplex.Exact.map
    (h _ (sub_le_sub_left (deg_le c) n) (sub_le_self _ (Chart.deg_nonneg c)))
    ((evaluation _ _).obj c)

lemma acyclic (j) (h : (R.obj j).Acyclic) :
    (((globalTotal J I).obj R).obj j).Acyclic :=
  fun n => exactAt R j n (fun _ _ _ => h _)

lemma isGE (j a) (h : (R.obj j).IsGE a) :
    (((globalTotal J I).obj R).obj j).IsGE a := by
  rw [CochainComplex.isGE_iff] at *
  exact fun n hn => exactAt R j n fun m _ hm => h m (hm.trans_lt hn)

lemma isLE (j b) (h : (R.obj j).IsLE b) :
    (((globalTotal J I).obj R).obj j).IsLE (b + Nat.card I) := by
  rw [CochainComplex.isLE_iff] at *
  exact fun n hn => exactAt R j n fun m hm _ => h m (by omega)

lemma cohBounded (j) (h : (R.obj j).CohBounded) :
    (((globalTotal J I).obj R).obj j).CohBounded := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨_,_,isGE R j a ha,isLE R j b hb⟩

variable {R} {S : ChDiagram J (Chart I ⥤ C)}

lemma quasiIso (a : R ⟶ S) (j) (h : QuasiIso (a.app j)) :
    QuasiIso (((globalTotal J I).map a).app j) :=
  (cech I).quasiIso_totalMap (complexOfFunctorsToFunctorToComplex.map (a.app j))
    ((quasiIso_iff_evaluation _).mp h)

lemma dqRel (h : DQRel R S) :
    DQRel ((globalTotal J I).obj R) ((globalTotal J I).obj S) := by
  induction h with
  | step a h => exact .step ((globalTotal J I).map a) (fun j => quasiIso a j (h j))
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

end Global
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
