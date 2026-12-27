module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalSingle
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-!
# Slot augmentation

On an object diagram, the degree-zero cohomology of a slot is the
ordinary quotient. We construct the canonical augmentation to this
quotient (possible even without abelianness, in presence of cokernels).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex Functor
open ComplexShape (up)

namespace Slot

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C : Type*} [Category* C]
  (ps : List (Cut T))


section
variable [Preadditive C] [HasFiniteBiproducts C]
    (X : T ⥤ C)

lemma one_eq (t j) :
    t - (ps.get j).1 = t + (slotFormal ps).weight (index ps {j}) := by
  rw [sub_eq_add_neg,weight_singleton]

/-- Inclusion of each summand in degree -1. -/
def ιNeg (t j) :
    X.obj (t - (ps.get j).1) ⟶ (((slotObj ps).obj X).obj t).X (-1) :=
  X.map (eqToHom (one_eq ps t j)) ≫
    (slotFormal ps).cell.ι (((slotFormal ps).corners.obj X).obj t) (-1) (index ps {j})

@[reassoc]
lemma ιNeg_d (t j) :
    ιNeg ps X t j ≫ (((slotObj ps).obj X).obj t).d (-1) 0 =
      QSlot.inc X (ps.get j) t ≫ res₀ ps X t := by
  apply (slotFormal ps).πObj_ext X t; intro i hi
  obtain rfl := (degree_zero ps i).mp hi
  conv_rhs =>
    erw [Category.assoc,res₀,Formal.Point.incl₀_πObj X (point ps),QSlot.inc,← X.map_comp]
  have hle : index ps {j} ≤ index ps ∅ := Finset.empty_subset _
  conv_lhs =>
    erw [Category.assoc,ιNeg,Category.assoc]
    rhs
    erw [Formal.πObj,Cell.ι_d_π _ _ (by simp),Cell.edge_of_le _ _ hle,
      inc_one,one_smul]
  change X.map _ ≫ X.map _ = X.map _
  rw [← X.map_comp]; congr 1

lemma ιNeg_ext (t) {A : C} {a b : (((slotObj ps).obj X).obj t).X (-1) ⟶ A}
    (h : ∀ j, ιNeg ps X t j ≫ a = ιNeg ps X t j ≫ b) : a = b := by
  apply (slotFormal ps).cell.ι_ext (((slotFormal ps).corners.obj X).obj t)
  intro i hi
  obtain ⟨j,rfl⟩ := (degree_neg_one ps i).mp hi
  erw [← cancel_epi (X.map (eqToHom (one_eq ps t j))), ← Category.assoc, ← Category.assoc]
  exact h j

lemma kills_iff (t) {A : C} (a : (((slotObj ps).obj X).obj t).X 0 ⟶ A) :
    QSlot.Kills X ps (res₀ ps X t ≫ a) ↔ (((slotObj ps).obj X).obj t).d (-1) 0 ≫ a = 0 := by
  constructor
  · intro h
    apply ιNeg_ext
    intro j
    rw [ιNeg_d_assoc,comp_zero]
    exact h _ (List.get_mem _ _)
  · intro h p hp
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    rw [← Category.assoc,← ιNeg_d,Category.assoc,h,comp_zero]

variable {X}

lemma hom_ext {Y : T ⥤ C}
    {a b : (slotObj ps).obj X ⟶ Y ⋙ single C (up ℤ) 0}
    (h : resObj ps X ≫ a = resObj ps X ≫ b) : a = b := by
  ext t : 2
  apply to_single_hom_ext
  have := congrArg (fun f => (f.app t).f 0) h
  simp only [NatTrans.comp_app,comp_f] at this
  rw [← cancel_epi (res₀ ps X t)]
  erw [res₀_eq,Category.assoc,this,← Category.assoc]

variable [HasCokernels C]
variable (X)

def augment₀ (t) :
    (((slotObj ps).obj X).obj t).X 0 ⟶ (QSlot X ps).obj t :=
  inv (res₀ ps X t) ≫ (QSlot.π X ps).app t

@[reassoc]
lemma res₀_augment₀ (t) : res₀ ps X t ≫ augment₀ ps X t = (QSlot.π X ps).app t :=
  IsIso.hom_inv_id_assoc _ _

@[reassoc]
lemma d_augment₀ (t n) : (((slotObj ps).obj X).obj t).d n 0 ≫ augment₀ ps X t = 0 := by
  obtain rfl | h := eq_or_ne n (-1)
  · rw [← kills_iff,res₀_augment₀]
    exact QSlot.π_kills X ps t
  · rw [HomologicalComplex.shape _ _ _ (show n + 1 ≠ 0 by omega), zero_comp]

@[reassoc]
lemma map_augment₀ {s t} (f : s ⟶ t) :
    (((slotObj ps).obj X).map f).f 0 ≫ augment₀ ps X t =
      augment₀ ps X s ≫ (QSlot X ps).map f := by
  rw [← cancel_epi (res₀ ps X s),← map_res₀_assoc,res₀_augment₀,
    res₀_augment₀_assoc,(QSlot.π X ps).naturality]

/-- Canonical augmentation. -/
def augment : (slotObj ps).obj X ⟶ QSlot X ps ⋙ single C (up ℤ) 0 where
  app t := mkHomToSingle (augment₀ ps X t) (fun _ _ => d_augment₀ ..)
  naturality := by
    intro s t f
    apply to_single_hom_ext
    conv_lhs => erw [comp_f,mkHomToSingle_f,map_augment₀_assoc]
    conv_rhs =>
      erw [comp_f,mkHomToSingle_f,Category.assoc]
      rhs; erw [single_map_f_self (up ℤ) 0 ((QSlot X ps).map f),Iso.inv_hom_id_assoc]

lemma augment_f (t) :
    ((augment ps X).app t).f 0 = augment₀ ps X t ≫ (singleObjXSelf (up ℤ) 0 _).inv :=
  mkHomToSingle_f (hφ := fun _ _ => d_augment₀ ps X t _) ..

@[reassoc]
lemma resObj_augment :
    resObj ps X ≫ augment ps X = whiskerRight (QSlot.π X ps) _ := by
  ext t : 2
  apply from_single_hom_ext
  erw [NatTrans.comp_app,comp_f,augment_f,whiskerRight_app,single_map_f_self,
    ← cancel_epi (singleObjXSelf (up ℤ) 0 (X.obj t)).inv]
  conv_rhs => erw [Iso.inv_hom_id_assoc]
  erw [← Category.assoc,← res₀_eq,res₀_augment₀_assoc]

variable {X} in
@[reassoc]
lemma augment_naturality {Y : T ⥤ C} (a : X ⟶ Y) :
    (slotObj ps).map a ≫ augment ps Y =
      augment ps X ≫ whiskerRight (QSlot.map ps a) _ := by
  apply hom_ext
  rw [← resObj_naturality_assoc,resObj_augment,resObj_augment_assoc,
    ← whiskerRight_comp,← whiskerRight_comp,QSlot.π_map]

def augmentation :
    slotObj ps ⟶
      QSlot.functor ps ⋙ (whiskeringRight T _ _).obj (single C (up ℤ) 0) where
  app X := augment ps X
  naturality _ _ := augment_naturality ps

@[reassoc]
lemma restrict_augment (qs) (f : (slotObj ps).obj X ⟶ (slotObj qs).obj X)
    (hf : resObj ps X ≫ f = resObj qs X)
    (hq : ∀ p ∈ ps, QSlot.Killed (QSlot X qs) p) :
    f ≫ augment qs X = augment ps X ≫ whiskerRight (QSlot.res X ps qs hq) _ := by
  apply hom_ext
  rw [← Category.assoc,hf,resObj_augment,resObj_augment_assoc,← whiskerRight_comp,QSlot.π_res]

end

attribute [local instance] isStrictlyLE_obj

variable [Abelian C] [HasFiniteBiproducts C] (X : T ⥤ C)

/-- Restriction to zeroth cohomology. -/
def quo : X ⟶ (slotObj ps).obj X ⋙ homologyFunctor C (up ℤ) 0 where
  app t := res₀ ps X t ≫ (((slotObj ps).obj X).obj t).upperπ 0
  naturality := by
    intro s t f
    change _ = (_ ≫ _) ≫ homologyMap (((slotObj ps).obj X).map f) 0
    symm
    erw [Category.assoc,CochainComplex.upperπ_map,← map_res₀_assoc]

lemma quo_app (t) :
    (quo ps X).app t = res₀ ps X t ≫ (((slotObj ps).obj X).obj t).upperπ 0 := rfl

instance (t) : Epi ((quo ps X).app t) := by
  exact inferInstanceAs (Epi (res₀ ps X t ≫ (((slotObj ps).obj X).obj t).upperπ 0))

instance : Epi (quo ps X) := NatTrans.epi_of_epi_app _

variable {X} in
@[reassoc]
lemma quo_naturality {Y : T ⥤ C} (a : X ⟶ Y) :
    quo ps X ≫ whiskerRight ((slotObj ps).map a) _ =
      a ≫ quo ps Y := by
  ext t
  erw [NatTrans.comp_app,NatTrans.comp_app,quo_app,quo_app,Category.assoc,
    CochainComplex.upperπ_map 0 (((slotObj ps).map a).app t),← app_res₀_assoc]

lemma quo_quotient : QSlot.IsQuotient X ps (quo ps X) := by
  intro t
  let K := ((slotObj ps).obj X).obj t
  refine ⟨(kills_iff ..).mpr (K.d_upperπ 0 _), inferInstance, ?_⟩
  intro B g hg
  let y : K.X 0 ⟶ B := inv (res₀ ps X t) ≫ g
  have hy : res₀ ps X t ≫ y = g := IsIso.hom_inv_id_assoc ..
  refine ⟨K.coclassOf 0 y ((kills_iff ps X t y).mp (by rw [hy]; exact hg)), ?_⟩
  erw [quo_app,Category.assoc,CochainComplex.upperπ_coclassOf]
  exact hy

/-- Canonical isomorphism with the ordinary quotient. -/
def quotientIso :
    (slotObj ps).obj X ⋙ homologyFunctor C (up ℤ) 0 ≅ QSlot X ps :=
  (quo_quotient ps X).iso (QSlot.π_isQuotient X ps)

@[reassoc]
lemma quo_quotientIso :
    quo ps X ≫ (quotientIso ps X).hom = QSlot.π X ps :=
  (quo_quotient ps X).fac_iso_hom _

variable {X} in
@[reassoc]
lemma quotientIso_naturality {Y : T ⥤ C} (a : X ⟶ Y) :
    whiskerRight ((slotObj ps).map a) _ ≫ (quotientIso ps Y).hom =
      (quotientIso ps X).hom ≫ QSlot.map ps a := by
  rw [← cancel_epi (quo ps X),quo_naturality_assoc,quo_quotientIso,
    quo_quotientIso_assoc,QSlot.π_map]

def quotientNat :
    slotObj ps ⋙ (whiskeringRight T _ _).obj (homologyFunctor C (up ℤ) 0) ≅
      QSlot.functor ps :=
  NatIso.ofComponents (fun X => quotientIso ps X) (fun a => quotientIso_naturality ps a)

@[reassoc]
lemma homologyMap_augment (t) :
    homologyMap ((augment ps X).app t) 0 =
      (quotientIso ps X).hom.app t ≫
        (singleObjHomologySelfIso (up ℤ) 0 _).inv := by
  erw [← cancel_epi ((quo ps X).app t)]
  conv_rhs => erw [← Category.assoc,← NatTrans.comp_app,quo_quotientIso]
  erw [quo_app,CochainComplex.homologyMap_toSingle,Category.assoc,
    CochainComplex.upperπ_coclassOf_assoc,res₀_augment₀_assoc]
  exact fun _ _ => d_augment₀ ..

instance (t) : QuasiIsoAt ((augment ps X).app t) 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap,homologyMap_augment]
  exact inferInstanceAs (IsIso ((quotientIso ps X).hom.app t ≫
    (singleObjHomologySelfIso (up ℤ) 0 _).inv))

lemma quasiIso_augment_iff (t) :
    QuasiIso ((augment ps X).app t) ↔ (((slotObj ps).obj X).obj t).IsGE 0 := by
  rw [CochainComplex.isGE_iff]
  constructor
  · intro h n hn
    exact (exactAt_iff_of_quasiIsoAt ((augment ps X).app t) n).mpr
      (exactAt_single_obj _ _ _ _ hn.ne)
  · intro h
    constructor
    intro n
    obtain hn|rfl|hn := lt_trichotomy n 0
    · exact (quasiIsoAt_iff_exactAt _ _ (h n hn)).mpr (exactAt_single_obj _ _ _ _ hn.ne)
    · infer_instance
    · exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_of_isLE _ 0 n hn)).mpr
        (exactAt_single_obj _ _ _ _ hn.ne')

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
