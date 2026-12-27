module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Indices
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.LES
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Turning the localization star

For an inward star of arrows of complexes, take the cone (in the convention
`mappingFiber[1]`) of the combined arrow from the sum of the outer vertices.
Projection gives an outward star now with suspended outer vertices. This
file packages this as an additive functor `turn` respecting pointwise
quasi-isomorphisms and commuting with change of ambient abelian category
along an additive functor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open Opposite BSD.SharedCat Replay _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable (V : Type) (D : Type*) [Category* D] [Abelian D]

abbrev Back := (Leg V)ᵒᵖ ⥤ CochainComplex D ℤ

abbrev Front := Leg V ⥤ CochainComplex D ℤ

variable {V D} (X : Back V D)

abbrev slot (v : V) := X.obj (op (.place v))

variable [Finite V]

def bundle := ∐ slot X

def parts : Parts (slot X) (bundle X) :=
  letI := Classical.typeDecidableEq V
  Parts.coproduct .finite

def total : bundle X ⟶ X.obj (op .star) :=
  (parts X).desc (fun v => X.map (Quiver.Hom.op (Leg.Arr.loc v)))

@[reassoc (attr := simp)]
theorem ι_total (v : V) :
    (parts X).ι v ≫ total X = X.map (Quiver.Hom.op (Leg.Arr.loc v)) :=
  (parts X).ι_desc _ _

variable {X} {Y Z : Back V D}

def bundleMap (f : X ⟶ Y) : bundle X ⟶ bundle Y :=
  (parts X).diag (parts Y) fun _ => f.app _

@[reassoc (attr := simp)]
theorem ι_bundleMap (f : X ⟶ Y) (v : V) :
    (parts X).ι v ≫ bundleMap f = f.app _ ≫ (parts Y).ι v :=
  (parts X).ι_diag _ _ _

@[reassoc (attr := simp)]
theorem bundleMap_π (f : X ⟶ Y) (v : V) :
    bundleMap f ≫ (parts Y).π v = (parts X).π v ≫ f.app _ :=
  (parts X).diag_π _ _ _

@[simp]
theorem bundleMap_id : bundleMap (𝟙 X) = 𝟙 (bundle X) :=
  (parts X).ι_ext (by simp)

@[simp]
theorem bundleMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    bundleMap (f ≫ g) = bundleMap f ≫ bundleMap g :=
  (parts X).ι_ext (by simp)

@[simp]
theorem bundleMap_add (f g : X ⟶ Y) : bundleMap (f + g) = bundleMap f + bundleMap g :=
  (parts X).ι_ext (by simp)

@[reassoc]
theorem bundleMap_total (f : X ⟶ Y) :
    bundleMap f ≫ total Y = total X ≫ f.app _ :=
  (parts X).ι_ext (by simp)

def preObj (X : Back V D) : Front V D where
  obj
    | .star => mappingFiber (total X)
    | .place v => slot X v
  map
    | Leg.Arr.id _ => 𝟙 _
    | Leg.Arr.loc v => mappingFiber.π _ ≫ (parts X).π v
  map_id _ := rfl
  map_comp := by
    rintro _ _ _ f g; cases f <;> cases g
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).symm

def totalMap (f : X ⟶ Y) : mappingFiber (total X) ⟶ mappingFiber (total Y) :=
  mappingFiber.map _ _ _ _ (bundleMap_total f)

def preMap (f : X ⟶ Y) : preObj X ⟶ preObj Y where
  app
    | .star => totalMap f
    | .place _ => f.app _
  naturality := by
    rintro a _ (_|v)
    · change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      simp
    · change (_ ≫ (parts X).π v) ≫ f.app _ = totalMap f ≫ _ ≫ (parts Y).π v
      simp [totalMap]

variable (V D) in
/-- The turn construction before suspending. -/
def pre : Back V D ⥤ Front V D where
  obj := preObj
  map := preMap
  map_id X := by
    apply NatTrans.ext; funext a; cases a
    · change totalMap (𝟙 X) = 𝟙 _
      simp [totalMap]
    · rfl
  map_comp f g := by
    apply NatTrans.ext; funext a; cases a
    · change totalMap (f ≫ g) = totalMap f ≫ totalMap g
      simp [totalMap, ← mappingFiber.map_comp]
    · rfl

instance : (pre V D).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext; funext a; cases a
    · change totalMap (f + g) = totalMap f + totalMap g
      simp [totalMap, ← mappingFiber.map_add]
    · rfl

variable (V D) in
def turn : Back V D ⥤ Front V D :=
  pre V D ⋙ (Functor.whiskeringRight _ _ _).obj (CategoryTheory.shiftFunctor _ (1 : ℤ))

instance : (turn V D).Additive := by unfold turn; infer_instance

theorem turn_obj_star (X : Back V D) :
    ((turn V D).obj X).obj .star = (mappingFiber (total X))⟦(1 : ℤ)⟧ := rfl

theorem turn_obj_place (X : Back V D) (v) :
    ((turn V D).obj X).obj (.place v) = (slot X v)⟦(1 : ℤ)⟧ := rfl

theorem turn_map_star (f : X ⟶ Y) :
    ((turn V D).map f).app .star = (totalMap f)⟦(1 : ℤ)⟧' := rfl

theorem turn_map_place (f : X ⟶ Y) (v) :
    ((turn V D).map f).app (.place v) = (f.app (op (.place v)))⟦(1 : ℤ)⟧' := rfl

theorem quasi_bundleMap (f : X ⟶ Y)
    (h : ∀ v, QuasiIso (f.app (op (.place v)))) : QuasiIso (bundleMap f) := by
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := homologyFunctor D (ComplexShape.up ℤ) i
  let e (v : V) : H.obj (slot X v) ≅ H.obj (slot Y v) :=
    letI : IsIso (H.map (f.app (op (.place v)))) :=
      (quasiIsoAt_iff_isIso_homologyMap _ i).mp ((h v).quasiIsoAt i)
    asIso (H.map (f.app (op (.place v))))
  refine ((parts X).map H).isIso_diag ((parts Y).map H) e fun v => ?_
  change H.map ((parts X).ι v) ≫ H.map (bundleMap f) =
    H.map (f.app _) ≫ H.map ((parts Y).ι v)
  rw [← H.map_comp, ← H.map_comp, ι_bundleMap]

theorem quasi_turn (f : X ⟶ Y) (h : ∀ a, QuasiIso (f.app a)) (a) :
    QuasiIso (((turn V D).map f).app a) := by
  cases a with
  | star =>
    have := quasi_bundleMap f fun _ => h _
    exact (quasiIso_shift_iff (totalMap f) 1).2 (mappingFiber.quasiIso_map ..)
  | place v => exact (quasiIso_shift_iff _ 1).2 (h (op (.place v)))

theorem turn_ge (X : Back V D) (h : (X.obj (op .star)).IsStrictlyGE 0)
    (hv : ∀ v, (slot X v).IsStrictlyGE 1) (a) :
    (((turn V D).obj X).obj a).IsStrictlyGE 0 := by
  refine (isStrictlyGE_iff _ _).mpr fun i hi => ?_
  have hp (v : V) : IsZero ((slot X v).X (i+1)) :=
    (isStrictlyGE_iff _ _).mp (hv v) _ (by omega)
  cases a with
  | place v => exact hp v
  | star =>
    have hb : IsZero ((bundle X).X (i+1)) :=
      ((parts X).map (eval D _ (i+1))).isZero_iff.mpr hp
    have hc := (isStrictlyGE_iff _ _).mp h _ hi
    refine IsZero.of_iso ?_ (mappingFiber.iso (total X) (i+1) i rfl)
    rw [IsZero.iff_id_eq_zero]
    exact biprod.hom_ext _ _ (hb.eq_of_tgt ..) (hc.eq_of_tgt ..)

section Commute

-- To rewrite across postcomposition equalities.
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]

abbrev post (J : Type*) [Category* J] (F : C ⥤ D) [F.Additive] :
    (J ⥤ CochainComplex C ℤ) ⥤ J ⥤ CochainComplex D ℤ :=
  (Functor.whiskeringRight _ _ _).obj (F.mapHomologicalComplex _)

variable (F : C ⥤ D) [F.Additive]

def bundleComm (X : Back V C) :
    (F.mapHomologicalComplex _).obj (bundle X) ⟶ bundle ((post _ F).obj X) :=
  ((parts X).map (F.mapHomologicalComplex _)).diag (parts _) fun _ => 𝟙 _

@[reassoc (attr := simp)]
theorem ι_bundleComm (X : Back V C) (v : V) :
    (F.mapHomologicalComplex _).map ((parts X).ι v) ≫ bundleComm F X =
      (parts ((post _ F).obj X)).ι v := by
  refine Eq.trans (((parts X).map (F.mapHomologicalComplex _)).ι_diag
    (parts ((post _ F).obj X)) (fun _ => 𝟙 _) v) (Category.id_comp _)

@[reassoc (attr := simp)]
theorem bundleComm_π (X : Back V C) (v : V) :
    bundleComm F X ≫ (parts _).π v = (F.mapHomologicalComplex _).map ((parts X).π v) := by
  refine Eq.trans (((parts X).map _).diag_π _ _ _) (Category.comp_id _)

instance (X : Back V C) : IsIso (bundleComm F X) := by
  apply ((parts X).map (F.mapHomologicalComplex _)).isIso_diag
    (parts ((post _ F).obj X)) (fun _ => Iso.refl _)
  intro
  exact Parts.ι_diag ..

@[reassoc]
theorem bundleComm_natural {X Y : Back V C} (f : X ⟶ Y) :
    (F.mapHomologicalComplex _).map (bundleMap f) ≫ bundleComm F Y =
      bundleComm F X ≫ bundleMap ((post _ F).map f) := by
  apply ((parts X).map (F.mapHomologicalComplex _)).ι_ext
  intro v
  rw [Parts.map_ι, ← Category.assoc, ← Functor.map_comp, ι_bundleMap, Functor.map_comp,
    Category.assoc, ι_bundleComm, ι_bundleComm_assoc, ι_bundleMap]
  rfl

theorem bundleComm_total (X : Back V C) :
    bundleComm F X ≫ total _ = (F.mapHomologicalComplex _).map (total X) ≫ 𝟙 _ := by
  apply ((parts X).map (F.mapHomologicalComplex _)).ι_ext
  intro v
  rw [Parts.map_ι, ι_bundleComm_assoc, ι_total, Category.comp_id, ← Functor.map_comp, ι_total]
  rfl

def totalComm (X : Back V C) :
    (F.mapHomologicalComplex _).obj (mappingFiber (total X)) ⟶
      mappingFiber (total ((post _ F).obj X)) :=
  mappingFiber.mapOver _ _ _ _ _ (bundleComm_total F X)

instance (X : Back V C) : IsIso (totalComm F X) := by
  unfold totalComm; infer_instance

theorem totalComm_natural {X Y : Back V C} (f : X ⟶ Y) :
    (F.mapHomologicalComplex _).map (totalMap f) ≫ totalComm F Y =
      totalComm F X ≫ totalMap ((post _ F).map f) := by
  simp only [totalMap, totalComm, mappingFiber.map_mapOver, mappingFiber.mapOver_map,
    Category.comp_id, bundleComm_natural, Category.id_comp]
  rfl

def preCommApp (X : Back V C) :
    (post _ F).obj (preObj X) ⟶ preObj ((post _ F).obj X) where
  app
    | .star => totalComm F X
    | .place _ => 𝟙 _
  naturality := by
    rintro a _ (_|v)
    · rw [show Leg.Arr.id a = 𝟙 a from rfl]
      simp
    · change (F.mapHomologicalComplex _).map (mappingFiber.π _ ≫ _) ≫ 𝟙 _ =
        totalComm F X ≫ mappingFiber.π _ ≫ _
      simp [totalComm]
      exact congrArg ((F.mapHomologicalComplex _).map (mappingFiber.π (total X)) ≫ ·)
        (bundleComm_π F X v).symm

variable (V) in
def preComm :
    pre V C ⋙ post _ F ⟶ post _ F ⋙ pre V D where
  app := preCommApp F
  naturality := by
    intro X Y f
    apply NatTrans.ext; funext a; cases a
    · exact totalComm_natural F f
    · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
      rfl

instance : IsIso (preComm V F) := by
  have h (X : Back V C) : IsIso ((preComm V F).app X) := by
    have hh (a) : IsIso (((preComm V F).app X).app a) := by
      cases a with
      | star => change IsIso (totalComm F X); infer_instance
      | place v =>
        change IsIso (𝟙 ((F.mapHomologicalComplex _).obj (slot X v)))
        infer_instance
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

variable (V) in
def turnComm :
    turn V C ⋙ post _ F ≅ post _ F ⋙ turn V D :=
  let e := (Functor.whiskeringRight (Leg V) _ _).mapIso
    ((F.mapHomologicalComplex _).commShiftIso (1 : ℤ))
  let a := Functor.isoWhiskerLeft (pre V C) e
  let b := Functor.isoWhiskerRight (asIso (preComm V F))
    ((Functor.whiskeringRight _ _ _).obj (CategoryTheory.shiftFunctor _ (1 : ℤ)))
  a ≪≫ b

end Commute

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
