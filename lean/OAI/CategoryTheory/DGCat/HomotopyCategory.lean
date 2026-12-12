import Mathlib.CategoryTheory.Triangulated.Triangulated
import OAI.CategoryTheory.DGCat.Basic

/-!
Degree-zero cohomology of the Hom complexes gives the homotopy category.
-/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory

namespace HomotopyCategory
noncomputable section
open scoped Classical
variable (A : DGCategory)

abbrev gradedHom (a b : A.Obj) := (A.homComplex a b).coh

abbrev degreePart (a b : A.Obj) (k : Degree) := (gradedHom A a b).G k

abbrev unit (x : A.Obj) := (A.homComplex x x).cl _ (A.unit_closed x)

lemma unit_degree (x : A.Obj) : unit A x ∈ degreePart A x x 0 :=
  (A.homComplex x x).cl_G _ A.unit_deg

def Objects := A.Obj

namespace Objects

instance : CoeTC (Objects A) A.Obj := ⟨id⟩

end Objects
namespace Triangles
variable {A}
variable {a b c d : Objects A}

def toObj (x : Objects A) : A.Obj := x

abbrev hom (a b : Objects A) := degreePart A (toObj a) (toObj b) 0

abbrev gradedHom (a b : Objects A) (i : Degree) := degreePart A (toObj a) (toObj b) i

abbrev gradedComp {i j k : Degree} (e : i+j = k) (x : Triangles.gradedHom b c i)
    (y : Triangles.gradedHom a b j) :
    Triangles.gradedHom a c k :=
  ⟨(A.comp _ _ _).H.e x.val y.val, e ▸(A.comp ..).H.deg x.property y.property⟩
 @[simp] lemma gradedComp_val {i j k : Degree} (e : i+j = k) (x : Triangles.gradedHom b c i)
   (y : Triangles.gradedHom a b j) :
    (gradedComp e x y).val = (A.comp _ _ _).H.e x.val y.val := rfl

abbrev identity (a : Objects A) : hom a a := ⟨unit A a, unit_degree A a⟩
 @[simp] lemma identity_gradedComp {i k : Degree} (v : 0+i = k) (x : Triangles.gradedHom a b i) :
   (gradedComp v (identity b) x).val = x.val := by
    rcases x with ⟨x, hx⟩
    erw [gradedComp_val];
    obtain ⟨x, v, rfl⟩ := (A.homComplex _ _).surj x
    exact (A.homComplex (toObj a) (toObj b)).cl_congr (A.comp_id x)
 @[simp] lemma gradedComp_identity {i k : Degree} (v : i+0 = k) (x : Triangles.gradedHom a b i) : (gradedComp v x (identity a)).val = x.val := by
    rcases x with ⟨x, hx⟩
    erw [gradedComp_val]; obtain ⟨x, v, rfl⟩ := (A.homComplex _ _).surj x; exact (A.homComplex (toObj a) (toObj b)).cl_congr (A.id_comp x)

lemma gradedComp_assoc {i j k u v w} (e : i+j = u) (g : j+k = v) (h : u+k = w) (p : i+v = w)
    (X : Triangles.gradedHom c d i) (Y : Triangles.gradedHom b c j)
      (Z : Triangles.gradedHom a b k) : gradedComp p X (gradedComp g Y Z) =
      gradedComp h (gradedComp e X Y) Z := by
    apply Subtype.ext
    exact (Semicategory.H_assoc A.toSemicategory _ _ _)

instance category : Category.{0} (Objects A) := by
 letI q : Quiver.{0} (Objects A) := ⟨fun X Y => ↑(hom X Y)⟩
 letI : CategoryStruct.{0} (Objects A) := ⟨identity, @fun a b c x y => show ↑(hom a c) from gradedComp rfl (show ↑(hom b c) from y) (show ↑(hom a b) from x)⟩
 exact Category.mk (fun x => Subtype.ext (gradedComp_identity rfl x))
   (fun x => Subtype.ext (identity_gradedComp rfl x)) (fun x y z => gradedComp_assoc rfl rfl rfl rfl
     z y x)

instance : Preadditive (Objects A) where
 homGroup _ _ := inferInstanceAs (AddCommGroup (↑(hom ..)))
 comp_add i j k r s t := Subtype.ext (map_add ((A.comp (toObj i) (toObj j) (toObj k)).H.e.flip ((show ↑(hom i j) from r).val)) (show ↑(hom j k) from s).val (show ↑(hom j k) from t).val)
 add_comp i j k r s t := Subtype.ext (map_add ((A.comp (toObj i) (toObj j) (toObj k)).H.e ((show ↑(hom j k) from t).val)) (show ↑(hom i j) from r).val (show ↑(hom i j) from s).val)

set_option pp.coercions false

abbrev totalHom (a b : Objects A) := (HomotopyCategory.gradedHom A (toObj a) (toObj b))

abbrev unitClass (a : Objects A) : totalHom a a := unit A (toObj a)

abbrev toTotal (f : a ⟶ b) : totalHom a b := (show ↑(hom a b) from f).val

abbrev totalComp (f : totalHom a b) (g : totalHom b c) : totalHom a c := (A.comp _ _ _).H.e g f
local infixl:70 " ⦒ " => totalComp
 @[simp] lemma toTotal_comp (f : a ⟶ b) (g : b ⟶ c) : toTotal (f≫ g) = toTotal f ⦒ toTotal g := rfl
 @[simp] lemma totalComp_unit (f : totalHom a b) : f ⦒ unitClass b = f := by
  obtain ⟨v, w, rfl⟩ := (A.homComplex _ _).surj f; exact (A.homComplex ..).cl_congr (A.comp_id (a := toObj a) (b := toObj b) v)
 @[simp] lemma unit_totalComp (f : totalHom a b) : unitClass a ⦒ f = f := by
  obtain ⟨v, w, rfl⟩ := (A.homComplex _ _).surj f; exact (A.homComplex ..).cl_congr (A.id_comp (a := toObj a) (b := toObj b) v)
 lemma totalComp_assoc (f : totalHom a b) (g : totalHom b c)(h : totalHom c d) : f ⦒ g ⦒ h = f ⦒ (g ⦒ h) := Semicategory.H_assoc A.toSemicategory h g f
 @[simp] lemma toTotal_id (a : Objects A) : toTotal (𝟙 a) = unitClass a := rfl
 lemma hom_ext {f g : a ⟶ b} (h : toTotal f = toTotal g) : f = g := Subtype.ext h

structure CohomologyShift (A : DGCategory) where
 shiftObj (n : ℤ) : Objects A→ Objects A
 hom (n) a : Triangles.gradedHom a (shiftObj n a) (-n, 0)
 inv (n) a : Triangles.gradedHom (shiftObj n a) a (n, 0)
 hom_inv (n) a : totalComp ((hom n a).val) (inv n a).val = unitClass a
 inv_hom n a : totalComp (inv n a).val (hom n a).val = unitClass (shiftObj n a)
attribute [simp] CohomologyShift.hom_inv CohomologyShift.inv_hom
variable (T : CohomologyShift A)
namespace CohomologyShift

@[simp] lemma hom_inv_assoc n a {b} (f : totalHom (_ : Objects A) b) :
    totalComp (T.hom n a).val ((T.inv n a).val ⦒ f) = f := by
  rw [←totalComp_assoc, T.hom_inv, unit_totalComp]

end CohomologyShift

lemma totalComp_degree {a b c : Objects A} {i j : Degree} {f : totalHom a b} {g : totalHom b c}
    (h : f ∈ (Triangles.gradedHom a b i)) (w : g ∈ (Triangles.gradedHom b c j)) :
    f ⦒ g ∈ Triangles.gradedHom a c (i+j) := by
  rw [add_comm]; exact (A.comp ..).H.deg w h

abbrev shiftHom (f : totalHom a b) (n) : totalHom (T.shiftObj n a) (T.shiftObj n b) :=
  (T.inv n a).val ⦒ f ⦒ (T.hom n b).val

def shiftFun (n : ℤ) : Objects A ⥤ Objects A where
 obj := T.shiftObj n
 map {a b} f := ⟨shiftHom T (toTotal f) n, by change _ ∈ Triangles.gradedHom _ _ 0; exact (show (n, 0)+(0 : Degree)+(-n, 0) = 0 by simp) ▸ totalComp_degree (totalComp_degree (T.inv n a).prop (show toTotal f ∈ Triangles.gradedHom a b 0 from (show ↑(hom a b) from f).prop)) (T.hom n b).prop⟩
 map_id a := hom_ext (by change shiftHom .. = _; simp [shiftHom])
 map_comp {x y z} f g := by
    apply hom_ext; change shiftHom _ _ _ = (shiftHom ..) ⦒ (shiftHom ..)
    simp [shiftHom, totalComp_assoc]

@[simp] lemma toTotal_shift (n) (f : a ⟶ b) :
    toTotal ((shiftFun T n).map f) = shiftHom T (toTotal f) n := rfl

@[simp] lemma add_totalComp {f g : totalHom a b} (h : totalHom b c) : (f+g) ⦒ h = f ⦒ h+g ⦒ h :=
  map_add ((A.comp ..).H.e h) ..

@[simp] lemma totalComp_add {f g : totalHom b c} (h : totalHom a b) : h ⦒ (f+g) = h ⦒ f+h ⦒ g :=
  map_add ((A.comp (toObj a) (toObj b) (toObj c)).H.e.flip h) f g

instance (n : ℤ) : (shiftFun T n).Additive where
 map_add := fun {_ _} f g => hom_ext <| by
   change shiftHom T (toTotal f + toTotal g) n = shiftHom T (toTotal f) n + shiftHom T (toTotal g) n
   simp only [shiftHom, add_totalComp, totalComp_add]

namespace CohomologyShift

structure ShiftIso (A : DGCategory) (a b : Objects A) (i : ℤ) where
 hom : Triangles.gradedHom a b (i, 0)
 inv : Triangles.gradedHom b a (-i, 0)
 hom_inv : totalComp hom.val inv.val = unitClass a
 inv_hom : totalComp inv.val hom.val = unitClass b

namespace ShiftIso
attribute [simp] hom_inv inv_hom
variable {i j k : ℤ}

protected def symm (e : i+j = 0) (p : ShiftIso A a b i) : ShiftIso A b a j where
 hom := ⟨p.inv.val, by rw [show j=-i by omega]; exact p.inv.prop⟩
 inv := ⟨p.hom.val, by rw [show -j = i by omega]; exact p.hom.prop⟩
 hom_inv := p.inv_hom
 inv_hom := p.hom_inv

protected def trans (e : i+j = k) (p : ShiftIso A a b i) (q : ShiftIso A b c j) :
    ShiftIso A a c k where
 hom := gradedComp (show (j, 0)+(i, 0) = (k, 0) from Prod.ext (by dsimp; omega) (by rfl)) q.hom p.hom
 inv := gradedComp (show (-i, 0)+(-j, 0) = (-k, 0) from Prod.ext (by dsimp; omega) (by rfl)) p.inv q.inv
 hom_inv := by
   change totalComp (totalComp p.hom.val q.hom.val) (totalComp q.inv.val p.inv.val) = _; simp only [totalComp_assoc, ← totalComp_assoc q.hom.val, ShiftIso.hom_inv, unit_totalComp]
 inv_hom := by
   change totalComp (totalComp q.inv.val p.inv.val) (totalComp p.hom.val q.hom.val) = _; simp only [totalComp_assoc, ← totalComp_assoc p.inv.val, ShiftIso.inv_hom, unit_totalComp]

protected def iso (p : ShiftIso A a b 0) : CategoryTheory.Iso a b where
 hom := p.hom
 inv := p.inv
 hom_inv_id := hom_ext p.hom_inv
 inv_hom_id := hom_ext p.inv_hom

abbrev ofShift (T : CohomologyShift A) (a : Objects A) (i : ℤ) :
    ShiftIso A a (T.shiftObj i a) (-i) where
 hom := T.hom i a
 inv := ⟨(T.inv i a).val, by simp⟩
 hom_inv := T.hom_inv ..
 inv_hom := T.inv_hom ..

end ShiftIso

def zeroIso (T : CohomologyShift A) : shiftFun T 0 ≅ 𝟭 (Objects A) :=
  NatIso.ofComponents (fun x => ((ShiftIso.ofShift T x 0).symm (j := 0) (by rfl)).iso) (by
  intro X Y f; apply hom_ext
  change shiftHom T (toTotal f) 0 ⦒ (T.inv 0 Y).val = (T.inv 0 X).val ⦒ toTotal f
  simp only [shiftHom, totalComp_assoc, T.hom_inv, totalComp_unit])

def addComponent (T : CohomologyShift A) (x : Objects A) (n m : ℤ) :
  CategoryTheory.Iso (T.shiftObj (n+m) x) (T.shiftObj m (T.shiftObj n x)) :=
 ShiftIso.iso (ShiftIso.trans (k := 0) (by omega) ((ShiftIso.ofShift T x (n+m)).symm (j := n+m)
       (by omega)) ((ShiftIso.ofShift T x n).trans (k := -(n+m)) (by omega)
       (ShiftIso.ofShift T _ m)))

lemma addComponent_hom (x n m) :
 toTotal (T.addComponent x n m).hom = totalComp (T.inv (n+m) x).val
   ((T.hom n x).val ⦒ (T.hom m _).val) := rfl

variable {T}

lemma addComponent_natural (T : CohomologyShift A) (x y : Objects A) (n m : ℤ) (f : x ⟶ y) :
 (shiftFun T (n+m)).map f≫ (T.addComponent y n m).hom = (T.addComponent x n m).hom≫
   ((shiftFun T n) ⋙ shiftFun T m).map f := by
 apply hom_ext
 change totalComp (shiftHom T (toTotal f) _) ((T.inv (n+m) y).val ⦒
     ((T.hom n y).val ⦒ (T.hom m (T.shiftObj n y)).val)) = totalComp
   (toTotal (T.addComponent x n m).hom) (shiftHom T (shiftHom T (toTotal f) n) m)
 rw [addComponent_hom]; simp [shiftHom, totalComp_assoc]

variable (T)

def addIso (n m : ℤ) : shiftFun T (n+m) ≅ shiftFun T n ⋙ shiftFun T m :=
  NatIso.ofComponents (fun x => T.addComponent x n m) (fun _f => addComponent_natural ..)

def targetCast (n m : ℤ) (e : n = m) (x : Objects A) : T.shiftObj n x ⟶ T.shiftObj m x :=
  CategoryTheory.eqToHom (by rw [e])

@[simp] lemma toTotal_targetCast (n m : ℤ) (e : n = m) (x : Objects A) :
    toTotal (T.targetCast n m e x) = totalComp (T.inv n x).val (T.hom m x).val := by
 subst m; unfold targetCast; rw [eqToHom_refl, toTotal_id, T.inv_hom]

lemma addIso_assoc (m n l : ℤ) (X : Objects A) :
    (T.addIso (m+n) l).hom.app X ≫ (shiftFun T l).map ((T.addIso m n).hom.app X) =
      eqToHom (by change T.shiftObj _ X = T.shiftObj _ X; rw [add_assoc]) ≫
      (T.addIso m (n+l)).hom.app X ≫ (T.addIso n l).hom.app ((shiftFun T m).obj X) := by
 apply hom_ext
 rw [toTotal_comp, toTotal_comp, toTotal_comp]
 change toTotal (T.addComponent X (m+n) l).hom ⦒ toTotal ((shiftFun T l).map
     ((T.addComponent X m n).hom)) =
          toTotal (T.targetCast _ _ (add_assoc m n l) X) ⦒ (toTotal (T.addComponent X m _).hom ⦒ toTotal (T.addComponent _ n l).hom)
 simp only [toTotal_shift, T.addComponent_hom, T.toTotal_targetCast]
 simp only [shiftHom, totalComp_assoc]
 simp only [@hom_inv_assoc A]
 let V := T.shiftObj l (T.shiftObj n (T.shiftObj m X))
 let Y := T.shiftObj (m+n) X
 let Z : totalHom X V :=
   (T.hom m X).val ⦒ ((T.hom n (T.shiftObj m X)).val ⦒
       (T.hom l (T.shiftObj n (T.shiftObj m X))).val)
 change ((T.inv (m+n+l) X).val ⦒ ((T.hom (m+n) X).val ⦒ (T.hom l Y).val)) ⦒
   ((T.inv l Y).val ⦒ ((T.inv (m+n) X).val ⦒ Z)) = (T.inv (m+n+l) X).val ⦒ Z
 simp only [totalComp_assoc]
 have s := T.hom_inv_assoc l Y ((T.inv (m+n) X).val ⦒ Z)
 have t := T.hom_inv_assoc (m+n) X Z
 exact congrArg (totalComp (T.inv (m+n+l) X).val)
   ((congrArg (totalComp (T.hom (m+n) X).val) s).trans t)

lemma addIso_zero_left (n : ℤ) (X : Objects A) : (T.addIso 0 n).hom.app X =
   eqToHom (by change T.shiftObj _ X = T.shiftObj _ X; rw [zero_add]) ≫ (shiftFun T n).map ((T.zeroIso).inv.app X) := by
 apply hom_ext
 rw [toTotal_comp]
 change toTotal (T.addComponent X 0 n).hom = toTotal (T.targetCast _ _ (zero_add n) X) ⦒ toTotal
   ((shiftFun T n).map _)
 erw [T.addComponent_hom, T.toTotal_targetCast, toTotal_shift]; change _ = _ ⦒ ((T.inv n X).val ⦒ (T.hom 0 X).val ⦒ _)
 simp [totalComp_assoc]

lemma addIso_zero_right (n : ℤ) (X : Objects A) : (T.addIso n 0).hom.app X =
   eqToHom (by change T.shiftObj _ X = T.shiftObj _ X; rw [add_zero]) ≫ (T.zeroIso).inv.app _ := by
 apply hom_ext
 rw [toTotal_comp]
 change toTotal (T.addComponent X n 0).hom = toTotal (T.targetCast _ _ (add_zero n) X) ⦒ toTotal
   ((T.zeroIso).inv.app _)
 rw [T.addComponent_hom, T.toTotal_targetCast, totalComp_assoc]; rfl

def core : ShiftMkCore (Objects A) ℤ where
 F := shiftFun T
 add := T.addIso
 zero := T.zeroIso
 assoc_hom_app := T.addIso_assoc
 zero_add_hom_app := T.addIso_zero_left
 add_zero_hom_app := T.addIso_zero_right

end CohomologyShift
end Triangles
end
end HomotopyCategory

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
  _root_.CategoryTheory.Pretriangulated
open scoped Classical
noncomputable section

namespace HomotopyCategory.Triangles

namespace ChainLevel
variable {A : DGCategory} {x y z d : Objects A} {i : Degree}

abbrev homComplex (x y : Objects A) := A.homComplex (toObj x) (toObj y)

abbrev compose (f : (homComplex x y).V) (g : (homComplex y z).V) : (homComplex x z).V :=
  (A.comp _ _ _).e g f

abbrev identity (x : Objects A) : (homComplex x x).V := A.unit (toObj x)

@[simp] lemma assoc (f : homComplex x y) (g : homComplex y z) (h : homComplex z d) :
    compose (compose f g) h = compose f (compose g h) := A.assoc' ..

lemma compose_degree {f : homComplex x y} {g : homComplex y z} {j} (h : f ∈ (homComplex x y).G i)
    (k : g ∈ (homComplex y z).G j) :
    compose f g ∈ (homComplex x z).G (i+j) := by
  rw [add_comm]; exact (A.comp ..).deg k h

@[simp] lemma compose_identity (f : homComplex x y) :
    compose f (ChainLevel.identity y) = f := A.comp_id f

@[simp] lemma identity_compose (f : homComplex x y) :
    compose (ChainLevel.identity x) f = f := A.id_comp f

lemma d_compose {f : homComplex x y} {g : homComplex y z} (h : g ∈ (homComplex y z).G i) :
    (homComplex x z).d (compose f g) = compose f ((homComplex y z).d g) +
      sign ℂ i • (compose ((homComplex x y).d f) g) :=
  (A.comp ..).diff h f

@[simp] lemma add_left (f g : homComplex x y) (h : homComplex y z) :
    compose (f+g) h = compose f h + compose g h :=
  map_add ((A.comp ..).e h) f g

@[simp] lemma neg_left (f : homComplex x y) (h : homComplex y z) : compose (-f) h = - compose f h :=
  map_neg ((A.comp ..).e h) f

@[simp] lemma zero_left (h : homComplex y z) : compose (0:↥(homComplex x y)) h = 0 := map_zero _

@[simp] lemma add_right (f : homComplex x y) (g h : homComplex y z) :
    compose f (g+h) = compose f g + compose f h :=
  map_add ((A.comp (toObj x) (toObj y) (toObj z)).e.flip f) g h

@[simp] lemma neg_right (f : homComplex x y) (h : homComplex y z) :
    compose f (-h) = - compose f h :=
  map_neg ((A.comp (toObj x) (toObj y) (toObj z)).e.flip f) h

@[simp] lemma zero_right (h : homComplex x y) : compose h (0:↥(homComplex y z)) = 0 :=
  map_zero ((A.comp (toObj x) (toObj y) (toObj z)).e.flip h)

end ChainLevel
open ChainLevel
variable (A : DGCategory)

structure ChainShift where
 shiftObj (n : ℤ) : Objects A → Objects A
 hom (n : ℤ) (a) : homComplex a (shiftObj n a)
 inv (n : ℤ) (a) : homComplex (shiftObj n a) a
 hom_cycle n a : hom n a ∈ (homComplex a (shiftObj n a)).cx.cycles (-n, 0)
 inv_cycle n a : inv n a ∈ (homComplex (shiftObj n a) a).cx.cycles (n, 0)
 hom_inv n a : compose (hom n a) (inv n a) = ChainLevel.identity a
 inv_hom n a : compose (inv n a) (hom n a) = ChainLevel.identity (shiftObj n a)

namespace ChainShift
variable {A} (p : ChainShift A)

def toCohomologyShift : CohomologyShift A where
 shiftObj := p.shiftObj
 hom n a := ⟨_, Cochain.cl_G _ (x := p.hom n a) (p.hom_cycle n a).2 (p.hom_cycle n a).1⟩
 inv n a := ⟨_, Cochain.cl_G _ (x := p.inv n a) (p.inv_cycle n a).2 (p.inv_cycle n a).1⟩
 inv_hom n a := Cochain.cl_congr _ (p.inv_hom n a)
 hom_inv n a := Cochain.cl_congr _ (p.hom_inv n a)

end ChainShift

variable {A}

abbrev gradedClass {x y : Objects A} {i : Degree} (f : ↥((homComplex x y).cx.cycles i)) :
    Triangles.gradedHom x y i :=
  ⟨_, (homComplex x y).cl_G f.prop.2 f.prop.1⟩

abbrev cycleClass {x y : Objects A} (f : ↥((homComplex x y).cx.cycles 0)) : x⟶ y := gradedClass f

structure ConeData (A : DGCategory) (x y z : Objects A) (f : homComplex x y) where
 second : homComplex y z
 third : homComplex z x

 first_cycle : f ∈ (homComplex x y).cx.cycles 0
 second_cycle : second ∈ (homComplex y z).cx.cycles 0
 third_cycle : third ∈ (homComplex z x).cx.cycles step
 snd : homComplex z y
 inl : homComplex x z
 snd_degree : snd ∈ (homComplex z y).G 0
 inl_degree : inl ∈ (homComplex x z).G (-step)
 d_snd : (homComplex z y).d snd = - compose third f
 d_inl : (homComplex x z).d inl = compose f second
 inl_fst : compose inl third = ChainLevel.identity x
 inr_snd : compose second snd = ChainLevel.identity y
 inr_fst : compose second third = 0
 inl_snd : compose inl snd = 0
 total : compose snd second + compose third inl = ChainLevel.identity z

namespace ConeData
variable {A : DGCategory} (J : ChainShift A) {x y z : Objects A} {f : homComplex x y}
  (s : ConeData A x y z f)

abbrev hasShift (T : CohomologyShift A) : HasShift (Objects A) ℤ := hasShiftMk (Objects A) ℤ T.core

def triangle : @Triangle (Objects A) _ (hasShift J.toCohomologyShift) :=
 let b : x⟶y := cycleClass  ⟨f, s.first_cycle⟩
 let r : y⟶z := cycleClass ⟨s.second, s.second_cycle⟩
 letI : HasShift (Objects A) ℤ := hasShift J.toCohomologyShift
 let h : z⟶x⟦(1 : ℤ)⟧ := by
    let q : (homComplex z x)→ Prop := fun _ => True
    let t := compose s.third (J.hom 1 x)
    exact gradedClass (i := 0) (x := z) (y := J.shiftObj 1 x) ⟨t, (show step + (-1, 0) = 0 by rfl) ▸
        ⟨ChainLevel.compose_degree s.third_cycle.1 (J.hom_cycle ..).1, (A.comp ..).deriv_closed
          (J.hom_cycle ..).2 s.third_cycle.2⟩⟩
 Triangle.mk b r h

end ConeData

open _root_.CategoryTheory.Pretriangulated Limits

structure HasCones (A : DGCategory) extends ChainShift A where
 cone {x y : Objects A} (f : homComplex x y) : f ∈ (homComplex x y).cx.cycles 0 → ∃ z, Nonempty (ConeData A x y z f)
 zero : ∃ z : Objects A, ChainLevel.identity z = 0

def Distinguished (J : ChainShift A) (T : @Triangle (Objects A) _
      (ConeData.hasShift J.toCohomologyShift)) :
    Prop := by
 letI : HasShift (Objects A) ℤ := ConeData.hasShift J.toCohomologyShift
 exact ∃ (x y z : Objects A) (f : homComplex x y) (v : ConeData A x y z f),
   Nonempty (CategoryTheory.Iso T (v.triangle J))

end HomotopyCategory.Triangles
end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
  _root_.CategoryTheory.Pretriangulated
noncomputable section
open scoped Classical

open ChainLevel
variable {A : DGCategory} {i : Degree} {x y z d : Objects A}

namespace ConeData
variable (sT : ChainShift A)
variable {f : homComplex x y} (s : ConeData A x y z f)

lemma toTotal_mor₃ :
    toTotal (@Pretriangulated.Triangle.mor₃ (Objects A) _ (hasShift sT.toCohomologyShift)
        (s.triangle sT)) = totalComp ((homComplex z x).cl _ s.third_cycle.2)
      ((homComplex ..).cl _ (sT.hom_cycle ..).2) := by
 refine (homComplex z _).cl_congr ?_
 rfl

end ConeData

lemma exists_cycle_representative (m : x⟶y) :
    ∃ n : ↥((homComplex x y).cx.cycles 0), cycleClass n = m := by
 obtain ⟨t, h, e, f⟩ := (homComplex x y).surj_G ((show ↑(hom x y) from m).property)
 exact ⟨⟨t, h, e⟩, hom_ext f⟩

-- Two cocycles define the same class when their difference is a coboundary.
lemma gradedClass_eq_iff_boundary {v w : ↥((homComplex x y).cx.cycles i)} :
    gradedClass v = gradedClass w ↔ v.val-w.val ∈ (homComplex x y).cx.boundaries i := by
 let X := homComplex x y
 constructor
 · intro e
   have g := congrArg (fun n : Triangles.gradedHom x y i => n.val) e
   obtain ⟨t, h⟩ := ((homComplex x y).cl_eq v.prop.2 w.prop.2).1 g
   refine ⟨X.cx.proj (i-step) t, ?_, ?_⟩
   · exact ⟨_, rfl⟩
   have u := X.d_proj i t
   rw [h, X.cx.mem_component.mp (show v.val - w.val ∈ X.G i from (X.G i).sub_mem v.prop.1 w.prop.1)] at u; exact u.symm
 rintro ⟨t, h, p⟩; exact Subtype.ext (((homComplex x y).cl_eq ..).2 ⟨_, p⟩)

structure Homotopy (f : homComplex x y) (g : homComplex x y) (i : Degree := 0) where
  homotopy : homComplex x y
  deg : homotopy ∈ (homComplex x y).G (i-step)
  diff : (homComplex x y).d homotopy = f-g

lemma gradedClass_eq_iff_homotopy {v w : ↥((homComplex x y).cx.cycles i)} :
    gradedClass v = gradedClass w ↔ Nonempty (Homotopy v.val w.val i) := by
 rw [gradedClass_eq_iff_boundary]; constructor
 · rintro ⟨t, l, k⟩; exact ⟨⟨_, l, k⟩⟩
 rintro ⟨⟨t, l, k⟩⟩; exact ⟨_, l, k⟩

end

end OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles
