module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs
public import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# The total space of a diagram

For `F : T ⥤ C ⥤ AddCommGrpCat`, form the product over pairs
`(t : T, i : C)`. This has forward shifts and operators peeking
at individual components and applying a chart arrow. A homogeneous
map is precisely a saturated natural transformation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat CategoryTheory CategoryTheory.Limits Function

namespace BSD.P3.Patch

universe u
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F G H : T ⥤ C ⥤ AddCommGrpCat.{u}}
variable {d e : T}

open scoped Classical
open Space

namespace TotalAux

abbrev Group (F : T ⥤ C ⥤ AddCommGrpCat.{u}) : Type u :=
  ∀ t i, (F.obj t).obj i

def get (F : T ⥤ C ⥤ AddCommGrpCat) (t i) : Group F →+ (F.obj t).obj i where
  toFun x := x t i
  map_zero' := rfl
  map_add' _ _ := rfl

def put (F : T ⥤ C ⥤ AddCommGrpCat) (t i) : (F.obj t).obj i →+ Group F where
  toFun x := Pi.single t (Pi.single (M := fun j => ((F.obj t).obj j : Type _)) i x)
  map_zero' := by simp
  map_add' _ _ := by
    funext u j
    by_cases hu : u=t
    · subst u
      by_cases hj : j=i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    · simp [Pi.single_eq_of_ne hu]

variable {t u v : T} {i j : C}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
theorem here (x : (F.obj t).obj i) : put F t i x t i = x := by simp [put]

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
theorem there (x : (F.obj t).obj i) (h : ¬(u = t ∧ j = i)) : put F t i x u j = 0 := by
  by_cases hu : u = t
  · subst u
    simp [put, Pi.single_eq_of_ne (show j ≠ i from fun hj => h ⟨rfl,hj⟩)]
  · simp [put, Pi.single_eq_of_ne hu]

def run (f : Sat F G d) : Group F →+ Group G where
  toFun x u i := (f.app (u-d) u (by simp)).app i (x (u-d) i)
  map_zero' := by ext; exact map_zero _
  map_add' x y := by ext; exact map_add _ _ _

theorem read (f : Sat F G d) (x : Group F) (h : t+d = u) (i : C) :
    run f x u i = (f.app t u h.le).app i (x t i) := by
  obtain rfl : t = u-d := eq_sub_iff_add_eq.mpr h
  rfl

omit [IsOrderedAddMonoid T] in
theorem ext {x y : Group F} (d : T) (h : ∀ t i, x (t+d) i = y (t+d) i) : x = y := by
  funext u i
  rw [← sub_add_cancel u d]; exact h _ i


theorem run_put (f : Sat F G d) (x : (F.obj t).obj i) (h : t+d = u) :
    run f (put F t i x) = put G u i ((f.app t u h.le).app i x) := by
  subst u
  apply ext d
  intro a j
  rw [read f _ rfl]
  by_cases ha : a=t ∧ j=i
  · obtain ⟨rfl,rfl⟩ := ha; rw [here, here]
  · rw [there x ha, map_zero, there _ (by simpa using ha)]

def inspect (F : T ⥤ C ⥤ AddCommGrpCat) (h : i ≤ j) (t : T) : Group F →+ Group F :=
  (put F t j).comp (((F.obj t).map (homOfLE h)).hom.comp (get F t i))

theorem run_inspect (f : Sat F G d) (h : i ≤ j) (t) (x : Group F) :
    run f (inspect F h t x) = inspect G h (t+d) (run f x) := by
  change run f (put F t j (((F.obj t).map (homOfLE h)) (x t i))) =
    put G _ j (((G.obj _).map (homOfLE h)) (run f x _ i))
  rw [run_put f _ rfl, read f _ rfl, ← ConcreteCategory.comp_apply,
    (f.app _ _ _).naturality, ConcreteCategory.comp_apply]

def move (F : T ⥤ C ⥤ AddCommGrpCat) (a : Cut T) : Group F →+ Group F :=
  run ((Sat.id F).relax a.2)


variable (a b : Cut T)

theorem get_move (x : Group F) (h : t+a = u) (i) :
    move F a x u i =
      (F.map (homOfLE ((le_add_of_nonneg_right a.2).trans h.le))).app i (x t i) :=
  read _ x h i

theorem move_zero (x : Group F) : move F 0 x = x := by
  funext t i
  rw [get_move _ _ (add_zero t)]
  simp

theorem move_add (x : Group F) : move F (a+b) x = move F a (move F b x) := by
  refine ext (a+b : Cut T) ?_
  intro t i
  have h : (t+b)+a = t + (a+b : Cut T) := by change _ = t + (a.val+b); abel
  rw [get_move _ _ rfl, get_move _ _ h, get_move _ _ rfl,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← F.map_comp]
  rfl

theorem run_move (f : Sat F G d) (x : Group F) :
    run f (move F a x) = move G a (run f x) := by
  refine ext (d+a) ?_
  intro t i
  rw [read f _ (show t+a+d = t+(d+a) by abel), get_move _ _ rfl,
    get_move _ _ (add_assoc t d _), read f _ rfl,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, f.pre,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, f.post]

end TotalAux


/-- Total space of an abelian-group valued diagram. As a type, this is
definitionally the product of its components; see `readAt` to evaluate. -/
def total (F : T ⥤ C ⥤ AddCommGrpCat.{u}) : Space.{u} C T where
  carrier := TotalAux.Group F
  shift' := TotalAux.move F
  peek := TotalAux.inspect F
  shift_zero' := TotalAux.move_zero
  shift_add' := TotalAux.move_add
  shift_peek' _ _ _ h t x := TotalAux.run_inspect _ h t x

variable {t u v : T} {i j : C}

/-- Projection to one component. -/
def readAt (F : T ⥤ C ⥤ AddCommGrpCat) (t : T) (i : C) : total F →+ (F.obj t).obj i :=
  TotalAux.get F t i

/-- Inclusion of one component. -/
def writeAt (F : T ⥤ C ⥤ AddCommGrpCat) (t : T) (i : C) : (F.obj t).obj i →+ total F :=
  TotalAux.put F t i

@[simp] theorem readAt_writeAt (x : (F.obj t).obj i) :
    readAt F t i (writeAt F t i x) = x := TotalAux.here _

theorem readAt_writeAt_ne (x : (F.obj t).obj i) (h : ¬(u=t ∧ j=i)) :
    readAt F u j (writeAt F t i x) = 0 := TotalAux.there _ h

theorem surjective_readAt (F : T ⥤ C ⥤ AddCommGrpCat) (t : T) (i : C) :
    Surjective (readAt F t i) := fun _ => ⟨_,readAt_writeAt _⟩

theorem injective_writeAt (F : T ⥤ C ⥤ AddCommGrpCat) (t : T) (i : C) :
    Injective (writeAt F t i) := LeftInverse.injective readAt_writeAt


theorem total_ext {x y : total F} (h : ∀ t i, readAt F t i x = readAt F t i y) : x = y :=
  funext fun _ => funext fun _ => h _ _

theorem total_ext_add (d : T) {x y : total F}
    (h : ∀ t i, readAt F (t+d) i x = readAt F (t+d) i y) : x = y :=
  TotalAux.ext d h

/-- Pack all components. -/
def pack (F : T ⥤ C ⥤ AddCommGrpCat) (x : ∀ t i, (F.obj t).obj i) : total F := x

@[simp] theorem readAt_pack (x : ∀ t i, (F.obj t).obj i) (t i) :
    readAt F t i (pack F x) = x t i := rfl

theorem peek_total (h : i ≤ j) (t) (x : total F) :
    (total F).peek h t x =
      writeAt F t j ((F.obj t).map (homOfLE h) (readAt F t i x)) := rfl

theorem peek_total_self (i t) (x : total F) :
    (total F).peek (le_refl i) t x = writeAt F t i (readAt F t i x) := by
  simp [peek_total]

theorem readAt_shift (a : Cut T) (x : total F) (h : t+a=u) (i) :
    readAt F u i ((total F).shift a x) =
      (F.map (homOfLE ((le_add_of_nonneg_right a.2).trans h.le))).app i (readAt F t i x) :=
  TotalAux.get_move a x h i

theorem shift_writeAt (a : Cut T) (x : (F.obj t).obj i) (h : t+a=u) :
    (total F).shift a (writeAt F t i x) =
    writeAt F u i ((F.map (homOfLE ((le_add_of_nonneg_right a.2).trans h.le))).app i x) :=
  TotalAux.run_put _ x h


/-- Action of a saturated map. -/
def totalMap : Sat F G d →+ Map (total F) (total G) where
  toFun f := Map.of (TotalAux.run f) (fun a x => TotalAux.run_move a f x)
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem degree_totalMap (f : Sat F G d) : (totalMap f).Degree d :=
  fun _ _ => TotalAux.run_inspect f

theorem readAt_totalMap (f : Sat F G d) (x : total F) (h : t+d = u) (i) :
    readAt G u i (totalMap f x) = (f.app t u h.le).app i (readAt F t i x) :=
  TotalAux.read f x h i

theorem totalMap_writeAt (f : Sat F G d) (x : (F.obj t).obj i) (h : t+d=u) :
    totalMap f (writeAt F t i x) = writeAt G u i ((f.app t u h.le).app i x) :=
  TotalAux.run_put f x h

theorem injective_totalMap : Injective (totalMap (F:=F) (G:=G) (d:=d)) := by
  intro f g he
  apply Sat.ext'
  intro t
  ext i x
  obtain ⟨x,rfl⟩ := surjective_readAt F t i x
  rw [← readAt_totalMap _ _ rfl, ← readAt_totalMap _ _ rfl, he]

@[simp] theorem totalMap_id (F : T ⥤ C ⥤ AddCommGrpCat) :
    totalMap (Sat.id F) = Map.id _ :=
  Map.ext (TotalAux.move_zero (F := F))

theorem totalMap_comp (f : Sat F G d) (g : Sat G H e) :
    totalMap (f.comp g) = (totalMap g).comp (totalMap f) := by
  ext x
  apply total_ext_add (d+e)
  intro t i

  rw [readAt_totalMap _ _ rfl, Map.comp_apply, readAt_totalMap _ _ (add_assoc t d e),
    readAt_totalMap _ _ rfl]
  rfl

theorem totalMap_relax (f : Sat F G d) (h : d ≤ e) :
    totalMap (f.relax h) = ((total G).shift (Cut.ofLE h)).comp (totalMap f) := by
  ext x
  apply total_ext_add e
  intro t i
  have h' : t+d+(Cut.ofLE h : T) = t+e := by simp [add_assoc]
  rw [readAt_totalMap _ _ rfl, Map.comp_apply, readAt_shift _ _ h',
    readAt_totalMap _ _ rfl, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, f.post]
  rfl

@[simp] theorem totalMap_inc (F : T ⥤ C ⥤ AddCommGrpCat) (a : Cut T) :
    totalMap ((Sat.id F).relax a.2) = (total F).shift a := rfl


/-- Action of an ordinary natural transformation. -/
def totalNat : (F ⟶ G) →+ Map (total F) (total G) where
  toFun f := totalMap (Sat.ofNat f)
  map_zero' := by rw [show Sat.ofNat 0 = (0 : Sat F G 0) by ext; simp]; exact map_zero _
  map_add' f g := by
    rw [show Sat.ofNat (f+g) = Sat.ofNat f + Sat.ofNat g by
      apply Sat.ext; intros; simp [Preadditive.add_comp]]
    exact map_add _ _ _

@[simp] theorem totalMap_ofNat (f : F ⟶ G) :
    totalMap (Sat.ofNat f) = totalNat f := rfl

@[simp] theorem totalNat_nat (f : Sat F G 0) :
    totalNat f.nat = totalMap f := by rw [← totalMap_ofNat, Sat.ofNat_nat]

theorem degree_totalNat (f : F ⟶ G) : (totalNat f).Degree 0 :=
  degree_totalMap _

theorem injective_totalNat : Injective (totalNat (F := F) (G := G)) := by
  intro f g h
  rw [← totalMap_ofNat, ← totalMap_ofNat] at h
  simpa using congrArg Sat.nat (injective_totalMap h)

@[simp] theorem readAt_totalNat (f : F ⟶ G) (x : total F) (t i) :
    readAt G t i (totalNat f x) = (f.app t).app i (readAt F t i x) := by
  rw [← totalMap_ofNat, readAt_totalMap _ _ (add_zero t)]
  simp

@[simp] theorem totalNat_writeAt (f : F ⟶ G) (x : (F.obj t).obj i) :
    totalNat f (writeAt F t i x) = writeAt G t i ((f.app t).app i x) := by
  rw [← totalMap_ofNat, totalMap_writeAt _ _ (add_zero t)]
  simp


@[simp] theorem totalNat_id (F : T ⥤ C ⥤ AddCommGrpCat) :
    totalNat (𝟙 F) = Map.id _ := by
  ext x
  apply total_ext
  simp

theorem totalNat_comp (f : F ⟶ G) (g : G ⟶ H) :
    totalNat (f ≫ g) = (totalNat g).comp (totalNat f) := by
  ext x
  apply total_ext
  simp

theorem totalMap_append (f : Sat F G d) (g : G ⟶ H) :
    totalMap (f.append g) = (totalNat g).comp (totalMap f) := by
  ext x
  apply total_ext_add d
  intro t i
  rw [readAt_totalMap _ _ rfl, Map.comp_apply, readAt_totalNat, readAt_totalMap _ _ rfl]
  rfl

theorem totalMap_prepend (g : Sat G H d) (f : F ⟶ G) :
    totalMap (g.prepend f) = (totalMap g).comp (totalNat f) := by
  ext x
  apply total_ext_add d
  intro t i
  rw [readAt_totalMap _ _ rfl, Map.comp_apply, readAt_totalMap _ _ rfl, readAt_totalNat]
  rfl


section Inverse

variable (f : Map (total F) (total G)) (hf : f.Degree d)

def atComp (t : T) (i : C) : (F.obj t).obj i ⟶ (G.obj (t+d)).obj i :=
  AddCommGrpCat.ofHom ((readAt G _ i).comp (f.toAddMonoidHom.comp (writeAt F t i)))

include hf in
theorem atComp_readAt (x : total F) (t i) :
    atComp (d:=d) f t i (readAt F t i x) = readAt G _ i (f x) := by
  change readAt G _ i (f (writeAt F t i (readAt F t i x))) = _
  rw [← peek_total_self, hf, peek_total_self, readAt_writeAt]

def atGrade (hf : f.Degree d) (t : T) : F.obj t ⟶ G.obj (t+d) where
  app i := atComp f t i
  naturality i j g := by
    ext x
    obtain ⟨x,rfl⟩ := surjective_readAt F t i x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, atComp_readAt f hf]
    change readAt G (t+d) j (f ((total F).peek g.le t x)) = _
    rw [hf, peek_total, readAt_writeAt]
    rfl


theorem atGrade_nat (g : t ⟶ u) :
    F.map g ≫ atGrade f hf u =
      atGrade f hf t ≫ G.map (homOfLE (add_le_add_left g.le d)) := by
  ext i x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, atGrade]
  let a := Cut.ofLE g.le
  have h : t+a=u := by simp [a]
  have hd : t+d+a=u+d := by rw [add_right_comm, h]
  obtain ⟨x,rfl⟩ := surjective_readAt F t i x
  rw [atComp_readAt f hf, ← readAt_shift _ _ hd]
  have h' := readAt_shift a x h i
  change _ = (F.map g).app i _ at h'
  rw [← h', atComp_readAt f hf, f.map_shift]

/-- Recover the saturated map from the homogeneous map on total spaces. -/
def ofTotalMap (hf : f.Degree d) : Sat F G d :=
  Sat.ofAsNat { app := atGrade f hf, naturality := fun _ _ => atGrade_nat f hf }

@[simp] theorem totalMap_ofTotalMap : totalMap (ofTotalMap f hf) = f := by
  ext x
  apply total_ext_add d
  intro t i
  rw [readAt_totalMap _ _ rfl]
  change (atGrade f hf t ≫ G.map (𝟙 _)).app i (readAt F t i x) = _
  rw [G.map_id, Category.comp_id]
  exact atComp_readAt f hf x t i

end Inverse

/-- Recover the natural transformation from a homogeneous map of degree zero. -/
def ofTotalNat (f : Map (total F) (total G)) (hf : f.Degree 0) : F ⟶ G :=
  (ofTotalMap f hf).nat

@[simp] theorem totalNat_ofTotalNat (f : Map (total F) (total G)) (hf : f.Degree 0) :
    totalNat (ofTotalNat f hf) = f := by simp [ofTotalNat]

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
