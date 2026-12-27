module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Total
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Total space at a test

Typically our target is the universal abelian realization of a category of
projectives (`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj P`). Then we use evaluations as tests, jointly
detecting saturated-map equations and exactness. It is useful to allow more
general tests too, e.g., in external comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat CategoryTheory CategoryTheory.Limits Function

namespace BSD.P3.Patch

universe u
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {D : Type*} [Category* D]
variable {F G H : T ⥤ C ⥤ D}
variable {d e : T}

open scoped Classical
open Space


open Functor

variable (F) in
def testDiagram (r : D ⥤ AddCommGrpCat) : T ⥤ C ⥤ AddCommGrpCat :=
  F ⋙ (whiskeringRight _ _ _).obj r

variable (F) in
/-- Total space after applying the test `r`. -/
def test (r : D ⥤ AddCommGrpCat) : Space C T :=
  total (testDiagram F r)

variable {t u : T} {i j : C}

section
variable (F) (r : D ⥤ AddCommGrpCat.{u})

def testRead (t i) : test F r →+ r.obj ((F.obj t).obj i) :=
  readAt (testDiagram F r) t i

def testWrite (t i) : r.obj ((F.obj t).obj i) →+ test F r :=
  writeAt (testDiagram F r) t i

def testPack (x : ∀ t i, r.obj ((F.obj t).obj i)) : test F r := x

@[simp] theorem testRead_write (t i) (x) :
    testRead F r t i (testWrite F r t i x) = x :=
  readAt_writeAt (F := testDiagram F r) _


theorem testRead_write_ne (x) (h : ¬(u=t ∧ j=i)) :
    testRead F r u j (testWrite F r t i x) = 0 :=
  readAt_writeAt_ne (F := testDiagram F r) x h

@[simp] theorem testRead_pack (t i) (x) :
    testRead F r t i (testPack F r x) = x t i := rfl

theorem testRead_surjective (t i) : Surjective (testRead F r t i) :=
  fun _ => ⟨_, testRead_write F r t i _⟩

theorem testWrite_injective (t i) : Injective (testWrite F r t i) :=
  LeftInverse.injective (testRead_write F r t i)

variable {F r}

theorem test_ext {x y : test F r} (h : ∀ t i, testRead F r t i x = testRead F r t i y) :
    x = y := funext fun _ => funext fun _ => h _ _

theorem test_ext_add (d : T) {x y : test F r}
    (h : ∀ t i, testRead F r (t+d) i x = testRead F r (t+d) i y) : x = y :=
  total_ext_add (F := testDiagram F r) d h

theorem testRead_shift (a : Cut T) (x : test F r) (h : t+a=u) (i) :
    testRead F r u i ((test F r).shift a x) =
      r.map ((F.map (homOfLE ((le_add_of_nonneg_right a.2).trans h.le))).app i)
        (testRead F r t i x) :=
  readAt_shift (F := testDiagram F r) a x h i

theorem test_peek (h : i ≤ j) (t) (x : test F r) :
    (test F r).peek h t x =
      testWrite F r t j (r.map ((F.obj t).map (homOfLE h)) (testRead F r t i x)) := rfl
end


def testSat (f : Sat F G d) (r : D ⥤ AddCommGrpCat) :
    Sat (testDiagram F r) (testDiagram G r) d :=
  f.map ((whiskeringRight _ _ _).obj r)

/-- Test a saturated map. -/
def testMap (f : Sat F G d) (r : D ⥤ AddCommGrpCat) :
    Map (test F r) (test G r) :=
  totalMap (testSat f r)

/-- Test an ordinary natural transformation. -/
def testNat (f : F ⟶ G) (r : D ⥤ AddCommGrpCat) :
    Map (test F r) (test G r) :=
  testMap (Sat.ofNat f) r

theorem degree_testMap (f : Sat F G d) (r : D ⥤ AddCommGrpCat) : (testMap f r).Degree d :=
  degree_totalMap (testSat f r)

theorem degree_testNat (f : F ⟶ G) (r : D ⥤ AddCommGrpCat) : (testNat f r).Degree 0 :=
  degree_testMap _ _

variable {r : D ⥤ AddCommGrpCat.{u}}

theorem testRead_map (f : Sat F G d) (x : test F r) (h : t+d=u) (i) :
    testRead G r u i (testMap f r x) =
      r.map ((f.app t u h.le).app i) (testRead F r t i x) :=
  readAt_totalMap (testSat f r) x h i

@[simp] theorem testRead_nat (f : F ⟶ G) (x : test F r) (t i) :
    testRead G r t i (testNat f r x) = r.map ((f.app t).app i) (testRead F r t i x) := by
  rw [testNat, testRead_map _ _ (add_zero t)]
  simp


theorem testMap_write (f : Sat F G d) (x : r.obj ((F.obj t).obj i)) (h : t+d=u) :
    testMap f r (testWrite F r t i x) = testWrite G r u i (r.map ((f.app t u h.le).app i) x) :=
  totalMap_writeAt (testSat f r) x h

@[simp] theorem testNat_write (f : F ⟶ G) (x : r.obj ((F.obj t).obj i)) :
    testNat f r (testWrite F r t i x) = testWrite G r t i (r.map ((f.app t).app i) x) := by
  rw [testNat, testMap_write _ _ (add_zero t)]
  simp

@[simp] theorem testMap_id (F : T ⥤ C ⥤ D) (r : D ⥤ AddCommGrpCat) :
    testMap (Sat.id F) r = Map.id _ :=
  totalMap_id _

theorem testMap_comp (f : Sat F G d) (g : Sat G H e) (r : D ⥤ AddCommGrpCat) :
    testMap (f.comp g) r = (testMap g r).comp (testMap f r) := by
  ext x
  apply test_ext_add (d+e)
  intro t i
  rw [testRead_map _ _ rfl, Map.comp_apply, testRead_map _ _ (add_assoc t d e), testRead_map _ _ rfl]
  simp

theorem testMap_relax (f : Sat F G d) (h : d ≤ e) (r : D ⥤ AddCommGrpCat) :
    testMap (f.relax h) r = ((test G r).shift (Cut.ofLE h)).comp (testMap f r) :=
  totalMap_relax (testSat f r) h

theorem testMap_inc (F : T ⥤ C ⥤ D) (a : Cut T) (r : D ⥤ AddCommGrpCat) :
    testMap ((Sat.id F).relax a.2) r = (test F r).shift a := rfl


@[simp] theorem testNat_id (F : T ⥤ C ⥤ D) (r : D ⥤ AddCommGrpCat) :
    testNat (𝟙 F) r = Map.id _ := by
  ext x
  apply test_ext
  simp

theorem testNat_comp (f : F ⟶ G) (g : G ⟶ H) (r : D ⥤ AddCommGrpCat) :
    testNat (f ≫ g) r = (testNat g r).comp (testNat f r) := by
  ext x
  apply test_ext
  simp

@[simp] theorem testMap_ofNat (f : F ⟶ G) (r : D ⥤ AddCommGrpCat) :
    testMap (Sat.ofNat f) r = testNat f r := rfl

@[simp] theorem testNat_nat (f : Sat F G 0) (r : D ⥤ AddCommGrpCat) :
    testNat f.nat r = testMap f r := by rw [testNat, Sat.ofNat_nat]

theorem testMap_append (f : Sat F G d) (g : G ⟶ H) (r : D ⥤ AddCommGrpCat) :
    testMap (f.append g) r = (testNat g r).comp (testMap f r) := by
  ext x
  apply test_ext_add d
  intro t i
  rw [testRead_map _ _ rfl, Map.comp_apply, testRead_nat, testRead_map _ _ rfl]
  simp

theorem testMap_prepend (g : Sat G H d) (f : F ⟶ G) (r : D ⥤ AddCommGrpCat) :
    testMap (g.prepend f) r = (testMap g r).comp (testNat f r) := by
  ext x
  apply test_ext_add d
  intro t i
  rw [testRead_map _ _ rfl, Map.comp_apply, testRead_map _ _ rfl, testRead_nat]
  simp


variable (F)

/-- A morphism between tests. -/
def testLE {r s : D ⥤ AddCommGrpCat} (h : r ⟶ s) :
    Map (test F r) (test F s) :=
  totalNat (F := testDiagram F r) (G := testDiagram F s)
    (whiskerLeft F ((whiskeringRight _ _ _).map h))

theorem degree_testLE {s} (h : r ⟶ s) : (testLE F h).Degree 0 :=
  degree_totalNat _

variable {F} {s : D ⥤ AddCommGrpCat.{u}}

@[simp] theorem testRead_le (h : r ⟶ s) (x : test F r) (t i) :
    testRead F s t i (testLE F h x) = h.app _ (testRead F r t i x) :=
  readAt_totalNat (F := testDiagram F r) (G := testDiagram F s) _ x t i

@[simp] theorem testLE_write (h : r ⟶ s) (x : r.obj ((F.obj t).obj i)) :
    testLE F h (testWrite F r t i x) = testWrite F s t i (h.app _ x) :=
  totalNat_writeAt (F := testDiagram F r) (G := testDiagram F s) _ x

variable (F r) in
@[simp] theorem testLE_id : testLE F (𝟙 r) = Map.id _ := by
  ext x
  apply test_ext
  simp

variable (F) in
theorem testLE_comp {q} (h : r ⟶ s) (k : s ⟶ q) :
    testLE F (h ≫ k) = (testLE F k).comp (testLE F h) := by
  ext x
  apply test_ext
  simp


theorem testMap_le (f : Sat F G d) (h : r ⟶ s) (x) :
    testMap f s (testLE F h x) = testLE G h (testMap f r x) := by
  apply test_ext_add d
  intro t i
  rw [testRead_map _ _ rfl, testRead_le, testRead_le, testRead_map _ _ rfl,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h.naturality]

theorem testNat_le (f : F ⟶ G) (h : r ⟶ s) (x) :
    testNat f s (testLE F h x) = testLE G h (testNat f r x) :=
  testMap_le _ h x

section

variable (F)

@[simp] theorem testLE_zero : testLE F (0 : r ⟶ s) = 0 := by
  ext x
  apply test_ext
  simp

theorem testLE_add (h k : r ⟶ s) :
    testLE F (h+k) = testLE F h + testLE F k := by
  ext x
  apply test_ext
  intro t i
  rw [testRead_le, Map.add_apply, _root_.map_add, testRead_le, testRead_le]
  rfl

def testLEAdd : (r ⟶ s) →+ Map (test F r) (test F s) where
  toFun := testLE F
  map_zero' := testLE_zero F
  map_add' := testLE_add F

@[simp] theorem testLEAdd_apply (h : r ⟶ s) : testLEAdd F h = testLE F h := rfl

end


variable [Preadditive D]

@[simp] theorem testMap_zero (r : D ⥤ AddCommGrpCat) [r.Additive] :
    testMap (0 : Sat F G d) r = 0 := by
  ext x
  apply test_ext_add d
  intro t i
  rw [testRead_map _ _ rfl]
  simp

theorem testMap_add (f g : Sat F G d) (r : D ⥤ AddCommGrpCat) [r.Additive] :
    testMap (f+g) r = testMap f r + testMap g r := by
  ext x
  apply test_ext_add d
  intro t i
  rw [testRead_map _ _ rfl, Map.add_apply, _root_.map_add, testRead_map _ _ rfl,
    testRead_map _ _ rfl, Sat.add_app, NatTrans.app_add, Functor.map_add]
  rfl

@[simp] theorem testNat_zero (r : D ⥤ AddCommGrpCat) [r.Additive] :
    testNat (0 : F ⟶ G) r = 0 := by
  ext x
  apply test_ext
  simp

theorem testNat_add (f g : F ⟶ G) (r : D ⥤ AddCommGrpCat) [r.Additive] :
    testNat (f+g) r = testNat f r + testNat g r := by
  ext x
  apply test_ext
  intro t i
  rw [testRead_nat, Map.add_apply, _root_.map_add, testRead_nat, testRead_nat,
    NatTrans.app_add, NatTrans.app_add, Functor.map_add]
  rfl


variable (r) [r.Additive]

def testMapAdd : Sat F G d →+ Map (test F r) (test G r) where
  toFun f := testMap f r
  map_zero' := testMap_zero r
  map_add' _ _ := testMap_add _ _ r

@[simp] theorem testMapAdd_apply (f : Sat F G d) : testMapAdd r f = testMap f r := rfl

def testNatAdd : (F ⟶ G) →+ Map (test F r) (test G r) where
  toFun f := testNat f r
  map_zero' := testNat_zero r
  map_add' _ _ := testNat_add _ _ r

@[simp] theorem testNatAdd_apply (f : F ⟶ G) : testNatAdd r f = testNat f r := rfl

variable (F) in
def testEnd : End F →+* Map (test F r) (test F r) where
  __ := testNatAdd r
  map_one' := testNat_id F r
  map_mul' _ _ := testNat_comp _ _ r

@[simp] theorem testEnd_apply (f : End F) : testEnd F r f = testNat f r := rfl

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
