module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestExact

/-!
# Matrix recovery from total spaces at the universal tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function

namespace BSD.P3.Patch

universe u
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P]
variable {F G H : T ⥤ C ⥤ Obj P}
variable {d e : T}

open scoped Classical
open Space


def evalMap {r s : TestAb P} (h : r ⟶ s) : Obj.eval r ⟶ Obj.eval s where
  app A := A.obj.map h
  naturality _ _ f := (f.hom.naturality h).symm

@[simp] theorem evalMap_app {r s : TestAb P} (h : r ⟶ s) (A : Obj P) :
    (evalMap h).app A = A.obj.map h := rfl

section

variable {A B E : Obj P}

theorem eq_zero_iff_eval (f : A ⟶ B) :
    f = 0 ↔ ∀ r, (Obj.eval r).map f = 0 := by
  constructor
  · rintro rfl r; exact (Obj.eval r).map_zero _ _
  · intro h
    ext r : 3
    exact h r

theorem exactPair_iff_eval (f : A ⟶ B) (g : B ⟶ E) :
    ExactPair f g ↔ ∀ r, ExactPair ((Obj.eval r).map f) ((Obj.eval r).map g) :=
  ⟨fun h _ => h.map _, fun h =>
    (exactPair_map_iff (AdditiveFunctor.forget _ _)).mp (.of_app h)⟩


theorem mono_iff_eval (f : A ⟶ B) : Mono f ↔ ∀ r, Mono ((Obj.eval r).map f) :=
  ⟨fun _ _ => inferInstance, fun h =>
    (AdditiveFunctor.forget _ _).mono_of_mono_map ((NatTrans.mono_iff_mono_app _).mpr h)⟩

theorem epi_iff_eval (f : A ⟶ B) : Epi f ↔ ∀ r, Epi ((Obj.eval r).map f) :=
  ⟨fun _ _ => inferInstance, fun h =>
    (AdditiveFunctor.forget _ _).epi_of_epi_map ((NatTrans.epi_iff_epi_app _).mpr h)⟩

end

theorem exactPair_iff_test (f : F ⟶ G) (g : G ⟶ H) :
    ExactPair f g ↔ ∀ r, Exact (testNat f (Obj.eval r)) (testNat g (Obj.eval r)) := by
  refine ⟨fun h _ => exact_testNat _ h, ?_⟩
  intro h
  exact .of_app fun t => .of_app fun i => (exactPair_iff_eval _ _).mpr fun r =>
    (exact_testNat_iff ..).mp (h r) t i

theorem mono_iff_test (f : F ⟶ G) :
    Mono f ↔ ∀ r, Injective (testNat f (Obj.eval r)) := by
  refine ⟨fun _ _ => injective_testNat .., ?_⟩
  intro h
  exact (NatTrans.mono_iff_mono_app _).mpr fun t =>
    (NatTrans.mono_iff_mono_app _).mpr fun i => (mono_iff_eval _).mpr fun r =>
      (injective_testNat_iff ..).mp (h r) t i


theorem epi_iff_test (f : F ⟶ G) :
    Epi f ↔ ∀ r, Surjective (testNat f (Obj.eval r)) := by
  refine ⟨fun _ _ => surjective_testNat _ _, ?_⟩
  intro h
  exact (NatTrans.epi_iff_epi_app _).mpr fun t =>
    (NatTrans.epi_iff_epi_app _).mpr fun i => (epi_iff_eval _).mpr fun r =>
      (surjective_testNat_iff ..).mp (h r) t i

theorem isIso_iff_test (f : F ⟶ G) :
    IsIso f ↔ ∀ r, Bijective (testNat f (Obj.eval r)) := by
  refine ⟨fun _ _ => bijective_testNat .., fun h => ?_⟩
  have := (mono_iff_test f).mpr fun r => (h r).1
  have := (epi_iff_test f).mpr fun r => (h r).2
  exact isIso_of_mono_of_epi _

theorem reg_iff_test (F : T ⥤ C ⥤ Obj P) (a : Cut T) :
    QSlot.Reg F a ↔ ∀ r, Injective ((test F (Obj.eval r)).shift a) :=
  ⟨fun h _ => injective_test_shift _ _ _ h, fun h t =>
    (NatTrans.mono_iff_mono_app _).mpr fun i => (mono_iff_eval _).mpr fun r =>
      (injective_test_shift_iff ..).mp (h r) t i⟩

theorem killed_iff_test (F : T ⥤ C ⥤ Obj P) (a : Cut T) :
    QSlot.Killed F a ↔ ∀ r, (test F (Obj.eval r)).shift a = 0 := by
  refine ⟨fun h _ => test_shift_zero _ _ _ h, fun h t => ?_⟩
  ext i : 2
  exact (eq_zero_iff_eval _).mpr fun r => (test_shift_zero_iff ..).mp (h r) t i


theorem testMap_ext {f g : Sat F G d} (h : ∀ r, testMap f (Obj.eval r) = testMap g (Obj.eval r)) :
    f = g := by
  apply Sat.ext
  intro t u he
  ext i r : 5
  exact congrArg (fun k => (k.app t u he).app i)
    (injective_totalMap (show totalMap (testSat f (Obj.eval r)) =
      totalMap (testSat g (Obj.eval r)) from h r))

theorem testNat_ext {f g : F ⟶ G} (h : ∀ r, testNat f (Obj.eval r) = testNat g (Obj.eval r)) :
    f = g := by
  simpa using congrArg Sat.nat (show Sat.ofNat f = Sat.ofNat g from testMap_ext h)

/-- A test family has a degree if it is homogeneous and natural. -/
structure TestDegree (f : ∀ r, Map (test F (Obj.eval r)) (test G (Obj.eval r))) (d : T) : Prop where
  degree (r) : (f r).Degree d
  natural {r s} (h : r ⟶ s) (x) :
    f s (testLE F (evalMap h) x) = testLE G (evalMap h) (f r x)

theorem testDegree_map (f : Sat F G d) :
    TestDegree (fun r => testMap f (Obj.eval r)) d :=
  ⟨fun _ => degree_testMap .., fun _ => testMap_le _ _⟩

theorem testDegree_nat (f : F ⟶ G) :
    TestDegree (fun r => testNat f (Obj.eval r)) 0 :=
  testDegree_map _


namespace TestDegree
variable {f : ∀ r, Map (test F (Obj.eval r)) (test G (Obj.eval r))}

def cell (hf : TestDegree f d) (t : T) (i : C) :
    (F.obj t).obj i ⟶ (G.obj (t+d)).obj i where
  hom := {
    app r := atComp (f r) t i
    naturality := by
      intro r s h
      ext x
      change testRead G (Obj.eval s) _ i
        (f s (testWrite F (Obj.eval s) t i ((evalMap h).app _ x))) =
        (evalMap h).app _ (testRead G (Obj.eval r) _ i (f r (testWrite F (Obj.eval r) t i x)))
      rw [← testLE_write, hf.natural, testRead_le] }

def grade (hf : TestDegree f d) (t : T) : F.obj t ⟶ G.obj (t+d) where
  app := hf.cell t
  naturality := by
    intro i j g
    ext r : 3
    exact (atGrade (f r) (hf.degree r) t).naturality g


end TestDegree

/-- Recover a saturated map from its action at the universal tests. -/
def ofTestMap (f : ∀ r, Map (test F (Obj.eval r)) (test G (Obj.eval r))) (hf : TestDegree f d) :
    Sat F G d := Sat.ofAsNat {
  app := hf.grade
  naturality := by
    intro t u h
    ext i r : 5
    exact congrArg (fun g => g.app i) (atGrade_nat (f r) (hf.degree r) h) }

@[simp] theorem testMap_ofTestMap
    (f : ∀ r, Map (test F (Obj.eval r)) (test G (Obj.eval r))) (hf : TestDegree f d) (r) :
    testMap (ofTestMap f hf) (Obj.eval r) = f r :=
  totalMap_ofTotalMap _ (hf.degree r)

def ofTestNat (f : ∀ r, Map (test F (Obj.eval r)) (test G (Obj.eval r))) (hf : TestDegree f 0) :
    F ⟶ G := (ofTestMap f hf).nat

@[simp] theorem testNat_ofTestNat
    (f : ∀ r, Map (test F (Obj.eval r)) (test G (Obj.eval r))) (hf : TestDegree f 0) (r) :
    testNat (ofTestNat f hf) (Obj.eval r) = f r := by simp [ofTestNat]


namespace TestDegree

variable {f : ∀ r, Map (test F (Obj.eval r)) (test G (Obj.eval r))}
variable {g : ∀ r, Map (test G (Obj.eval r)) (test H (Obj.eval r))}

theorem comp (hg : TestDegree g e) (hf : TestDegree f d) :
    TestDegree (fun r => (g r).comp (f r)) (d+e) where
  degree r := (hg.degree r).comp (hf.degree r)
  natural h x := by rw [Map.comp_apply, Map.comp_apply, hf.natural, hg.natural]

theorem cancel_injective (hg : TestDegree g e) (hi : ∀ r, Injective (g r))
    (h : TestDegree (fun r => (g r).comp (f r)) (d+e)) : TestDegree f d where
  degree r := (hg.degree r).cancel_injective (hi r) (h.degree r)
  natural {r s} k x := by
    apply hi s
    rw [hg.natural]
    exact h.natural k x

theorem cancel_surjective (hf : TestDegree f d) (hs : ∀ r, Surjective (f r))
    (h : TestDegree (fun r => (g r).comp (f r)) (d+e)) : TestDegree g e where
  degree r := (hf.degree r).cancel_surjective (hs r) (h.degree r)
  natural {r s} k x := by
    obtain ⟨x,rfl⟩ := hs r x
    rw [← hf.natural]
    exact h.natural k x

theorem inverse (hf : TestDegree f d) (h : ∀ r, Bijective (f r)) :
    TestDegree (fun r => (f r).inverse (h r)) (-d) where
  degree r := (hf.degree r).inverse _
  natural {r s} k x := by
    apply (h s).1
    rw [Map.apply_inverse, hf.natural, Map.apply_inverse]


variable {k : ∀ r, Map (test F (Obj.eval r)) (test H (Obj.eval r))}

theorem lift (hg : TestDegree g e) (hi : ∀ r, Injective (g r)) (hk : TestDegree k (d+e))
    (h : ∀ r x, ∃ y, g r y = k r x) :
    TestDegree (fun r => (g r).lift (hi r) (k r) (h r)) d where
  degree r := (hg.degree r).lift _ (hk.degree r) _
  natural {r s} a x := by
    apply hi s
    rw [Map.apply_lift, hk.natural, hg.natural, Map.apply_lift]

theorem desc (hf : TestDegree f d) (hs : ∀ r, Surjective (f r)) (hk : TestDegree k (d+e))
    (h : ∀ r x, f r x = 0 → k r x = 0) :
    TestDegree (fun r => (f r).desc (hs r) (k r) (h r)) e where
  degree r := (hf.degree r).desc _ (hk.degree r) _
  natural {r s} a x := by
    obtain ⟨x,rfl⟩ := hs r x
    rw [← hf.natural, Map.desc_apply, Map.desc_apply, hk.natural]

end TestDegree
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
