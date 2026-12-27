module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Exactness tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function

namespace BSD.P3.Patch

universe u
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {D : Type*} [Category* D]
variable {F G H : T ⥤ C ⥤ D}
variable {d e : T}

open scoped Classical
open Space


lemma exactPair_ab {A B E : AddCommGrpCat} (a : A ⟶ B) (b : B ⟶ E) :
    ExactPair a b ↔ Exact a b := by
  constructor
  · intro h
    exact h.sc.ab_exact_iff_function_exact.mp h.exact
  · intro h
    have hh : a ≫ b = 0 := by ext z; exact (h _).mpr ⟨z,rfl⟩
    exact ⟨hh, (ShortComplex.mk a b hh).ab_exact_iff_function_exact.mpr h⟩

section
variable (f : Sat F G d) (g : Sat G H e) (r : D ⥤ AddCommGrpCat.{u})

lemma injective_testMap_iff :
    Injective (testMap f r) ↔
    ∀ t u (h : t+d=u) i, Mono (r.map ((f.app t u h.le).app i)) := by
  simp only [AddCommGrpCat.mono_iff_injective]
  constructor
  · intro hf t u h i x y he
    apply testWrite_injective F r t i
    apply hf
    rw [testMap_write _ _ h, testMap_write _ _ h, he]
  · intro hf x y he
    apply test_ext
    intro t i
    apply hf t _ rfl i
    rw [← testRead_map _ _ rfl, ← testRead_map _ _ rfl, he]


lemma surjective_testMap_iff :
    Surjective (testMap f r) ↔
    ∀ t u (h : t+d=u) i, Epi (r.map ((f.app t u h.le).app i)) := by
  simp only [AddCommGrpCat.epi_iff_surjective]
  constructor
  · intro hf t u h i x
    obtain ⟨y,hy⟩ := hf (testWrite G r u i x)
    exact ⟨_, by rw [← testRead_map f y h, hy, testRead_write]⟩
  · intro hf x
    choose y hy using fun t i => hf t _ rfl i (testRead G r _ _ x)
    refine ⟨testPack _ _ y, test_ext_add d fun t i => ?_⟩
    rw [testRead_map _ _ rfl, testRead_pack, hy]

lemma testMap_zero_iff :
    testMap f r = 0 ↔
    ∀ t u (h : t+d=u) i, r.map ((f.app t u h.le).app i) = 0 := by
  constructor
  · intro hf t u h i
    ext x
    obtain ⟨x,rfl⟩ := testRead_surjective F r t i x
    rw [← testRead_map _ _ h, hf, Map.zero_apply, map_zero]
    rfl
  · intro hf
    ext x
    apply test_ext_add d
    intro t i
    rw [testRead_map _ _ rfl, hf t _ rfl, Map.zero_apply, map_zero]
    rfl


lemma exact_testMap_iff :
    Exact (testMap f r) (testMap g r) ↔
    ∀ t u v (h : t+d=u) (k : u+e=v) i,
      ExactPair (r.map ((f.app t u h.le).app i)) (r.map ((g.app u v k.le).app i)) := by
  simp only [exactPair_ab]
  constructor
  · intro he t u v h k i y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (he (testWrite G r u i y)).mp (by rw [testMap_write _ _ k, hy, map_zero])
      exact ⟨_, by rw [← testRead_map f x h, hx, testRead_write]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := testRead_surjective F r t i x
      rw [← testRead_map f x h, ← testRead_map g _ k, (he _).mpr ⟨x,rfl⟩, map_zero]
  · intro he y
    constructor
    · intro hy
      choose x hx using fun t i => (he t _ _ rfl rfl i (testRead G r _ _ y)).mp
        (by rw [← testRead_map _ _ rfl, hy, map_zero])
      exact ⟨testPack _ _ x, test_ext_add d fun t i => by
        rw [testRead_map _ _ rfl, testRead_pack, hx]⟩
    · rintro ⟨x,rfl⟩
      refine test_ext_add (d+e) fun t i => ?_
      rw [testRead_map _ _ (add_assoc t d e), testRead_map _ _ rfl, map_zero]
      exact (he t _ _ rfl (add_assoc t d e) i _).mpr ⟨_,rfl⟩

end


section
variable (f : F ⟶ G) (g : G ⟶ H) (r : D ⥤ AddCommGrpCat.{u})

lemma injective_testNat_iff :
    Injective (testNat f r) ↔ ∀ t i, Mono (r.map ((f.app t).app i)) := by
  simp [-testMap_ofNat, testNat, injective_testMap_iff]
  constructor
  · intro h t i; simpa using h t t rfl i
  · rintro h t _ rfl i; simpa using h t i

lemma surjective_testNat_iff :
    Surjective (testNat f r) ↔ ∀ t i, Epi (r.map ((f.app t).app i)) := by
  simp [-testMap_ofNat, testNat, surjective_testMap_iff]
  constructor
  · intro h t i; simpa using h t t rfl i
  · rintro h t _ rfl i; simpa using h t i

lemma testNat_zero_iff :
    testNat f r = 0 ↔ ∀ t i, r.map ((f.app t).app i) = 0 := by
  simp [-testMap_ofNat, testNat, testMap_zero_iff]
  constructor
  · intro h t i; simpa using h t t rfl i
  · rintro h t _ rfl i; simpa using h t i

lemma exact_testNat_iff :
    Exact (testNat f r) (testNat g r) ↔ ∀ t i,
      ExactPair (r.map ((f.app t).app i)) (r.map ((g.app t).app i)) := by
  simp [-testMap_ofNat, testNat, exact_testMap_iff]
  constructor
  · intro h t i; simpa using h t t t rfl rfl i
  · rintro h t _ _ rfl rfl i; simpa using h t i


lemma bijective_testNat_iff :
    Bijective (testNat f r) ↔ ∀ t i, IsIso (r.map ((f.app t).app i)) := by
  rw [Bijective, injective_testNat_iff, surjective_testNat_iff]
  constructor
  · rintro ⟨h,k⟩ t i
    exact isIso_of_mono_of_epi _
  · intro h
    exact ⟨fun _ _ => inferInstance, fun _ _ => inferInstance⟩

lemma bijective_testNat [IsIso f] : Bijective (testNat f r) := by
  rw [bijective_testNat_iff]
  intros
  infer_instance

variable [Abelian D]

lemma injective_testNat [PreservesFiniteLimits r] [Mono f] : Injective (testNat f r) := by
  rw [injective_testNat_iff]
  intros
  infer_instance

lemma surjective_testNat [PreservesFiniteColimits r] [Epi f] : Surjective (testNat f r) := by
  rw [surjective_testNat_iff]
  intros
  infer_instance

variable [PreservesFiniteLimits r] [PreservesFiniteColimits r]

lemma exact_testNat {f : F ⟶ G} {g : G ⟶ H} (h : ExactPair f g) :
    Exact (testNat f r) (testNat g r) :=
  (exact_testNat_iff f g r).mpr fun t i => ((h.app t).app i).map r

end


variable [Abelian D]

section
variable (F) (r : D ⥤ AddCommGrpCat.{u}) (a : Cut T)

omit [Abelian D] in
lemma injective_test_shift_iff :
    Injective ((test F r).shift a) ↔ ∀ u i, Mono (r.map ((QSlot.inc F a u).app i)) := by
  rw [← testMap_inc, injective_testMap_iff]
  constructor
  · intro h u i
    exact h (u-a) u (sub_add_cancel ..) i
  · intro h t u he i
    obtain rfl : t = u-a := eq_sub_iff_add_eq.mpr he
    exact h u i

omit [Abelian D] in
lemma test_shift_zero_iff :
    (test F r).shift a = 0 ↔ ∀ u i, r.map ((QSlot.inc F a u).app i) = 0 := by
  rw [← testMap_inc, testMap_zero_iff]
  constructor
  · intro h u i
    exact h (u-a) u (sub_add_cancel ..) i
  · intro h t u he i
    obtain rfl : t = u-a := eq_sub_iff_add_eq.mpr he
    exact h u i

variable [PreservesFiniteLimits r]

lemma injective_test_shift (ha : QSlot.Reg F a) : Injective ((test F r).shift a) :=
  (injective_test_shift_iff ..).mpr fun u i => by
    have := ha u
    infer_instance

lemma test_shift_zero (ha : QSlot.Killed F a) : (test F r).shift a = 0 :=
  (test_shift_zero_iff ..).mpr fun u i => by simp [ha u]

variable [PreservesFiniteColimits r]


lemma test_singleIsSlot :
    IsSlot [a] (testNat (QSlot.singleπ F a) r) := by
  refine ⟨degree_testNat _ _, ?_, fun x => ?_⟩
  · have := (QSlot.single_isQuotient F a).epi
    exact surjective_testNat _ _
  · rw [mem_rel_singleton]
    suffices he : Exact ((test F r).shift a) (testNat (QSlot.singleπ F a) r) from he x
    rw [← testMap_inc, ← testMap_ofNat, exact_testMap_iff]
    intro t u v h k i
    obtain rfl : t = u-a := eq_sub_iff_add_eq.mpr h
    obtain rfl : u = v := by simpa using k
    change ExactPair (r.map ((QSlot.inc F a u).app i))
      (r.map (((QSlot.singleπ F a).app u ≫ (QSlot.single F a).map (𝟙 u)).app i))
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact ((ExactPair.cokernel (QSlot.inc F a _)).app i).map r

lemma test_isSlot (ps : List (Cut T)) :
    IsSlot ps (testNat (QSlot.π F ps) r) := by
  induction ps with
  | nil =>
    change IsSlot [] (testNat (𝟙 F) r)
    exact IsSlot.nil (degree_testNat _ _) (bijective_testNat _ _)
  | cons a ps ih =>
    change IsSlot ([a] ++ ps) (testNat (QSlot.π F ps ≫ QSlot.singleπ _ a) r)
    rw [testNat_comp]
    exact (test_singleIsSlot ..).comp ih

end


variable (r : D ⥤ AddCommGrpCat.{u})

theorem testMap_qslot (f : Sat F G d) (ps) (x : test F r) :
    testMap (f.qslot ps) r (testNat (QSlot.π F ps) r x) =
      testNat (QSlot.π G ps) r (testMap f r x) := by
  rw [← Map.comp_apply, ← Map.comp_apply, ← testMap_append, ← testMap_prepend]
  rw [show (f.qslot ps).prepend (QSlot.π F ps) = f.append (QSlot.π G ps) from
    Sat.ext (fun _ _ _ => f.π_qslot ..)]

variable [PreservesFiniteLimits r] [PreservesFiniteColimits r]

section
variable (F)

/-- Transfer slot at a test to the test on the quotient slot. -/
def testSlot (ps) : Map ((test F r).slot ps) (test (QSlot F ps) r) :=
  ((test F r).isSlot_π ps).compare (test_isSlot F r ps)

theorem degree_testSlot (ps) : (testSlot F r ps).Degree 0 :=
  ((test F r).isSlot_π ps).degree_compare _

theorem bijective_testSlot (ps) : Bijective (testSlot F r ps) :=
  ((test F r).isSlot_π ps).bijective_compare _

@[simp] theorem testSlot_π (ps) (x) :
    testSlot F r ps ((test F r).π ps x) = testNat (QSlot.π F ps) r x :=
  IsSlot.compare_apply ..

def untestSlot (ps) : Map (test (QSlot F ps) r) ((test F r).slot ps) :=
  (test_isSlot F r ps).compare ((test F r).isSlot_π ps)

theorem degree_untestSlot (ps) : (untestSlot F r ps).Degree 0 :=
  (test_isSlot F r ps).degree_compare _


theorem bijective_untestSlot (ps) : Bijective (untestSlot F r ps) :=
  (test_isSlot F r ps).bijective_compare _

@[simp] theorem untestSlot_π (ps) (x) :
    untestSlot F r ps (testNat (QSlot.π F ps) r x) = (test F r).π ps x :=
  IsSlot.compare_apply ..

@[simp] theorem untest_testSlot (ps) (x) :
    untestSlot F r ps (testSlot F r ps x) = x :=
  IsSlot.compare_compare ..

@[simp] theorem test_untestSlot (ps) (x) :
    testSlot F r ps (untestSlot F r ps x) = x :=
  IsSlot.compare_compare ..

end

theorem testMap_testSlot (f : Sat F G d) (ps) (x) :
    testMap (f.qslot ps) r (testSlot F r ps x) = testSlot G r ps ((testMap f r).slot ps x) := by
  obtain ⟨x,rfl⟩ := (test F r).surjective_π ps x
  simp [testMap_qslot]

theorem testNat_testSlot (f : F ⟶ G) (ps) (x) :
    testNat (QSlot.map ps f) r (testSlot F r ps x) = testSlot G r ps ((testNat f r).slot ps x) :=
  by simpa using testMap_testSlot r (Sat.ofNat f) ps x


variable (F)

theorem testSlot_res {ps qs} (h : Refines qs ps) (h') (x) :
    testSlot F r qs ((test F r).res h x) =
      testNat (QSlot.res F ps qs h') r (testSlot F r ps x) := by
  obtain ⟨x,rfl⟩ := (test F r).surjective_π ps x
  rw [res_π, testSlot_π, testSlot_π, ← Map.comp_apply, ← testNat_comp, QSlot.π_res]

variable {r} in
theorem testLE_testSlot {s} [PreservesFiniteLimits s] [PreservesFiniteColimits s]
    (h : r ⟶ s) (ps) (x) :
    testLE (QSlot F ps) h (testSlot F r ps x) =
      testSlot F s ps ((testLE F h).slot ps x) := by
  obtain ⟨x,rfl⟩ := (test F r).surjective_π ps x
  simp [testNat_le]

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
