module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthFinite

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Length category for finite coefficient tests

Objects of finite entropy. We normalize length by log m for test
modulus m (>1). Keep a small category to directly apply completion
constructions.
-/

namespace BSD.P2.Realization

open SharedCat Probe

variable (R : Realization)

structure TestCat (m : ℕ) where
  obj : R.sat.RAb
  finite : elen obj ≠ ⊤

namespace TestCat

variable {R} {m : ℕ}

@[ext]
structure Hom (X Y : R.TestCat m) : Type 1 where
  hom : X.obj ⟶ Y.obj

instance : SmallCategory (R.TestCat m) where
  Hom := Hom
  id _ := ⟨𝟙 _⟩
  comp f g := ⟨f.hom ≫ g.hom⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

variable {X Y Z : R.TestCat m}

@[simp] lemma id_hom : (𝟙 X : X ⟶ X).hom = 𝟙 _ := rfl
@[simp] lemma comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

lemma hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

end TestCat

@[instance_reducible]
def testIn (m : ℕ) : R.TestCat m ⥤ R.sat.RAb where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def testInFF (m : ℕ) : (R.testIn m).FullyFaithful where
  preimage f := ⟨f⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance (m : ℕ) : (R.testIn m).Full := (R.testInFF m).full
instance (m : ℕ) : (R.testIn m).Faithful := (R.testInFF m).faithful

@[instance_reducible]
def testFin (m : ℕ) : R.TestCat m ⥤ LengthInf.Fin R.sat.RAb where
  obj X := ⟨X.obj, X.finite⟩
  map f := ⟨f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma testFin_in (m : ℕ) : R.testFin m ⋙ LengthInf.incl _ = R.testIn m := rfl

variable (m : ℕ)

instance : (R.testFin m).IsEquivalence where
  faithful := ⟨fun h => TestCat.hom_ext (congrArg InducedCategory.Hom.hom h)⟩
  full := ⟨fun f => ⟨⟨f.hom⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X.obj,X.property⟩,⟨Iso.refl _⟩⟩⟩

instance : Preadditive (R.TestCat m) := .ofFullyFaithful (R.testInFF m)

instance : Abelian (R.TestCat m) :=
  have : HasFiniteLimits (R.TestCat m) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (R.testFin m)⟩
  abelianOfEquivalence (R.testFin m)

instance : PreservesFiniteLimits (R.testIn m) := by
  rw [← testFin_in]
  exact comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (R.testIn m) := by
  rw [← testFin_in]
  exact comp_preservesFiniteColimits _ _

instance : (R.testIn m).Additive := (R.testInFF m).additive_ofFullyFaithful

instance : (R.testFin m).Additive where
  map_add := rfl

def testLog : ℝ := Real.log (max m 2 : ℕ)

lemma testLog_pos : 0 < testLog m := Real.log_pos (by
  exact_mod_cast (show 1 < max m 2 from lt_of_lt_of_le (by decide) (le_max_right _ _)))

lemma testLog_eq {m : ℕ} (hm : 1 < m) : testLog m = Real.log m := by
  rw [testLog,max_eq_left hm]

def testUnscaled := (Length.std _).precomp (R.testFin m)

def testLen : Len (R.TestCat m) ℝ :=
  (R.testUnscaled m).map (fun x => x / testLog m) (zero_div _)
    (fun _ => div_nonneg ((R.testUnscaled m).len_nonneg _) (testLog_pos m).le)
    (fun _ _ => add_div ..)

instance : Length (R.TestCat m) := .ofLen (R.testLen m) fun _ h =>
  (Length.std _).faithful_precomp (R.testFin m) Length.faithful
    ((div_eq_zero_iff.mp h).resolve_right (testLog_pos m).ne')

variable {m} {X Y : R.TestCat m}

lemma testIn_obj (X : R.TestCat m) : (R.testIn m).obj X = X.obj := rfl
lemma testIn_map (f : X ⟶ Y) : (R.testIn m).map f = f.hom := rfl

namespace TestCat

variable {R}

@[simp] lemma zero_hom : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] lemma add_hom (f g : X ⟶ Y) : (f+g).hom = f.hom + g.hom := rfl
@[simp] lemma neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := rfl

@[simp] lemma sub_hom (f g : X ⟶ Y) : (f-g).hom = f.hom - g.hom := rfl

lemma mono_hom (f : X ⟶ Y) : Mono f.hom ↔ Mono f := (R.testIn m).mono_map_iff_mono f
lemma epi_hom (f : X ⟶ Y) : Epi f.hom ↔ Epi f := (R.testIn m).epi_map_iff_epi f

instance (f : X ⟶ Y) [Mono f] : Mono f.hom := (mono_hom _).mpr inferInstance
instance (f : X ⟶ Y) [Epi f] : Epi f.hom := (epi_hom _).mpr inferInstance
instance (f : X ⟶ Y) [IsIso f] : IsIso f.hom := inferInstanceAs (IsIso ((R.testIn m).map f))

end TestCat

/-- Subobjects identify with those on the finite part. -/
def subTestFin : Subobject X ≃o Subobject ((R.testFin m).obj X) :=
  OrderIso.ofSurjective
    ⟨⟨_,Subobject.fmap_injective (R.testFin m)⟩, Subobject.fmap_le_fmap_iff _ _ _⟩
    (fun S => by
      let Z : R.TestCat m := ⟨(Subobject.underlying.obj S).obj,
        (Subobject.underlying.obj S).property⟩
      let f : Z ⟶ X := ⟨S.arrow.hom⟩
      refine ⟨imageSubobject f, (Subobject.fmap_image _ _).trans ?_⟩
      change imageSubobject S.arrow = S
      rw [imageSubobject_mono, Subobject.mk_arrow])

/-- Ambient subobjects, equivalently test subobjects. -/
def ambient : Subobject X ≃o Subobject X.obj :=
  R.subTestFin.trans (Subobject.ambientOrderIso _)

lemma ambient_fmap (S : Subobject X) : R.ambient S = S.fmap (R.testIn m) :=
  (Subobject.fmap_comp ..).symm

lemma ambient_arrow (S : Subobject X) :
    R.ambient S = Subobject.mk S.arrow.hom :=
  (R.ambient_fmap S).trans (imageSubobject_mono _)

@[simp]
lemma ambient_image (f : X ⟶ Y) :
    R.ambient (imageSubobject f) = imageSubobject f.hom :=
  (R.ambient_fmap _).trans (Subobject.fmap_image ..)

@[simp]
lemma ambient_kernel (f : X ⟶ Y) :
    R.ambient (kernelSubobject f) = kernelSubobject f.hom :=
  (R.ambient_fmap _).trans (Subobject.fmap_kernel ..)

@[simp]
lemma ambient_push (f : X ⟶ Y) (S : Subobject X) :
    R.ambient (S.push f) = (R.ambient S).push f.hom := by
  rw [R.ambient_fmap,R.ambient_fmap]; exact Subobject.fmap_push ..

@[simp]
lemma ambient_pull (f : X ⟶ Y) (S : Subobject Y) :
    R.ambient (S.pull f) = (R.ambient S).pull f.hom := by
  rw [R.ambient_fmap,R.ambient_fmap]; exact Subobject.fmap_pull ..

lemma test_len (X : R.TestCat m) : len X = (elen X.obj).toReal / testLog m := rfl

lemma test_elen (X : R.TestCat m) :
    elen X.obj = ENNReal.ofReal (len X * testLog m) := by
  rw [R.test_len, div_mul_cancel₀ _ (testLog_pos _).ne', ENNReal.ofReal_toReal X.finite]

lemma esize_ambient (S : Subobject X) :
    esize (R.ambient S) = ENNReal.ofReal (size S * testLog m) := by
  rw [R.ambient_fmap]
  exact ((LengthInf.std _).size_fmap ..).trans (R.test_elen _)

lemma test_erk (f : X ⟶ Y) :
    erk f.hom = ENNReal.ofReal (rk f * testLog m) :=
  ((LengthInf.std _).rk_map (R.testIn m) f).trans (R.test_elen _)

lemma test_size (S : Subobject X) :
    size S = (esize (R.ambient S)).toReal / testLog m := by
  rw [R.esize_ambient, ENNReal.toReal_ofReal
    (mul_nonneg (size_nonneg _) (testLog_pos _).le),
    mul_div_cancel_right₀ _ (testLog_pos _).ne']

lemma test_rk (f : X ⟶ Y) :
    rk f = (erk f.hom).toReal / testLog m := by
  rw [R.test_erk, ENNReal.toReal_ofReal
    (mul_nonneg (rk_nonneg _) (testLog_pos _).le),
    mul_div_cancel_right₀ _ (testLog_pos _).ne']

lemma len_testFin (X : R.TestCat m) :
    len ((R.testFin m).obj X) = len X * testLog m := by
  rw [R.test_len, div_mul_cancel₀ _ (testLog_pos _).ne']; rfl

lemma size_subTestFin (S : Subobject X) :
    size (R.subTestFin S) = size S * testLog m :=
  ((Length.std _).size_fmap (R.testFin m) S).trans (R.len_testFin _)

lemma dist_subTestFin (S T : Subobject X) :
    dist (R.subTestFin S) (R.subTestFin T) = dist S T * testLog m := by
  rw [LengthLattice.dist_eq,LengthLattice.dist_eq,
    ← map_sup,← map_inf,size_subTestFin,size_subTestFin,sub_mul]

lemma complete_test (m : ℕ) [Length.Complete (LengthInf.Fin R.sat.RAb)] :
    Length.Complete (R.TestCat m) := by
  apply Length.Complete.of_completeSpace
  intro X
  let i := R.subTestFin (X := X)
  have h := testLog_pos m
  have h₁ : LipschitzWith ⟨_,h.le⟩ i := LipschitzWith.of_dist_le_mul fun S T =>
    ((R.dist_subTestFin S T).trans (mul_comm ..)).le
  have h₂ : LipschitzWith ⟨_,(inv_pos.mpr h).le⟩ i.symm := by
    refine LipschitzWith.of_dist_le_mul fun S T => ?_
    obtain ⟨S,rfl⟩ := i.surjective S
    obtain ⟨T,rfl⟩ := i.surjective T
    rw [i.symm_apply_apply,i.symm_apply_apply,R.dist_subTestFin,mul_comm (dist S T)]
    exact (inv_mul_cancel_left₀ h.ne' _).symm.le
  let e : Subobject X ≃ᵤ _ :=
    ⟨i.toEquiv, h₁.uniformContinuous, h₂.uniformContinuous⟩
  exact e.completeSpace_iff.mpr inferInstance

/-! ## Promotion -/

variable {C : Type*} [Category C]

@[instance_reducible]
def toTest (m : ℕ) (F : C ⥤ R.sat.RAb) (h : ∀ X, elen (F.obj X) ≠ ⊤) : C ⥤ R.TestCat m where
  obj X := ⟨_, h X⟩
  map f := ⟨F.map f⟩
  map_id X := TestCat.hom_ext (F.map_id X)
  map_comp f g := TestCat.hom_ext (F.map_comp f g)

lemma toTest_in (m : ℕ) (F : C ⥤ R.sat.RAb) (h) : R.toTest m F h ⋙ R.testIn m = F := rfl

instance [Preadditive C] (m : ℕ) (F : C ⥤ R.sat.RAb) [F.Additive] (h) :
    (R.toTest m F h).Additive where
  map_add := TestCat.hom_ext F.map_add

def testIsoOf (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := TestCat.hom_ext e.hom_inv_id
  inv_hom_id := TestCat.hom_ext e.inv_hom_id

def testNatIsoOf {F G : C ⥤ R.TestCat m} (e : F ⋙ R.testIn m ≅ G ⋙ R.testIn m) :
    F ≅ G :=
  NatIso.ofComponents (fun X => R.testIsoOf (e.app X))
    (fun f => TestCat.hom_ext (e.hom.naturality f))

@[instance_reducible]
def testChange (m n : ℕ) : R.TestCat m ⥤ R.TestCat n :=
  R.toTest n (R.testIn m) (fun X => X.finite)

lemma testChange_id (m : ℕ) : R.testChange m m = 𝟭 _ := rfl

lemma testChange_comp (m n k : ℕ) :
    R.testChange m n ⋙ R.testChange n k = R.testChange m k := rfl

def testEquivalence (m n : ℕ) : R.TestCat m ≌ R.TestCat n where
  functor := R.testChange m n
  inverse := R.testChange n m
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance (m n : ℕ) : (R.testChange m n).IsEquivalence :=
  (R.testEquivalence m n).isEquivalence_functor

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
