module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Quotient.Preadditive


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory CategoryTheory.Category
open CochainComplex CochainComplex.HomComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {W X Y Z : CochainComplex C ℤ}

variable {k l n m r : ℤ}

/-- Two cochains agree through input degree k. -/
def EqLE (k : ℤ) (f g : Cochain X Y n) : Prop :=
  ∀ i j h, i ≤ k → f.v i j h = g.v i j h

namespace EqLE

variable {f g h : Cochain X Y n}

@[refl, simp]
lemma refl (f : Cochain X Y n) : EqLE k f f := fun _ _ _ _ => rfl

lemma of_eq (h : f = g) : EqLE k f g := h ▸ refl f

@[symm]
lemma symm (e : EqLE k f g) : EqLE k g f :=
  fun i j h d => (e i j h d).symm

lemma trans (e : EqLE k f g) (e' : EqLE k g h) : EqLE k f h :=
  fun i j p d => (e i j p d).trans (e' i j p d)

instance : Trans (EqLE (X := X) (Y := Y) (n := n) k) (EqLE k) (EqLE k) := ⟨trans⟩

lemma mono (e : EqLE k f g) (h : l ≤ k) : EqLE l f g :=
  fun _ _ _ d => e _ _ _ (d.trans h)

lemma neg (e : EqLE k f g) : EqLE k (-f) (-g) :=
  fun i j h d => congrArg Neg.neg (e i j h d)

lemma add (e : EqLE k f g) {f' g' : Cochain X Y n}
    (e' : EqLE k f' g') : EqLE k (f + f') (g + g') :=
  fun i j h d => congrArg₂ _ (e i j h d) (e' i j h d)

lemma sub (e : EqLE k f g) {f' g' : Cochain X Y n}
    (e' : EqLE k f' g') : EqLE k (f - f') (g - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact e.add e'.neg

lemma zsmul (e : EqLE k f g) (a : ℤ) : EqLE k (a • f) (a • g) :=
  fun i j h d => congrArg (a • ·) (e i j h d)

lemma usmul (e : EqLE k f g) (a : ℤˣ) : EqLE k (a • f) (a • g) :=
  e.zsmul a

lemma sub_zero (e : EqLE k f g) : EqLE k (f - g) 0 := by
  simpa using e.sub (refl g)

lemma sub_zero_iff : EqLE k (f - g) 0 ↔ EqLE k f g := by
  simp only [EqLE, Cochain.sub_v, Cochain.zero_v, sub_eq_zero]

lemma comp (e : EqLE k f g) {f' g' : Cochain Y Z m}
    (e' : EqLE l f' g') (rfl' : n + m = r) (le : k + n ≤ l) :
    EqLE k (f.comp f' rfl') (g.comp g' rfl') := by
  intro i j p d
  have p' : i + n + m = j := by omega
  rw [Cochain.comp_v _ _ _ i (i + n) j rfl p',
      Cochain.comp_v _ _ _ i (i + n) j rfl p',
      e _ _ _ d, e' _ _ _ (by omega)]

lemma post (e : EqLE k f g) (g' : Cochain Y Z m) (p : n + m = r) :
    EqLE k (f.comp g' p) (g.comp g' p) := e.comp (refl g') p le_rfl

lemma pre (e : EqLE k f g) (f' : Cochain W X m) (p : m + n = r)
    (le : l + m ≤ k) :
    EqLE l (f'.comp f p) (f'.comp g p) := (refl f').comp e p le

lemma diff (e : EqLE k f g) (m : ℤ) (le : l + 1 ≤ k) :
    EqLE l (δ n m f) (δ n m g) := by
  by_cases h : n + 1 = m
  · intro i j p d
    rw [δ_v _ _ h f i j p _ _ rfl rfl, δ_v _ _ h g i j p _ _ rfl rfl,
      e i _ _ (by omega), e (i + 1) _ _ (by omega)]
  · simp [δ_shape _ _ h]

variable {f : Cochain X Y n} {g : Cochain Y Z m}

/-- Leibniz for a partially closed left factor. -/
lemma closed_left (e : EqLE k (δ n (n + 1) f) 0)
    (g : Cochain Y Z m) (p : n + m = r) :
    EqLE k (δ r (r + 1) (f.comp g p)) (f.comp (δ m (m + 1) g) (by omega)) := by
  rw [δ_comp _ _ p (n + 1) (m + 1) _ rfl rfl rfl]
  have h := (e.post g (show n + 1 + m = r + 1 by omega)).usmul m.negOnePow
  have h' := (refl (f.comp (δ m (m + 1) g) (show n + (m + 1) = r + 1 by omega))).add h
  simpa using h'

lemma closed_right (e : EqLE k (δ m (m + 1) g) 0)
    (f : Cochain X Y n) (p : n + m = r) (le : l + n ≤ k) :
    EqLE l (δ r (r + 1) (f.comp g p))
      (m.negOnePow • (δ n (n + 1) f).comp g (by omega)) := by
  rw [δ_comp _ _ p (n + 1) (m + 1) _ rfl rfl rfl]
  rw [sub_zero_iff.symm, add_sub_cancel_right]
  simpa using e.pre f (show n + (m + 1) = r + 1 by omega) le

lemma closed_comp (e : EqLE k (δ n (n + 1) f) 0)
    (e' : EqLE l (δ m (m + 1) g) 0)
    (p : n + m = r) (le : k + n ≤ l) :
    EqLE k (δ r (r + 1) (f.comp g p)) 0 := by
  refine (e.closed_left g p).trans ?_
  simpa using e'.pre f (show n + (m + 1) = r + 1 by omega) le

end EqLE

/-- Through - degree maps form a subgroup of degree-zero cochains. -/
def through (k : ℤ) (X Y : CochainComplex C ℤ) : AddSubgroup (Cochain X Y 0) where
  carrier := { f | EqLE k (δ 0 1 f) 0 }
  add_mem' {f g} hf hg := by
    simp only [_root_.Set.mem_ofPred] at *
    simpa using hf.add hg
  zero_mem' := by simp
  neg_mem' {f} hf := by
    simp only [_root_.Set.mem_ofPred] at *
    simpa using hf.neg

/-- Maps through degree k. -/
def PMor (k : ℤ) (X Y : CochainComplex C ℤ) : Type v := through k X Y
deriving AddCommGroup

namespace PMor

def coe : PMor k X Y → Cochain X Y 0 := Subtype.val

instance : CoeOut (PMor k X Y) (Cochain X Y 0) := ⟨coe⟩

lemma closed (f : PMor k X Y) : EqLE k (δ 0 1 f.coe) 0 := f.property

def mk (f : Cochain X Y 0) (h : EqLE k (δ 0 1 f) 0) : PMor k X Y := ⟨f, h⟩

@[simp] lemma coe_mk (f : Cochain X Y 0) (h : EqLE k (δ 0 1 f) 0) :
    (mk f h).coe = f := rfl

@[ext] lemma ext {f g : PMor k X Y} (h : f.coe = g.coe) : f = g := Subtype.ext h

@[simp] lemma coe_zero : (0 : PMor k X Y).coe = 0 := rfl
@[simp] lemma coe_add (f g : PMor k X Y) : (f + g).coe = f.coe + g.coe := rfl
@[simp] lemma coe_neg (f : PMor k X Y) : (-f).coe = -f.coe := rfl
@[simp] lemma coe_sub (f g : PMor k X Y) : (f - g).coe = f.coe - g.coe := rfl
@[simp] lemma coe_zsmul (f : PMor k X Y) (a : ℤ) : (a • f).coe = a • f.coe := rfl

def ofHom (k : ℤ) (f : X ⟶ Y) : PMor k X Y :=
  mk (Cochain.ofHom f) (EqLE.of_eq (δ_ofHom f))

@[simp] lemma coe_ofHom (k : ℤ) (f : X ⟶ Y) :
    (ofHom k f).coe = Cochain.ofHom f := rfl

def comp (f : PMor k X Y) (g : PMor k Y Z) : PMor k X Z :=
  mk _ (f.closed.closed_comp g.closed (zero_add 0) (by omega))

@[simp] lemma coe_comp (f : PMor k X Y) (g : PMor k Y Z) :
    (f.comp g).coe = f.coe.comp g.coe (zero_add 0) := rfl

def weaken (f : PMor k X Y) (h : l ≤ k) : PMor l X Y :=
  mk f (f.closed.mono h)

@[simp] lemma coe_weaken (f : PMor k X Y) (h : l ≤ k) :
    (f.weaken h).coe = f.coe := rfl

/-- Components of the map. -/
def f (g : PMor k X Y) (i : ℤ) := g.coe.v i i (add_zero i)

lemma closed_iff (f : Cochain X Y 0) :
    EqLE k (δ 0 1 f) 0 ↔
      ∀ i j, i ≤ k →
        f.v i i (add_zero _) ≫ Y.d i j =
        X.d i j ≫ f.v j j (add_zero _) := by
  constructor
  · intro e i j d
    by_cases h : i + (1 : ℤ) = j
    · have q := e i j h d
      rw [δ_v _ _ (by decide) f i j h i j (by omega) h] at q
      simpa [←sub_eq_add_neg, sub_eq_zero] using q
    · simp [X.shape i j h, Y.shape i j h]
  · intro e i j h d
    rw [δ_v _ _ (by decide) f i j h i j (by omega) h, e i j d]
    simp

lemma comm (g : PMor k X Y) (i j : ℤ) (d : i ≤ k) :
    g.f i ≫ Y.d i j = X.d i j ≫ g.f j :=
  (closed_iff g.coe).mp g.closed i j d

def ofHoms (g : ∀ i, X.X i ⟶ Y.X i)
    (comm : ∀ i j, i + 1 = j → i ≤ k → g i ≫ Y.d i j = X.d i j ≫ g j) :
    PMor k X Y :=
  mk (Cochain.ofHoms g) (by
    rw [closed_iff]
    intro i j d
    by_cases h : i + 1 = j
    · simpa using comm i j h d
    · simp [X.shape i j h, Y.shape i j h])

@[simp] lemma ofHoms_f (g : ∀ i, X.X i ⟶ Y.X i)
    (comm : ∀ i j, i + 1 = j → i ≤ k → g i ≫ Y.d i j = X.d i j ≫ g j)
    (i : ℤ) :
    (ofHoms g comm).f i = g i := Cochain.ofHoms_v _ _

lemma f_ext {f g : PMor k X Y} (e : ∀ i, f.f i = g.f i) : f = g :=
  ext (Cochain.ext₀ _ _ e)

@[simp] lemma comp_f (f : PMor k X Y) (g : PMor k Y Z) (i : ℤ) :
    (f.comp g).f i = f.f i ≫ g.f i :=
  Cochain.zero_cochain_comp_v _ _ _ _ _

@[simp] lemma ofHom_f (k : ℤ) (f : X ⟶ Y) (i : ℤ) :
    (ofHom k f).f i = f.f i := Cochain.ofHom_v _ _

@[simp] lemma comp_assoc (f : PMor k W X) (g : PMor k X Y) (h : PMor k Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := f_ext (by simp)
@[simp] lemma id_comp (f : PMor k X Y) : (ofHom k (𝟙 _)).comp f = f := f_ext (by simp)
@[simp] lemma comp_id (f : PMor k X Y) : f.comp (ofHom k (𝟙 _)) = f := f_ext (by simp)
@[simp] lemma ofHom_comp (k : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    ofHom k (f ≫ g) = (ofHom k f).comp (ofHom k g) := f_ext (by simp)

@[simp] lemma comp_zero (f : PMor k X Y) : f.comp (0 : PMor k Y Z) = 0 := ext (by simp)
@[simp] lemma zero_comp (f : PMor k X Y) : (0 : PMor k W X).comp f = 0 := ext (by simp)
@[simp] lemma add_comp (f g : PMor k X Y) (h : PMor k Y Z) :
    (f + g).comp h = f.comp h + g.comp h := ext (by simp)
@[simp] lemma comp_add (f : PMor k X Y) (g h : PMor k Y Z) :
    f.comp (g + h) = f.comp g + f.comp h := ext (by simp)

@[simp] lemma ofHom_zero (k : ℤ) : ofHom k (0 : X ⟶ Y) = 0 := ext (by simp)
@[simp] lemma ofHom_add (k : ℤ) (f g : X ⟶ Y) :
    ofHom k (f + g) = ofHom k f + ofHom k g := ext (by simp)

end PMor

/-- A degree -1 cochain whose Hom differential is the difference f - g
through input degree k. -/
structure HomotopyLE (k : ℤ) (f g : Cochain X Y 0) where
  h : Cochain X Y (-1)
  eqn : EqLE k (δ (-1) 0 h) (f - g)

namespace HomotopyLE

variable {f g i : Cochain X Y 0}

def ofEqLE (e : EqLE k f g) : HomotopyLE k f g :=
  ⟨0, by simpa using e.sub_zero.symm⟩

def ofEq (e : f = g) : HomotopyLE k f g := ofEqLE (EqLE.of_eq e)
def refl (f : Cochain X Y 0) : HomotopyLE k f f := ofEq rfl

def weaken (e : HomotopyLE k f g) (le : l ≤ k) : HomotopyLE l f g := ⟨e.h, e.eqn.mono le⟩

def symm (e : HomotopyLE k f g) : HomotopyLE k g f :=
  ⟨-e.h, by simpa using e.eqn.neg⟩

def trans (e : HomotopyLE k f g) (e' : HomotopyLE k g i) : HomotopyLE k f i :=
  ⟨e.h + e'.h, by simpa using e.eqn.add e'.eqn⟩

def add (e : HomotopyLE k f g) {f' g' : Cochain X Y 0} (e' : HomotopyLE k f' g') :
    HomotopyLE k (f + f') (g + g') :=
  ⟨e.h + e'.h, by
    have : f + f' - (g + g') = f - g + (f' - g') := by abel
    rw [this, δ_add]
    exact e.eqn.add e'.eqn⟩

def post (e : HomotopyLE k f g) (i : PMor k Y Z) :
    HomotopyLE k (f.comp i.coe (zero_add 0)) (g.comp i.coe (zero_add 0)) :=
  ⟨e.h.comp i.coe (add_zero _), by
    refine (i.closed.closed_right e.h (add_zero _) (by omega)).trans ?_
    rw [Int.negOnePow_zero, one_smul]
    simpa using e.eqn.post i.coe (zero_add 0)⟩

def pre (e : HomotopyLE k f g) (i : PMor k W X) :
    HomotopyLE k (i.coe.comp f (zero_add 0)) (i.coe.comp g (zero_add 0)) :=
  ⟨i.coe.comp e.h (zero_add _), by
    refine (i.closed.closed_left e.h (zero_add _)).trans ?_
    simpa using e.eqn.pre i.coe (zero_add 0) (show k + 0 ≤ k by omega)⟩

def ofHomotopy (k : ℤ) {f g : X ⟶ Y} (h : Homotopy f g) :
    HomotopyLE k (Cochain.ofHom f) (Cochain.ofHom g) :=
  ⟨.ofHomotopy h, EqLE.of_eq (δ_ofHomotopy h)⟩

end HomotopyLE

abbrev PMor.Homotopy (f g : PMor k X Y) := HomotopyLE k f.coe g.coe

variable (C)

/-- The category of cochain complexes with partial chain maps. -/
structure Partial (k : ℤ) where
  complex : CochainComplex C ℤ

variable {C}

instance : Category (Partial C k) where
  Hom X Y := PMor k X.complex Y.complex
  id _ := PMor.ofHom k (𝟙 _)
  comp := PMor.comp
  id_comp := PMor.id_comp
  comp_id := PMor.comp_id
  assoc := PMor.comp_assoc

instance : Preadditive (Partial C k) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (PMor _ _ _))
  add_comp := fun _ _ _ => PMor.add_comp
  comp_add := fun _ _ _ => PMor.comp_add

def Partial.of (k : ℤ) : CochainComplex C ℤ ⥤ Partial C k where
  obj X := ⟨X⟩
  map := PMor.ofHom k
  map_id _ := rfl
  map_comp := PMor.ofHom_comp k

instance : Functor.Additive (Partial.of (C := C) k) where
  map_add := PMor.ofHom_add _ _ _

variable (C)
def Partial.rel (k : ℤ) : HomRel (Partial C k) := fun _ _ f g =>
  Nonempty (PMor.Homotopy f g)

variable {C}

instance : Congruence (Partial.rel C k) where
  equivalence := {
    refl := fun _ => ⟨HomotopyLE.refl _⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩
  }
  comp_left := @fun _ _ _ f _ _ ⟨e⟩ => ⟨e.pre f⟩
  comp_right := fun g ⟨e⟩ => ⟨e.post g⟩

variable (C)

/-- Cochain complexes with maps up to homotopy through input degree k. -/
abbrev HPartial (k : ℤ) := CategoryTheory.Quotient (Partial.rel C k)

variable {C}

instance : Preadditive (HPartial C k) :=
  CategoryTheory.Quotient.preadditive _ (@fun _ _ _ _ _ _ ⟨e⟩ ⟨e'⟩ => ⟨e.add e'⟩)

def Partial.quot (k : ℤ) : Partial C k ⥤ HPartial C k :=
  CategoryTheory.Quotient.functor _

instance : Functor.Additive (Partial.quot (C := C) k) where
  map_add := rfl

def HPartial.of (k : ℤ) : CochainComplex C ℤ ⥤ HPartial C k :=
  Partial.of k ⋙ Partial.quot k

instance : Functor.Additive (HPartial.of (C := C) k) :=
  inferInstanceAs (Functor.Additive (_ ⋙ _))

namespace PMor

def hom (f : PMor k X Y) :
    (Partial.of k).obj X ⟶ (Partial.of k).obj Y := f

def classOf (f : PMor k X Y) :
    (HPartial.of k).obj X ⟶ (HPartial.of k).obj Y :=
  (Partial.quot k).map f.hom

lemma class_eq_iff (f g : PMor k X Y) :
    f.classOf = g.classOf ↔ Nonempty (f.Homotopy g) :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f.hom g.hom

lemma class_eq {f g : PMor k X Y} (e : f.Homotopy g) :
    f.classOf = g.classOf := (class_eq_iff _ _).mpr ⟨e⟩

lemma class_surjective :
    Function.Surjective (classOf (k := k) (X := X) (Y := Y)) := by
  rintro ⟨f⟩
  exact ⟨f, rfl⟩

@[simp] lemma classOf_comp (f : PMor k X Y) (g : PMor k Y Z) :
    (f.comp g).classOf = f.classOf ≫ g.classOf := rfl
@[simp] lemma classOf_ofHom (f : X ⟶ Y) :
    (ofHom k f).classOf = (HPartial.of k).map f := rfl
@[simp] lemma classOf_zero : (0 : PMor k X Y).classOf = 0 := rfl
@[simp] lemma classOf_add (f g : PMor k X Y) :
    (f + g).classOf = f.classOf + g.classOf := rfl
@[simp] lemma classOf_neg (f : PMor k X Y) : (-f).classOf = -f.classOf := rfl
@[simp] lemma classOf_sub (f g : PMor k X Y) :
    (f - g).classOf = f.classOf - g.classOf := by simp [sub_eq_add_neg]

end PMor

namespace PMor

@[simp] lemma zero_f (i : ℤ) : (0 : PMor k X Y).f i = 0 := rfl
@[simp] lemma neg_f (f : PMor k X Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma add_f (f g : PMor k X Y) (i : ℤ) :
    (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma sub_f (f g : PMor k X Y) (i : ℤ) :
    (f - g).f i = f.f i - g.f i := by simp [sub_eq_add_neg]
@[simp] lemma zsmul_f (f : PMor k X Y) (a i : ℤ) : (a • f).f i = a • f.f i := rfl
@[simp] lemma weaken_f (f : PMor k X Y) (h : l ≤ k) (i : ℤ) :
    (f.weaken h).f i = f.f i := rfl

@[simp] lemma neg_comp (f : PMor k X Y) (g : PMor k Y Z) :
    (-f).comp g = -f.comp g := f_ext (by simp)
@[simp] lemma comp_neg (f : PMor k X Y) (g : PMor k Y Z) :
    f.comp (-g) = -f.comp g := f_ext (by simp)
@[simp] lemma sub_comp (f g : PMor k X Y) (h : PMor k Y Z) :
    (f - g).comp h = f.comp h - g.comp h := by simp [sub_eq_add_neg]
@[simp] lemma comp_sub (f : PMor k X Y) (g h : PMor k Y Z) :
    f.comp (g - h) = f.comp g - f.comp h := by simp [sub_eq_add_neg]

variable {ι : Type*}

@[simp] lemma coe_sum (s : Finset ι) (f : ι → PMor k X Y) :
    (∑ i ∈ s, f i).coe = ∑ i ∈ s, (f i).coe :=
  map_sum (through k X Y).subtype f s

@[simp] lemma sum_f (s : Finset ι) (f : ι → PMor k X Y) (j : ℤ) :
    (∑ i ∈ s, f i).f j = ∑ i ∈ s, (f i).f j :=
  map_sum (⟨⟨(·.f j), rfl⟩, fun _ _ => rfl⟩ : PMor k X Y →+ (X.X j ⟶ Y.X j)) f s

lemma comp_sum (f : PMor k X Y) (s : Finset ι) (g : ι → PMor k Y Z) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) :=
  f_ext (by simp [Preadditive.comp_sum])

lemma sum_comp (s : Finset ι) (f : ι → PMor k X Y) (g : PMor k Y Z) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g :=
  f_ext (by simp [Preadditive.sum_comp])

lemma comp_cancel {f g : PMor k X Y} {h : PMor k Y Z} (hm : ∀ i, Mono (h.f i))
    (e : f.comp h = g.comp h) : f = g :=
  f_ext fun i => (cancel_mono (h.f i)).mp (by simpa using congrArg (·.f i) e)

end PMor

variable {ι : Type*}

lemma cochain_sum_v (s : Finset ι) (f : ι → Cochain X Y n) (i j h) :
    (∑ a ∈ s, f a).v i j h = ∑ a ∈ s, (f a).v i j h :=
  map_sum (⟨⟨(·.v i j h),rfl⟩,fun _ _ => rfl⟩ :
    Cochain X Y n →+ (X.X i ⟶ Y.X j)) f s

lemma δ_sum (n m : ℤ) (s : Finset ι) (f : ι → Cochain X Y n) :
    δ n m (∑ a ∈ s, f a) = ∑ a ∈ s, δ n m (f a) :=
  map_sum (⟨⟨δ n m,δ_zero _ _⟩,δ_add _ _⟩ :
    Cochain X Y n →+ Cochain X Y m) f s

lemma EqLE.sum {s : Finset ι} {f g : ι → Cochain X Y n}
    (h : ∀ i ∈ s, EqLE k (f i) (g i)) :
    EqLE k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro _ _ _ d
  rw [cochain_sum_v, cochain_sum_v]
  exact Finset.sum_congr rfl (fun i hi => h i hi _ _ _ d)

lemma homotopy_eqn_iff {f g : PMor k X Y} {h : Cochain X Y (-1)} :
    EqLE k (δ (-1) 0 h) (f.coe - g.coe) ↔
      ∀ i j l (p : i + -1 = j) (q : l + -1 = i), i ≤ k →
        h.v i j p ≫ Y.d j i + X.d i l ≫ h.v l i q = f.f i - g.f i := by
  constructor
  · intro e i j l p q d
    have r := e i i (add_zero i) d
    rw [δ_v _ _ (by decide) h _ _ _ j l (by omega) (by omega),
      Int.negOnePow_zero, one_smul, Cochain.sub_v] at r
    exact r
  · intro e i j p d
    obtain rfl : i = j := by omega
    rw [δ_v _ _ (by decide) h _ _ _ _ _ rfl rfl, Int.negOnePow_zero, one_smul,
      Cochain.sub_v]
    exact e _ _ _ _ _ d

lemma PMor.Homotopy.comm {f g : PMor k X Y} (H : f.Homotopy g)
    (i j l) (p : i + -1 = j) (q : l + -1 = i) (d : i ≤ k) :
    H.h.v i j p ≫ Y.d j i + X.d i l ≫ H.h.v l i q = f.f i - g.f i :=
  homotopy_eqn_iff.mp H.eqn _ _ _ _ _ d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
