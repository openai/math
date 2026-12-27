module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.FullSubcategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.Basic.NNReal.Basic

/-!
# Grading: finite-support families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped NNReal

universe u v w

variable {I : Type w}

/-- Weights. Character weights allow tensor grading. -/
inductive SliceWeight (I : Type*)
  | plain (a : I → ℝ≥0ˣ)
  | char [AddCommMonoid I] (w : Multiplicative I →* ℝ≥0ˣ)

namespace SliceWeight

def val (a : SliceWeight I) (i : I) : ℝ≥0ˣ :=
  match a with
  | plain a => a i
  | char w => w (Multiplicative.ofAdd i)

def scale (a : SliceWeight I) (i : I) : ℝ := (a.val i : ℝ≥0)

lemma pos (a : SliceWeight I) (i : I) : 0 < a.scale i :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))

end SliceWeight

variable (a : SliceWeight I) (C : I → Type u)
variable [∀ i, Category.{v} (C i)]

/-- Finite support families. Weights are phantom until we install length. -/
structure Slices (a : SliceWeight I) (C : I → Type u) [∀ i, Category.{v} (C i)] where
  pieces : ∀ i, C i
  finite : Set.Finite {i | ¬ IsZero (pieces i)}

/-- Graded objects. -/
abbrev Pieces [AddCommMonoid I] (w : Multiplicative I →* ℝ≥0ˣ)
    (D : Type u) [Category.{v} D] :=
  Slices (.char w) (fun _ => D)

namespace Slices

variable {a C} in
structure Hom (X Y : Slices a C) where
  hom : ∀ i, X.pieces i ⟶ Y.pieces i

instance : Category.{max w v} (Slices a C) where
  Hom := Hom
  id X := ⟨fun i => 𝟙 (X.pieces i)⟩
  comp f g := ⟨fun i => f.hom i ≫ g.hom i⟩
  id_comp f := congrArg Hom.mk (funext fun i => Category.id_comp (f.hom i))
  comp_id f := congrArg Hom.mk (funext fun i => Category.comp_id (f.hom i))
  assoc f g h := congrArg Hom.mk (funext fun i => Category.assoc (f.hom i) (g.hom i) (h.hom i))

/-- Inclusion into the unrestricted product category. -/
def incl : Slices a C ⥤ ∀ i, C i where
  obj := pieces
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (incl a C).Faithful where
  map_injective := by rintro _ _ ⟨_⟩ ⟨_⟩ rfl; rfl

instance : (incl a C).Full where
  map_surjective f := ⟨⟨f⟩, rfl⟩

/-- Evaluation at a grade. -/
def eval (i : I) : Slices a C ⥤ C i := incl a C ⋙ Pi.eval C i

variable {a C} {X Y Z : Slices a C}

@[simp] lemma incl_obj (X : Slices a C) : (incl a C).obj X = X.pieces := rfl

@[simp] lemma incl_map (f : X ⟶ Y) : (incl a C).map f = f.hom := rfl

@[simp] lemma eval_obj (X : Slices a C) (i : I) :
    (eval a C i).obj X = X.pieces i := rfl

@[simp] lemma eval_map (f : X ⟶ Y) (i : I) :
    (eval a C i).map f = f.hom i := rfl

@[ext] lemma hom_ext {f g : X ⟶ Y} (h : ∀ i, f.hom i = g.hom i) : f = g :=
  (incl a C).map_injective (funext h)

@[simp] lemma id_hom (X : Slices a C) (i : I) : (𝟙 X : X ⟶ X).hom i = 𝟙 (X.pieces i) := rfl

@[simp] lemma comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) :
    (f ≫ g).hom i = f.hom i ≫ g.hom i := rfl

/-- Assembling isomorphisms. -/
def iso (e : ∀ i, X.pieces i ≅ Y.pieces i) : X ≅ Y where
  hom := ⟨fun i => (e i).hom⟩
  inv := ⟨fun i => (e i).inv⟩
  hom_inv_id := hom_ext fun i => (e i).hom_inv_id
  inv_hom_id := hom_ext fun i => (e i).inv_hom_id

def support (X : Slices a C) : Finset I := X.finite.toFinset

lemma mem_support {i : I} : i ∈ X.support ↔ ¬ IsZero (X.pieces i) :=
  X.finite.mem_toFinset

lemma notMem_support {i : I} : i ∉ X.support ↔ IsZero (X.pieces i) :=
  mem_support.not.trans not_not

section

variable [∀ i, Preadditive (C i)]

def homEquiv : (X ⟶ Y) ≃ (∀ i, X.pieces i ⟶ Y.pieces i) :=
  ⟨Hom.hom, Hom.mk, fun _ => rfl, fun _ => rfl⟩

instance : Preadditive (Slices a C) where
  homGroup _ _ := homEquiv.addCommGroup
  add_comp _ _ _ f g h := hom_ext fun i =>
    Preadditive.add_comp _ _ _ (f.hom i) (g.hom i) (h.hom i)
  comp_add _ _ _ f g h := hom_ext fun i =>
    Preadditive.comp_add _ _ _ (f.hom i) (g.hom i) (h.hom i)

instance : (incl a C).Additive where
  map_add := rfl

instance (i : I) : (eval a C i).Additive where
  map_add := rfl

@[simp] lemma zero_hom (i : I) : (0 : X ⟶ Y).hom i = 0 := rfl

@[simp] lemma add_hom (f g : X ⟶ Y) (i : I) : (f + g).hom i = f.hom i + g.hom i := rfl

lemma isZero_iff : IsZero X ↔ ∀ i, IsZero (X.pieces i) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h i => congrArg (fun f : X ⟶ X => f.hom i) h, fun h => hom_ext h⟩

def sumFrame (s : ∀ i, SumFrame (X.pieces i) (Y.pieces i) (Z.pieces i)) :
    SumFrame X Y Z where
  inl := ⟨fun i => (s i).inl⟩
  inr := ⟨fun i => (s i).inr⟩
  fst := ⟨fun i => (s i).fst⟩
  snd := ⟨fun i => (s i).snd⟩
  total := hom_ext fun i => (s i).total
  inl_fst := hom_ext fun i => (s i).inl_fst
  inl_snd := hom_ext fun i => (s i).inl_snd
  inr_fst := hom_ext fun i => (s i).inr_fst
  inr_snd := hom_ext fun i => (s i).inr_snd

end

variable (C) in
def finiteSupport : ObjectProperty (∀ i, C i) :=
  fun X => Set.Finite {i | ¬ IsZero (X i)}

variable [∀ i, Abelian (C i)]

open scoped ZeroObject

instance : (finiteSupport C).IsSerreClass where
  exists_zero := ⟨fun _ => 0, Pi.isZero_iff.mpr fun _ => isZero_zero _, Set.finite_empty.subset
    fun _ h => (h (isZero_zero _)).elim⟩
  prop_of_mono f _ h := Set.Finite.subset h fun i hn hz => by
    have := (Pi.mono_iff f).mp inferInstance i
    exact hn (IsZero.of_mono (f i) hz)
  prop_of_epi f _ h := Set.Finite.subset h fun i hn hz => by
    have := (Pi.epi_iff f).mp inferInstance i
    exact hn (IsZero.of_epi (f i) hz)
  prop_X₂_of_shortExact {S} hs h k := by
    refine (Set.Finite.union h k).subset fun i hn => ?_
    change (¬ IsZero (S.X₁ i)) ∨ ¬ IsZero (S.X₃ i)
    by_contra! hz
    exact hn ((hs.exact.map (Pi.eval C i)).isZero_X₂ (hz.1.eq_of_src ..) (hz.2.eq_of_tgt ..))

variable (a C) in
def toFinite : Slices a C ⥤ (finiteSupport C).FullSubcategory :=
  (finiteSupport C).lift (incl a C) (fun X => X.finite)

instance : (toFinite a C).IsEquivalence where
  faithful := ⟨fun h => (incl a C).map_injective (congrArg (finiteSupport C).ι.map h)⟩
  full := ⟨fun f => ⟨⟨f.hom⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X.obj, X.property⟩, ⟨Iso.refl _⟩⟩⟩

instance : Abelian (Slices a C) :=
  letI : HasFiniteProducts (Slices a C) := ⟨fun _ =>
    Adjunction.hasLimitsOfShape_of_equivalence (toFinite a C)⟩
  abelianOfEquivalence (toFinite a C)

instance : PreservesFiniteLimits (incl a C) :=
  comp_preservesFiniteLimits (toFinite a C) ((finiteSupport C).ι)

instance : PreservesFiniteColimits (incl a C) :=
  comp_preservesFiniteColimits (toFinite a C) ((finiteSupport C).ι)

instance (i : I) : PreservesFiniteLimits (eval a C i) :=
  comp_preservesFiniteLimits (incl a C) (Pi.eval C i)

instance (i : I) : PreservesFiniteColimits (eval a C i) :=
  comp_preservesFiniteColimits (incl a C) (Pi.eval C i)

lemma mono_iff (f : X ⟶ Y) : Mono f ↔ ∀ i, Mono (f.hom i) :=
  ⟨fun _ => (Pi.mono_iff ((incl a C).map f)).mp inferInstance,
   fun h => (incl a C).mono_of_mono_map ((Pi.mono_iff _).mpr h)⟩

lemma epi_iff (f : X ⟶ Y) : Epi f ↔ ∀ i, Epi (f.hom i) :=
  ⟨fun _ => (Pi.epi_iff ((incl a C).map f)).mp inferInstance,
   fun h => (incl a C).epi_of_epi_map ((Pi.epi_iff _).mpr h)⟩

variable {D : Type*} [Category* D]

lemma preservesFiniteLimits (F : D ⥤ Slices a C)
    (h : ∀ i, PreservesFiniteLimits (F ⋙ eval a C i)) : PreservesFiniteLimits F := by
  have := Pi.preservesFiniteLimitsOfEval (F ⋙ incl a C) h
  exact preservesFiniteLimits_of_reflects_of_preserves F (incl a C)

lemma preservesFiniteColimits (F : D ⥤ Slices a C)
    (h : ∀ i, PreservesFiniteColimits (F ⋙ eval a C i)) : PreservesFiniteColimits F := by
  have := Pi.preservesFiniteColimitsOfEval (F ⋙ incl a C) h
  exact preservesFiniteColimits_of_reflects_of_preserves F (incl a C)

/-- Component cut. -/
def part (s : Subobject X) (i : I) : Subobject (X.pieces i) :=
  s.fmap (eval a C i)

lemma part_eq (s : Subobject X) (i : I) :
    part s i = (s.fmap (incl a C)).evalPi i :=
  Subobject.fmap_comp (incl a C) (Pi.eval C i) s

lemma le_iff {s t : Subobject X} : s ≤ t ↔ ∀ i, part s i ≤ part t i := by
  rw [← Subobject.fmap_le_fmap_iff (incl a C), Subobject.le_iff_evalPi]
  simp only [part_eq]

lemma part_ext {s t : Subobject X} (h : ∀ i, part s i = part t i) : s = t :=
  le_antisymm (le_iff.mpr fun i => (h i).le) (le_iff.mpr fun i => (h i).ge)

lemma fmap_incl_surjective (X : Slices a C) :
    Function.Surjective (Subobject.fmap (incl a C) (X := X)) := by
  intro s
  let Y : Slices a C := ⟨s, (finiteSupport C).prop_of_mono s.arrow X.finite⟩
  let f : Y ⟶ X := ⟨s.arrow⟩
  refine ⟨imageSubobject f, ?_⟩
  rw [Subobject.fmap_image]
  change imageSubobject s.arrow = s
  rw [imageSubobject_mono, Subobject.mk_arrow]

lemma part_surjective (X : Slices a C) : Function.Surjective (part (X := X)) := by
  intro t
  obtain ⟨s, hs⟩ := fmap_incl_surjective X (Subobject.pi t)
  exact ⟨s, funext fun i => by erw [part_eq, hs, Subobject.evalPi_pi]⟩

def cuts (X : Slices a C) : Subobject X ≃o ∀ i, Subobject (X.pieces i) where
  toEquiv := Equiv.ofBijective part ⟨fun _ _ h => part_ext (congrFun h), part_surjective X⟩
  map_rel_iff' := le_iff.symm

lemma cuts_apply (s : Subobject X) : cuts X s = part s := rfl

@[simp] lemma part_cuts_symm (t : ∀ i, Subobject (X.pieces i)) (i : I) :
    part ((cuts X).symm t) i = t i :=
  congrFun ((cuts X).apply_symm_apply t) i

@[simp] lemma part_push (s : Subobject X) (f : X ⟶ Y) (i : I) :
    part (s.push f) i = (part s i).push (f.hom i) :=
  Subobject.fmap_push (eval a C i) f s

@[simp] lemma part_pull (s : Subobject Y) (f : X ⟶ Y) (i : I) :
    part (s.pull f) i = (part s i).pull (f.hom i) :=
  Subobject.fmap_pull (eval a C i) f s

@[simp] lemma part_image (f : X ⟶ Y) (i : I) :
    part (imageSubobject f) i = imageSubobject (f.hom i) :=
  Subobject.fmap_image (eval a C i) f

@[simp] lemma part_top (X : Slices a C) (i : I) :
    part (⊤ : Subobject X) i = ⊤ :=
  Subobject.fmap_top (eval a C i)

@[simp] lemma part_bot (X : Slices a C) (i : I) :
    part (⊥ : Subobject X) i = ⊥ :=
  Subobject.fmap_bot (eval a C i)

@[simp] lemma part_inf (s t : Subobject X) (i : I) :
    part (s ⊓ t) i = part s i ⊓ part t i :=
  Subobject.fmap_inf (eval a C i) s t

@[simp] lemma part_sup (s t : Subobject X) (i : I) :
    part (s ⊔ t) i = part s i ⊔ part t i :=
  Subobject.fmap_sup (eval a C i) s t

/-- Assemble functors. -/
def assemble (F : ∀ i, D ⥤ C i) (h : ∀ X, finiteSupport C (fun i => (F i).obj X)) :
    D ⥤ Slices a C where
  obj X := ⟨_, h X⟩
  map f := ⟨fun i => (F i).map f⟩
  map_id X := hom_ext fun i => (F i).map_id X
  map_comp f g := hom_ext fun i => (F i).map_comp f g

omit [∀ i, Abelian (C i)] in
lemma assemble_eval (F : ∀ i, D ⥤ C i) (h) (i : I) :
    assemble (a := a) F h ⋙ eval a C i = F i := rfl

variable (C) in
def axis (i j : I) : C i ⥤ C j :=
  open scoped Classical in Function.update (fun j => ((CategoryTheory.Functor.const (C i)).obj (0 : C j))) i (𝟭 (C i)) j

variable (a C)

def single (i : I) : C i ⥤ Slices a C :=
  assemble (axis C i) (fun X => (Set.finite_singleton i).subset fun j hn => by
    simp only [Set.mem_singleton_iff]
    by_contra h
    apply hn
    change IsZero ((axis C i j).obj X)
    classical
    rw [axis, Function.update_of_ne h]
    exact isZero_zero (C j))

lemma single_eval (i : I) :
    single a C i ⋙ eval a C i = 𝟭 (C i) := by
  classical
  rw [single, assemble_eval, axis, Function.update_self]

lemma single_eval_ne {i j : I} (h : j ≠ i) :
    single a C i ⋙ eval a C j = (CategoryTheory.Functor.const (C i)).obj 0 := by
  classical
  rw [single, assemble_eval, axis, Function.update_of_ne h]

instance (i : I) : PreservesFiniteLimits (single a C i) := by
  apply preservesFiniteLimits
  intro j
  obtain rfl | h := eq_or_ne j i
  · rw [single_eval]; infer_instance
  · rw [single_eval_ne _ _ h]
    exact ⟨fun _ => ⟨fun {_} => ⟨fun _ => ⟨⟨fun _ => 0,
      fun _ _ => (isZero_zero (C j)).eq_of_tgt ..,
      fun _ _ _ => (isZero_zero (C j)).eq_of_tgt ..⟩⟩⟩⟩⟩

instance (i : I) : PreservesFiniteColimits (single a C i) := by
  apply preservesFiniteColimits
  intro j
  obtain rfl | h := eq_or_ne j i
  · rw [single_eval]; infer_instance
  · rw [single_eval_ne _ _ h]
    exact ⟨fun _ => ⟨fun {_} => ⟨fun _ => ⟨⟨fun _ => 0,
      fun _ _ => (isZero_zero (C j)).eq_of_src ..,
      fun _ _ _ => (isZero_zero (C j)).eq_of_src ..⟩⟩⟩⟩⟩

def atSingle (i : I) (x : C i) : ((single a C i).obj x).pieces i ≅ x :=
  (eqToIso (single_eval a C i)).app x

@[reassoc] lemma atSingle_naturality (i : I) {x y : C i} (f : x ⟶ y) :
    ((single a C i).map f).hom i ≫ (atSingle a C i y).hom =
      (atSingle a C i x).hom ≫ f :=
  (eqToIso (single_eval a C i)).hom.naturality f

variable {a C}

/-- Concentrated in a degree. -/
@[mk_iff] structure InGrade (i : I) (X : Slices a C) : Prop where
  off : ∀ {j}, j ≠ i → IsZero (X.pieces j)

variable {i j : I}

omit [∀ i, Abelian (C i)] in
lemma inGrade_iff_support : InGrade i X ↔ X.support ⊆ {i} := by
  simp only [inGrade_iff, Finset.subset_iff, Finset.mem_singleton, ← notMem_support]
  exact ⟨fun h j hj => by_contra fun hn => h hn hj, fun h _ hn hm => hn (h hm)⟩

omit [∀ i, Abelian (C i)] in
lemma InGrade.hom_ext (hx : InGrade i X) {f g : X ⟶ Y} (h : f.hom i = g.hom i) : f = g := by
  refine Slices.hom_ext fun j => ?_
  obtain rfl | hj := eq_or_ne j i
  · exact h
  · exact (hx.off hj).eq_of_src ..

lemma InGrade.zero (hx : InGrade i X) (hy : InGrade j Y) (h : i ≠ j) (f : X ⟶ Y) : f = 0 :=
  hx.hom_ext ((hy.off h).eq_of_tgt ..)

lemma InGrade.of_mono (hy : InGrade i Y) (f : X ⟶ Y) [Mono f] : InGrade i X := by
  have := (mono_iff f).mp inferInstance
  exact ⟨fun {j} h => (hy.off h).of_mono (f.hom j)⟩

lemma InGrade.of_epi (hx : InGrade i X) (f : X ⟶ Y) [Epi f] : InGrade i Y := by
  have := (epi_iff f).mp inferInstance
  exact ⟨fun {j} h => (hx.off h).of_epi (f.hom j)⟩

variable (a C) in
lemma inGrade_single (i : I) (x : C i) : InGrade i ((single a C i).obj x) := by
  constructor
  intro j h
  change IsZero ((single a C i ⋙ eval a C j).obj x)
  rw [single_eval_ne _ _ h]
  exact isZero_zero (C j)

def InGrade.iso (hx : InGrade i X) (hy : InGrade i Y) (e : X.pieces i ≅ Y.pieces i) :
    X ≅ Y :=
  open scoped Classical in Slices.iso fun j =>
    if h : j = i then h ▸ e else (hx.off h).iso (hy.off h)

def InGrade.fromSingle (hx : InGrade i X) : (single a C i).obj (X.pieces i) ≅ X :=
  (inGrade_single ..).iso hx (atSingle ..)

variable (a C)

instance (i : I) : (single a C i).Faithful where
  map_injective {x y} f g h := by
    rw [← cancel_epi (atSingle a C i x).hom, ← atSingle_naturality, h, atSingle_naturality]

instance (i : I) : (single a C i).Full where
  map_surjective {x y} f := by
    refine ⟨(atSingle a C i x).inv ≫ f.hom i ≫ (atSingle a C i y).hom,
      (inGrade_single ..).hom_ext ?_⟩
    rw [← cancel_mono (atSingle a C i y).hom, atSingle_naturality, Iso.hom_inv_id_assoc]

lemma single_surjective (i : I) (x : C i) :
    Function.Surjective (Subobject.fmap (single a C i) (X := x)) := by
  intro s
  let e := ((inGrade_single ..).of_mono s.arrow).fromSingle
  refine ⟨imageSubobject ((single a C i).preimage (e.hom ≫ s.arrow)), ?_⟩
  rw [Subobject.fmap_image, Functor.map_preimage, imageSubobject_mono]
  exact Subobject.mk_eq_of_comm _ e rfl

def singleCuts (i : I) (x : C i) :
    Subobject x ≃o Subobject ((single a C i).obj x) where
  toEquiv := Equiv.ofBijective (Subobject.fmap (single a C i))
    ⟨Subobject.fmap_injective _, single_surjective a C i x⟩
  map_rel_iff' := Subobject.fmap_le_fmap_iff ..

instance (i : I) : (single a C i).Additive := Functor.additive_of_preserves_binary_products _

lemma singleCuts_apply (i : I) {x : C i} (s : Subobject x) :
    singleCuts a C i x s = s.fmap (single a C i) := rfl

variable {a C}

lemma induction [Nonempty I] {P : Slices a C → Prop}
    (base : ∀ i X, InGrade i X → P X)
    (add : ∀ {X Y Z}, SumFrame X Y Z → Disjoint X.support Y.support → P X → P Y → P Z)
    (X : Slices a C) : P X := by
  classical
  suffices ∀ s (X : Slices a C), X.support ⊆ s → P X from this _ X (by rfl)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro X h
    exact base (Classical.ofNonempty) X
      (inGrade_iff_support.mpr (h.trans (Finset.empty_subset _)))
  | @insert i s hi ih =>
    intro X h
    let l j := if j = i then X.pieces j else 0
    let r j := if j = i then 0 else X.pieces j
    have hl (j) (n : j ≠ i) : IsZero (l j) := by simpa [l,n] using isZero_zero (C j)
    have hr (j) (n : ¬ j ∈ s) : IsZero (r j) := by
      unfold r
      split
      · exact isZero_zero _
      next e =>
        exact notMem_support.mp (fun h' => n ((Finset.mem_insert.mp (h h')).resolve_left e))
    let L : Slices a C := ⟨l, (Set.finite_singleton i).subset fun j hn =>
      by_contra fun ne => hn (hl j ne)⟩
    let R : Slices a C := ⟨r, s.finite_toSet.subset fun j hn =>
      by_contra fun ne => hn (hr j ne)⟩
    have hL : InGrade i L := ⟨hl _⟩
    have hR : R.support ⊆ s := fun j hj => by_contra fun ne =>
      (notMem_support (X := R)).mpr (hr j ne) hj
    refine add (sumFrame ?_)
      ((Finset.disjoint_singleton_left.mpr hi).mono (inGrade_iff_support.mp hL) hR)
      (base _ _ hL) (ih _ hR)
    intro j
    change SumFrame (l j) (r j) (X.pieces j)
    unfold l r
    split
    · exact SumFrame.zeroRight _ (isZero_zero _)
    · exact (SumFrame.zeroRight _ (isZero_zero _)).swap

omit [∀ i, Abelian (C i)] in
lemma InGrade.hom_ext' (hy : InGrade i Y) {f g : X ⟶ Y} (h : f.hom i = g.hom i) :
    f = g := by
  refine Slices.hom_ext fun j => ?_
  obtain rfl | hj := eq_or_ne j i
  · exact h
  · exact (hy.off hj).eq_of_tgt ..

/-- Extension by zero of a component map. -/
def atArrow (i : I) (f : X.pieces i ⟶ Y.pieces i) : X ⟶ Y :=
  open scoped Classical in ⟨Function.update (fun j => (0 : X.pieces j ⟶ Y.pieces j)) i f⟩

@[simp] lemma atArrow_apply (i : I) (f : X.pieces i ⟶ Y.pieces i) :
    (atArrow i f).hom i = f :=
  by simp [atArrow]

variable (a C)

/-- Summand inclusion. -/
def inPart (i : I) : eval a C i ⋙ single a C i ⟶ 𝟭 _ where
  app X := atArrow i (atSingle a C i _).hom
  naturality X Y f := (inGrade_single ..).hom_ext (by
    erw [comp_hom, comp_hom, atArrow_apply, atArrow_apply]
    exact atSingle_naturality a C i (f.hom i))

/-- Summand projection. -/
def outPart (i : I) : 𝟭 _ ⟶ eval a C i ⋙ single a C i where
  app X := atArrow i (atSingle a C i _).inv
  naturality X Y f := (inGrade_single ..).hom_ext' (by
    erw [comp_hom, comp_hom, atArrow_apply, atArrow_apply,
      Iso.comp_inv_eq, Category.assoc, atSingle_naturality a C i (f.hom i),
      Iso.inv_hom_id_assoc]
    rfl)

variable {a C}

lemma inPart_outPart (X : Slices a C) (i : I) :
    (inPart a C i).app X ≫ (outPart a C i).app X = 𝟙 _ :=
  (inGrade_single ..).hom_ext (by
    change (atArrow i _ ≫ atArrow i _).hom i = 𝟙 _
    erw [comp_hom, atArrow_apply, atArrow_apply, Iso.hom_inv_id])

lemma sum_hom {K : Type*} (s : Finset K) (f : K → (X ⟶ Y)) (i : I) :
    (∑ k ∈ s, f k).hom i = ∑ k ∈ s, (f k).hom i :=
  (eval a C i).map_sum _ _

lemma total (X : Slices a C) {s : Finset I} (hs : X.support ⊆ s) :
    (∑ i ∈ s, (show X ⟶ X from (outPart a C i).app X ≫ (inPart a C i).app X)) = 𝟙 X := by
  refine hom_ext fun i => ?_
  by_cases hi : i ∈ X.support
  · erw [sum_hom, id_hom, Finset.sum_eq_single_of_mem i (hs hi)]
    · change (atArrow i _ ≫ atArrow i _).hom i = 𝟙 _
      erw [comp_hom, atArrow_apply, atArrow_apply, Iso.inv_hom_id]
    · intro j _ ne
      have h : IsZero (((eval a C j ⋙ single a C j).obj X).pieces i) :=
        (inGrade_single ..).off ne.symm
      erw [comp_hom, h.eq_of_src (((inPart a C j).app X).hom i) 0, comp_zero]
  · exact (notMem_support.mp hi).eq_of_src ..

end Slices

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
