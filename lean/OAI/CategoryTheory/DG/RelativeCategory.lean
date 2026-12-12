import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
Localization at the weak equivalences of a relative category defines its homotopy category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

class Relative (C : Type u) [Category.{v} C] where
  weakEq : MorphismProperty C
  iso {x y : C} (f : x ⟶ y) [IsIso f] : weakEq f
  [three : weakEq.HasTwoOutOfThreeProperty]

attribute [instance] Relative.three

variable {C : Type u} [Category.{v} C] [Relative C]

abbrev equivs (C : Type u) [Category.{v} C] [Relative C] : MorphismProperty C :=
  Relative.weakEq

/-- `WeakEq f` means `f` is a weak equivalence. -/
def WeakEq {x y : C} (f : x ⟶ y) : Prop := equivs C f

instance : (equivs C).ContainsIdentities where
  id_mem _ := Relative.iso _

namespace WeakEq

variable {x y z : C}

theorem iso (f : x ⟶ y) [IsIso f] : WeakEq f := Relative.iso _

@[simp] theorem id (x : C) : WeakEq (𝟙 x) := iso _

theorem comp {f : x ⟶ y} {g : y ⟶ z} (hf : WeakEq f) (hg : WeakEq g) : WeakEq (f ≫ g) :=
  (equivs C).comp_mem f g hf hg

theorem left {f : x ⟶ y} {g : y ⟶ z} (hg : WeakEq g) : WeakEq (f ≫ g) ↔ WeakEq f :=
  (equivs C).postcomp_iff (W' := equivs C) f g hg

theorem right {f : x ⟶ y} {g : y ⟶ z} (hf : WeakEq f) : WeakEq (f ≫ g) ↔ WeakEq g :=
  (equivs C).precomp_iff (W' := equivs C) f g hf

end WeakEq

/-- Homotopy category of a relative category. -/
structure Ho (C : Type u) [Category.{v} C] [Relative C] where
  of ::
  obj : C

def Ho.hom (x y : Ho C) : Type (max u v) :=
  (equivs C).Q.obj x.obj ⟶ (equivs C).Q.obj y.obj

instance : Category (Ho C) where
  Hom := Ho.hom
  id x := 𝟙 ((equivs C).Q.obj x.obj)
  comp {x y z} f g :=
    (f : (equivs C).Q.obj x.obj ⟶ (equivs C).Q.obj y.obj) ≫
      (g : (equivs C).Q.obj y.obj ⟶ (equivs C).Q.obj z.obj)
  id_comp {x y} f := Category.id_comp
    (f : (equivs C).Q.obj x.obj ⟶ (equivs C).Q.obj y.obj)
  comp_id {x y} f := Category.comp_id
    (f : (equivs C).Q.obj x.obj ⟶ (equivs C).Q.obj y.obj)
  assoc {w x y z} f g h := Category.assoc
    (f : (equivs C).Q.obj w.obj ⟶ (equivs C).Q.obj x.obj)
    (g : (equivs C).Q.obj x.obj ⟶ (equivs C).Q.obj y.obj)
    (h : (equivs C).Q.obj y.obj ⟶ (equivs C).Q.obj z.obj)

abbrev DerivedHom (x y : C) := Ho.of x ⟶ Ho.of y

def ho {x y : C} (f : x ⟶ y) : Ho.of x ⟶ Ho.of y :=
  (equivs C).Q.map f

@[simp] theorem ho_id (x : C) : ho (𝟙 x) = 𝟙 _ := (equivs C).Q.map_id x

@[simp, reassoc] theorem ho_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ho (f ≫ g) = ho f ≫ ho g := (equivs C).Q.map_comp f g

def localizationFunctor (C : Type u) [Category.{v} C] [Relative C] : C ⥤ Ho C where
  obj := Ho.of
  map := ho

def WeakEq.isoHo {x y : C} {f : x ⟶ y} (w : WeakEq f) : Ho.of x ≅ Ho.of y where
  hom := ho f
  inv := (Localization.Construction.wIso f (show equivs C f from w)).inv
  hom_inv_id := (Localization.Construction.wIso f (show equivs C f from w)).hom_inv_id
  inv_hom_id := (Localization.Construction.wIso f (show equivs C f from w)).inv_hom_id

@[simp] theorem WeakEq.isoHo_hom {x y : C} {f : x ⟶ y} (w : WeakEq f) :
    w.isoHo.hom = ho f := rfl

theorem WeakEq.isIso {x y : C} {f : x ⟶ y} (w : WeakEq f) : IsIso (ho f) :=
  w.isoHo.isIso_hom

/-- Induction on composites of strict arrows and inverse weak equivalences. -/
@[elab_as_elim]
theorem DerivedHom.induct
    {P : ∀ {x y : C}, DerivedHom x y → Prop}
    (arr : ∀ {x y : C} (f : x ⟶ y), P (ho f))
    (rev : ∀ {x y : C} {f : x ⟶ y} (wf : WeakEq f), P wf.isoHo.inv)
    (comp : ∀ {x y z : C} (f : DerivedHom x y) (g : DerivedHom y z), P f → P g → P (f ≫ g))
    {x y : C} (f : DerivedHom x y) : P f := by
  let p : MorphismProperty (equivs C).Localization :=
    fun X Y g => @P ((Localization.Construction.objEquiv _).symm X)
      ((Localization.Construction.objEquiv _).symm Y) g
  have : p.IsStableUnderComposition := ⟨fun f g a b => comp f g a b⟩
  have h := Localization.Construction.morphismProperty_eq_top p (@arr) (fun _ _ _ wf => rev wf)
  suffices p (X := (equivs C).Q.obj x) (Y := (equivs C).Q.obj y) f from this
  rw [h]
  trivial

namespace Ho

variable {D : Type u'} [Category.{v'} D]

def ext (F : C ⥤ D) (h : (equivs C).IsInvertedBy F) : Ho C ⥤ D where
  obj x := F.obj x.obj
  map {x y} f := (Localization.Construction.lift F h).map
    (f : (equivs C).Q.obj x.obj ⟶ (equivs C).Q.obj y.obj)
  map_id x := (Localization.Construction.lift F h).map_id ((equivs C).Q.obj x.obj)
  map_comp {x y z} f g := (Localization.Construction.lift F h).map_comp
    (f : (equivs C).Q.obj x.obj ⟶ (equivs C).Q.obj y.obj)
    (g : (equivs C).Q.obj y.obj ⟶ (equivs C).Q.obj z.obj)

@[simp]
theorem ext_map_ho (F : C ⥤ D) (h : (equivs C).IsInvertedBy F)
    {x y : C} (f : x ⟶ y) : (ext F h).map (ho f) = F.map f := by
  simpa only [eqToHom_refl, comp_id, id_comp] using!
    Functor.congr_hom (Localization.Construction.fac F h) f

/-- To show naturality, sufficient on strict arrows. -/
theorem naturality (F G : Ho C ⥤ D)
    (τ : ∀ x : C, F.obj (of x) ⟶ G.obj (of x))
    (h : ∀ {x y : C} (f : x ⟶ y), F.map (ho f) ≫ τ y = τ x ≫ G.map (ho f))
    {x y : C} (f : DerivedHom x y) :
    F.map f ≫ τ y = τ x ≫ G.map f := by
  induction f using DerivedHom.induct with
  | arr g => exact h g
  | @rev x y g wg =>
    rw [← cancel_epi (F.map wg.isoHo.hom), ← assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, id_comp, ← assoc, WeakEq.isoHo_hom, h g, assoc, ← G.map_comp]
    simp only [← wg.isoHo_hom, Iso.hom_inv_id, G.map_id, comp_id]
  | comp f g ih jh => rw [F.map_comp, G.map_comp, assoc, jh, ← assoc, ih, assoc]

end Ho

variable {D : Type u'} [Category.{v'} D] [Relative D]

def Homotopical (F : C ⥤ D) : Prop :=
  ∀ ⦃x y : C⦄ {f : x ⟶ y}, WeakEq f → WeakEq (F.map f)

namespace Homotopical

variable {F : C ⥤ D} (d : Homotopical F)

/-- Action of a homotopical functor on derived morphisms. -/
def lift (d : Homotopical F) : Ho C ⥤ Ho D :=
  Ho.ext (F ⋙ localizationFunctor D) (fun _ _ _ wf => (d wf).isIso)

def map {x y : C} (d : Homotopical F) (f : DerivedHom x y) : DerivedHom (F.obj x) (F.obj y) :=
  d.lift.map f

@[simp] theorem lift_map {x y : C} (f : DerivedHom x y) :
    d.lift.map f = d.map f := rfl

@[simp] theorem map_ho {x y : C} (f : x ⟶ y) :
    d.map (ho f) = ho (F.map f) :=
  Ho.ext_map_ho _ _ _

@[simp] theorem map_id (x : C) :
    d.map (𝟙 (Ho.of x)) = 𝟙 _ :=
  d.lift.map_id (.of x)

@[simp, reassoc] theorem map_comp {x y z : C} (f : DerivedHom x y) (g : DerivedHom y z) :
    d.map (f ≫ g) = d.map f ≫ d.map g :=
  d.lift.map_comp f g

end Homotopical

@[implicit_reducible] def Relative.detect {I : Type u} {D : I → Type u'} [∀ i, Category.{v'} (D i)]
    [∀ i, Relative (D i)]
    {A : Type u''} [Category.{v''} A] (ev : ∀ i, A ⥤ D i) : Relative A where
  weakEq := fun _ _ f => ∀ i, WeakEq ((ev i).map f)
  iso _ _ _ := WeakEq.iso _
  three := {
    comp_mem := by
      intro _ _ _ f g hf hg i
      rw [map_comp]
      exact (hf i).comp (hg i)
    of_postcomp := by
      intro _ _ _ f g hg h i
      apply (hg i).left.mp
      rw [← map_comp]
      exact h i
    of_precomp := by
      intro _ _ _ f g hf h i
      apply (hf i).right.mp
      rw [← map_comp]
      exact h i
  }

@[implicit_reducible] def Relative.via {A : Type u'} [Category.{v'} A] (F : A ⥤ C) :
    Relative A where
  weakEq := (equivs C).inverseImage F
  iso _ _ := WeakEq.iso _

instance {J : Type u'} [Category.{v'} J] : Relative (J ⥤ C) :=
  Relative.detect fun x : J =>
    { obj := fun F => F.obj x, map := fun f => f.app x }

instance : Relative Cᵒᵖ where
  weakEq := (equivs C).op
  iso f _ := WeakEq.iso f.unop

end

end OAI.CategoryTheory.DG

/-!
## A criterion for deriving strict algebra

Rather than use two model structures on dg categories, and many more on diagram categories,
we only need a weak factorization (`HasCofFactorization`) with the right class closed under
sequential colimits. Then for weak equivalence provide `CofCategory`. See derived Kan
extension theory.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open Limits MorphismProperty

class HasCofFactorization (C : Type u) [Category.{v} C] where
  tf : MorphismProperty C
  [factor : HasFunctorialFactorization tf.llp tf]
  [retract : tf.IsStableUnderRetracts]
  [seq : tf.IsStableUnderColimitsOfShape ℕ]

attribute [instance] HasCofFactorization.factor HasCofFactorization.retract HasCofFactorization.seq

abbrev trivialFib (C : Type u) [Category.{v} C] [HasCofFactorization C] :=
  (HasCofFactorization.tf : MorphismProperty C)

abbrev cof (C : Type u) [Category.{v} C] [HasCofFactorization C] := (trivialFib C).llp

variable {C : Type u} [Category.{v} C]

/-- Cofibrant object. -/
def Cofibrant [HasCofFactorization C] [HasInitial C] (x : C) : Prop := cof C (initial.to x)

class CofCategory (C : Type u) [Category.{v} C] [HasCofFactorization C] [Relative C] : Prop where
  trivial : trivialFib C ≤ equivs C
  sat : ∀ {x y : C} (f : x ⟶ y), IsIso (ho f) → WeakEq f
  [seq : (equivs C).IsStableUnderColimitsOfShape ℕ]
  [coprod : IsStableUnderCoproducts.{0} (cof C ⊓ equivs C)]
  [push : (cof C ⊓ equivs C).IsStableUnderCobaseChange]

variable [HasCofFactorization C]

instance cof_wfs : IsWeakFactorizationSystem (cof C) (trivialFib C) :=
  IsWeakFactorizationSystem.mk' _ _ (fun _ p hi hp => hi p hp)

theorem trivialFib_weakEq [Relative C] [CofCategory C] {x y : C} {f : x ⟶ y}
    (hf : trivialFib C f) : WeakEq f :=
  CofCategory.trivial _ hf

end

end OAI.CategoryTheory.DG

/-! ## Strict localization property of `Ho` -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Localization

universe v v' u u'

variable (C : Type u) [Category.{v} C] [Relative C]
variable (D : Type u') [Category.{v'} D]

def Ho.strictUniversal :
    StrictUniversalPropertyFixedTarget (localizationFunctor C) (equivs C) D where
  inverts _ _ _ w := WeakEq.isIso w
  lift := Ho.ext
  fac F hF := by
    refine _root_.CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
    simp
    exact ext_map_ho F hF f
  uniq F G h := by
    have e (x : Ho C) : F.obj x = G.obj x :=
      Functor.congr_obj h x.obj
    refine _root_.CategoryTheory.Functor.ext e ?_
    rintro ⟨x⟩ ⟨y⟩ f
    rw [← assoc]
    apply (Iso.eq_comp_inv (eqToIso (e (Ho.of y)))).mpr
    apply Ho.naturality F G (fun z => eqToHom (e (Ho.of z))) _ f
    intro x y g
    apply (Iso.eq_comp_inv (eqToIso (e (Ho.of y)))).mp
    rw [assoc]
    exact Functor.congr_hom h g

instance : (localizationFunctor C).IsLocalization (equivs C) :=
  .mk' _ _ (Ho.strictUniversal C _) (Ho.strictUniversal C _)

end

end OAI.CategoryTheory.DG

/-! Formal zigzags of weak equivalences. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category

universe v u
variable {C : Type u} [Category.{v} C] [Relative C]

inductive WeakZigzag (x : C) : C → Type (max v u)
  | refl : WeakZigzag x x
  | fwd {y z} : {f : y ⟶ z} → WeakZigzag x y → WeakEq f → WeakZigzag x z
  | bwd {y z} : {f : z ⟶ y} → WeakZigzag x y → WeakEq f → WeakZigzag x z

namespace WeakZigzag
variable {x y z : C}

def forward {f : x ⟶ y} (h : WeakEq f) : WeakZigzag x y :=
  refl.fwd h

def backward {f : y ⟶ x} (h : WeakEq f) : WeakZigzag x y :=
  refl.bwd h

def append (p : WeakZigzag x y) {z} (q : WeakZigzag y z) : WeakZigzag x z :=
  WeakZigzag.rec (motive := fun z _ => WeakZigzag x z)
    p (fun _ h ih => ih.fwd h) (fun _ h ih => ih.bwd h) q

theorem refl_append (p : WeakZigzag x y) : refl.append p = p := by
  induction p with
  | refl => rfl
  | fwd p h ih => exact congrArg (·.fwd h) ih
  | bwd p h ih => exact congrArg (·.bwd h) ih

def symm (p : WeakZigzag x y) : WeakZigzag y x :=
  WeakZigzag.rec (motive := fun z _ => WeakZigzag z x) refl
    (fun _ h ih => (backward h).append ih) (fun _ h ih => (forward h).append ih) p

/-- Read as an isomorphism. -/
def iso (p : WeakZigzag x y) : Ho.of x ≅ Ho.of y :=
  WeakZigzag.rec (motive := fun z _ => Ho.of x ≅ Ho.of z) (.refl _)
    (fun _ h ih => ih ≪≫ h.isoHo)
    (fun _ h ih => ih ≪≫ h.isoHo.symm) p

theorem iso_append (p : WeakZigzag x y) (q : WeakZigzag y z) :
    (p.append q).iso = p.iso ≪≫ q.iso := by
  induction q with
  | refl => exact (Iso.trans_refl p.iso).symm
  | fwd q h ih =>
    change (p.append q).iso ≪≫ h.isoHo = _
    rw [ih]
    exact Iso.trans_assoc ..
  | bwd q h ih =>
    change (p.append q).iso ≪≫ h.isoHo.symm = _
    rw [ih]
    exact Iso.trans_assoc ..

theorem iso_forward {f : x ⟶ y} (h : WeakEq f) :
    (forward h).iso = h.isoHo := Iso.refl_trans _

theorem iso_backward {f : y ⟶ x} (h : WeakEq f) :
    (backward h).iso = h.isoHo.symm := Iso.refl_trans _

theorem iso_symm (p : WeakZigzag x y) :
    p.symm.iso = p.iso.symm := by
  induction p with
  | refl => rfl
  | fwd p h ih =>
    change ((backward h).append p.symm).iso = _
    rw [iso_append, ih, iso_backward]
    rfl
  | bwd p h ih =>
    change ((forward h).append p.symm).iso = _
    rw [iso_append, ih, iso_forward]
    rfl

variable {D : Type*} [Category* D] [Relative D]
  {F : C ⥤ D} (d : Homotopical F)

def map (p : WeakZigzag x y) : WeakZigzag (F.obj x) (F.obj y) :=
  WeakZigzag.rec (motive := fun z _ => WeakZigzag (F.obj x) (F.obj z)) .refl
    (fun _ h ih => ih.fwd (d h))
    (fun _ h ih => ih.bwd (d h)) p

theorem iso_map_single {f : x ⟶ y} (h : WeakEq f) :
    (d h).isoHo = d.lift.mapIso h.isoHo :=
  Iso.ext (d.map_ho _).symm

theorem iso_map (p : WeakZigzag x y) :
    (p.map d).iso = d.lift.mapIso p.iso := by
  induction p with
  | refl => exact (d.lift.mapIso_refl _).symm
  | fwd p h ih =>
    change (p.map d).iso ≪≫ (d h).isoHo = _
    rw [ih, iso_map_single]
    exact (d.lift.mapIso_trans p.iso h.isoHo).symm
  | bwd p h ih =>
    change (p.map d).iso ≪≫ (d h).isoHo.symm = _
    rw [ih, iso_map_single]
    exact (d.lift.mapIso_trans p.iso h.isoHo.symm).symm

end WeakZigzag

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

universe v' u' v'' u''

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {I : Type u''} [Category.{v''} I]

structure FullSubcat (P : ObjectProperty C) where
  val : C
  prop : P val

namespace FullSubcat
variable {P : ObjectProperty C}

variable [Relative C]

structure Hom (X Y : FullSubcat P) where
  val : X.val ⟶ Y.val
  prop : WeakEq val

theorem Hom.ext {X Y : FullSubcat P} {f g : Hom X Y} (e : f.val = g.val) : f = g := by
  cases f; cases g; cases e; rfl

instance : Category (FullSubcat P) where
  Hom := Hom
  id _ := ⟨𝟙 _, WeakEq.id _⟩
  comp f g := ⟨f.val ≫ g.val, f.prop.comp g.prop⟩
  id_comp _ := Hom.ext (id_comp _)
  comp_id _ := Hom.ext (comp_id _)
  assoc _ _ _ := Hom.ext (assoc ..)

theorem hom_ext {X Y : FullSubcat P} {f g : X ⟶ Y} (e : f.val = g.val) : f = g :=
  Hom.ext e

def forget (P : ObjectProperty C) : FullSubcat P ⥤ C where
  obj X := X.val
  map f := f.val

instance : (forget P).Faithful where
  map_injective h := hom_ext h

def isoMk {X Y : FullSubcat P} (e : X.val ≅ Y.val) : X ≅ Y where
  hom := ⟨e.hom, WeakEq.iso _⟩
  inv := ⟨e.inv, WeakEq.iso _⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

instance : (forget P).ReflectsIsomorphisms where
  reflects f h :=
    have : IsIso f.val := h
    (isoMk (asIso f.val)).isIso_hom

theorem isIso_iff {X Y : FullSubcat P} (f : X ⟶ Y) : IsIso f ↔ IsIso f.val :=
  ⟨fun _ => inferInstanceAs (IsIso ((forget P).map f)),
   fun h => by
     have : IsIso ((forget P).map f) := h
     exact ReflectsIsomorphisms.reflects (forget P) f⟩

/-- Lift a diagram. -/
def lift (F : I ⥤ C) (h : ∀ i, P (F.obj i)) (w : ∀ {i j} (f : i ⟶ j), WeakEq (F.map f)) :
    I ⥤ FullSubcat P where
  obj i := ⟨_, h i⟩
  map f := ⟨_, w f⟩
  map_id i := hom_ext (F.map_id i)
  map_comp f g := hom_ext (F.map_comp f g)

def liftNat {F G : I ⥤ FullSubcat P} (f : F ⋙ forget P ⟶ G ⋙ forget P)
    (w : ∀ i, WeakEq (f.app i)) : F ⟶ G where
  app i := ⟨_, w i⟩
  naturality _ _ g := hom_ext (f.naturality g)

variable [Relative D] {Q : ObjectProperty D}

/-- Object property is homotopy invariant on weak equivalences. -/
def WeakEqInvariant (P : ObjectProperty C) : Prop :=
  ∀ ⦃x y : C⦄ {f : x ⟶ y}, WeakEq f → (P x ↔ P y)

def map (F : C ⥤ D) (w : Homotopical F) (h : ∀ x, P x → Q (F.obj x)) :
    FullSubcat P ⥤ FullSubcat Q :=
  lift (forget P ⋙ F) (fun x => h x.val x.prop) (fun f => w f.prop)

lemma zigzag_of_span (p : WeakEqInvariant P) {F G : I ⥤ FullSubcat P} (H : I ⥤ C)
    (f : H ⟶ F ⋙ forget P) (g : H ⟶ G ⋙ forget P)
    (a : ∀ i, WeakEq (f.app i)) (b : ∀ i, WeakEq (g.app i)) :
    Zigzag F G := by
  let hx (i) : P (H.obj i) := (p (a i)).mpr (F.obj i).prop
  have w {i j} (h : i ⟶ j) : WeakEq (H.map h) := by
    apply (a j).left.mp
    rw [f.naturality]
    exact (a i).comp (F.map h).prop
  let F' : I ⥤ FullSubcat P := lift H hx w
  exact Zigzag.of_inv_hom (liftNat (F := F') f a) (liftNat g b)

lemma zigzag_of_cospan (p : WeakEqInvariant P) {F G : I ⥤ FullSubcat P} (H : I ⥤ C)
    (f : F ⋙ forget P ⟶ H) (g : G ⋙ forget P ⟶ H)
    (a : ∀ i, WeakEq (f.app i)) (b : ∀ i, WeakEq (g.app i)) :
    Zigzag F G := by
  let hx (i) : P (H.obj i) := (p (a i)).mp (F.obj i).prop
  have w {i j} (h : i ⟶ j) : WeakEq (H.map h) := by
    apply (a i).right.mp
    rw [← f.naturality]
    exact (F.map h).prop.comp (a j)
  let F' : I ⥤ FullSubcat P := lift H hx w
  exact Zigzag.of_hom_inv (liftNat (G := F') f a) (liftNat g b)

end FullSubcat

end

end OAI.CategoryTheory.DG
