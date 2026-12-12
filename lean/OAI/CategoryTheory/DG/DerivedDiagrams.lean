import OAI.CategoryTheory.DG.RelativeCategory

/-!
Restriction, evaluation and constant diagrams induce functors on homotopy categories of diagrams.
-/

/-! Our Kan extension calculations all take place at derivator level. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [Relative C]
  {D : Type u'} [Category.{v'} D] [Relative D]
  {E : Type u''} [Category.{v''} E] [Relative E]

structure HoAction (F : C → D) where
  map {x y} (f : DerivedHom x y) : DerivedHom (F x) (F y)
  id (x) : map (𝟙 (Ho.of x)) = 𝟙 _
  comp {x y z} (f : DerivedHom x y) (g : DerivedHom y z) : map (f ≫ g) = map f ≫ map g

namespace HoAction

attribute [simp] id comp
attribute [reassoc] comp

variable {F : C → D}

instance : CoeFun (HoAction F) (fun _ => ∀ {x y}, DerivedHom x y → DerivedHom (F x) (F y)) where
  coe := map

variable (T : HoAction F)

def functor : Ho C ⥤ Ho D where
  obj x := .of (F x.obj)
  map f := T f
  map_id x := T.id x.obj
  map_comp f g := T.comp f g

instance isIso {x y} (f : DerivedHom x y) [IsIso f] : IsIso (T f) :=
  inferInstanceAs (IsIso (T.functor.map f))

def refl : HoAction (fun x : C => x) := ⟨fun f => f, fun _ => rfl, fun _ _ => rfl⟩

def trans {G : D → E} (T : HoAction F) (U : HoAction G) : HoAction (fun x => G (F x)) where
  map f := U (T f)
  id _ := by simp
  comp _ _ := by simp

@[simp]
theorem refl_apply {x y : C} (f : DerivedHom x y) : refl f = f := rfl

@[simp]
theorem trans_apply {G : D → E} (U : HoAction G) {x y} (f : DerivedHom x y) :
    T.trans U f = U (T f) := rfl

theorem natural {G : C → D} (U : HoAction G)
    (t : ∀ x, DerivedHom (F x) (G x))
    (h : ∀ {x y} (f : x ⟶ y), T (ho f) ≫ t y = t x ≫ U (ho f))
    {x y} (f : DerivedHom x y) :
    T f ≫ t y = t x ≫ U f :=
  Ho.naturality T.functor U.functor t h f

theorem same (U : HoAction F)
    (h : ∀ {x y} (f : x ⟶ y), T (ho f) = U (ho f))
    {x y} (f : DerivedHom x y) :
    T f = U f := by
  simpa using T.natural U (fun _ => 𝟙 _) (fun _ => by simp [h]) f

@[ext]
theorem ext {T U : HoAction F} (h : ∀ {x y} (f : x ⟶ y), T (ho f) = U (ho f)) :
    T = U := by
  have h' : @map _ _ _ _ _ _ _ T = @map _ _ _ _ _ _ _ U := by
    funext _ _ f
    exact T.same U h f
  cases T; cases U
  cases h'; rfl

end HoAction

def Homotopical.hoAction {F : C ⥤ D} (d : Homotopical F) : HoAction F.obj where
  map := d.map
  id := d.map_id
  comp := d.map_comp

@[simp]
theorem Homotopical.hoAction_apply {F : C ⥤ D} (d : Homotopical F) {x y} (f : DerivedHom x y) :
    d.hoAction f = d.map f := rfl

section

variable {F : C → D} {x : D} {y : C}

structure UniversalArrow (T : HoAction F) (f : DerivedHom x (F y)) : Prop where
  exists_desc : ∀ {z} (g : DerivedHom x (F z)), ∃ a : DerivedHom y z, f ≫ T a = g
  ext : ∀ {z} {a b : DerivedHom y z}, f ≫ T a = f ≫ T b → a = b

namespace UniversalArrow

variable {T : HoAction F} {f : DerivedHom x (F y)} (h : UniversalArrow T f)

def desc {z} (h : UniversalArrow T f) (g : DerivedHom x (F z)) : DerivedHom y z :=
  (h.exists_desc g).choose

@[reassoc (attr := simp)]
theorem fac {z} (g : DerivedHom x (F z)) :
    f ≫ T (h.desc g) = g :=
  (h.exists_desc g).choose_spec

theorem isIso_desc {z} {g : DerivedHom x (F z)} (k : UniversalArrow T g) :
    IsIso (h.desc g) :=
  ⟨k.desc f, h.ext (by simp), k.ext (by simp)⟩

theorem of_bijective (h : ∀ z, Function.Bijective (fun a : DerivedHom y z => f ≫ T a)) :
    UniversalArrow T f where
  exists_desc {_} := (h _).2
  ext e := (h _).1 e

include h

theorem post {z} (a : DerivedHom y z) [IsIso a] : UniversalArrow T (f ≫ T a) where
  exists_desc g := ⟨inv a ≫ h.desc g, by simp [-HoAction.comp, ← T.comp]⟩
  ext u := (cancel_epi a).mp (h.ext (by simpa using u))

theorem pre {w} (b : DerivedHom w x) [IsIso b] : UniversalArrow T (b ≫ f) where
  exists_desc g := ⟨h.desc (inv b ≫ g), by simp⟩
  ext u := h.ext ((cancel_epi b).mp (by simpa using u))

theorem post_iff {z} (a : DerivedHom y z) :
    UniversalArrow T (f ≫ T a) ↔ IsIso a := by
  refine ⟨fun k => ?_, fun _ => h.post a⟩
  have e : h.desc (f ≫ T a) = a := h.ext (by simp)
  rw [← e]
  exact h.isIso_desc k

theorem iff_isIso_desc {z} (g : DerivedHom x (F z)) :
    UniversalArrow T g ↔ IsIso (h.desc g) := by
  simpa using h.post_iff (h.desc g)

theorem trans_iff {G : E → C} (U : HoAction G) {z} (g : DerivedHom y (G z)) :
    UniversalArrow (U.trans T) (f ≫ T g) ↔ UniversalArrow U g := by
  constructor
  · intro k
    constructor
    · intro _ b
      obtain ⟨a, ha⟩ := k.exists_desc (f ≫ T b)
      exact ⟨a, h.ext (by simpa using ha)⟩
    · intro _ a b e
      apply k.ext
      simp [-HoAction.comp, ← T.comp, e]
  · intro k
    constructor
    · intro _ b
      exact ⟨k.desc (h.desc b), by simp [-HoAction.comp, ← T.comp]⟩
    · intro _ a b e
      exact k.ext (h.ext (by simpa using e))

end UniversalArrow

structure CouniversalArrow (T : HoAction F) (f : DerivedHom (F y) x) : Prop where
  exists_lift : ∀ {z} (g : DerivedHom (F z) x), ∃ a : DerivedHom z y, T a ≫ f = g
  ext : ∀ {z} {a b : DerivedHom z y}, T a ≫ f = T b ≫ f → a = b

namespace CouniversalArrow

variable {T : HoAction F} {f : DerivedHom (F y) x} (h : CouniversalArrow T f)

def lift {z} (h : CouniversalArrow T f) (g : DerivedHom (F z) x) : DerivedHom z y :=
  (h.exists_lift g).choose

@[reassoc (attr := simp)]
theorem fac {z} (g : DerivedHom (F z) x) :
    T (h.lift g) ≫ f = g :=
  (h.exists_lift g).choose_spec

theorem isIso_lift {z} {g : DerivedHom (F z) x} (k : CouniversalArrow T g) :
    IsIso (h.lift g) :=
  ⟨k.lift f, k.ext (by simp), h.ext (by simp)⟩

theorem of_bijective (h : ∀ z, Function.Bijective (fun a : DerivedHom z y => T a ≫ f)) :
    CouniversalArrow T f where
  exists_lift {_} := (h _).2
  ext e := (h _).1 e

include h

theorem pre {z} (a : DerivedHom z y) [IsIso a] : CouniversalArrow T (T a ≫ f) where
  exists_lift g := ⟨h.lift g ≫ inv a, by rw [← assoc, ← T.comp, assoc]; simp⟩
  ext u := (cancel_mono a).mp (h.ext (by simpa using u))

theorem post {w} (b : DerivedHom x w) [IsIso b] : CouniversalArrow T (f ≫ b) where
  exists_lift g := ⟨h.lift (g ≫ inv b), by simp⟩
  ext u := h.ext ((cancel_mono b).mp (by simpa using u))

theorem pre_iff {z} (a : DerivedHom z y) :
    CouniversalArrow T (T a ≫ f) ↔ IsIso a := by
  refine ⟨fun k => ?_, fun _ => h.pre a⟩
  have e : h.lift (T a ≫ f) = a := h.ext (by simp)
  rw [← e]
  exact h.isIso_lift k

theorem iff_isIso_lift {z} (g : DerivedHom (F z) x) :
    CouniversalArrow T g ↔ IsIso (h.lift g) := by
  simpa using h.pre_iff (h.lift g)

end CouniversalArrow

end

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

abbrev HoDiagram (J : Type) [SmallCategory J]
    (C : Type u) [Category.{v} C] [Relative C] :=
  Ho (J ⥤ C)

theorem WeakEq.app {X Y : J ⥤ C} {f : X ⟶ Y} (w : WeakEq f) (j : J) : WeakEq (f.app j) := w j

def res (u : I ⥤ J) : HoAction (fun X : J ⥤ C => u ⋙ X) :=
  Homotopical.hoAction (F := (whiskeringLeft I J C).obj u) (fun _ _ _ w i => w (u.obj i))

@[simp]
theorem res_ho (u : I ⥤ J) {X Y : J ⥤ C} (f : X ⟶ Y) :
    res u (ho f) = ho (whiskerLeft u f) := by simp [res]

def hoConst (J : Type) [SmallCategory J] : HoAction (fun x : C => (const J).obj x) :=
  Homotopical.hoAction (F := const J) (fun _ _ _ w _ => w)

@[simp]
theorem hoConst_ho {x y : C} (f : x ⟶ y) :
    hoConst J (ho f) = ho ((const J).map f) := by simp [hoConst]

def hoEval (j : J) : HoAction (fun X : J ⥤ C => X.obj j) :=
  Homotopical.hoAction (F := (evaluation J C).obj j) (fun _ _ _ w => w j)

@[simp]
theorem hoEval_ho {X Y : J ⥤ C} (f : X ⟶ Y) (j : J) :
    hoEval j (ho f) = ho (f.app j) := by simp [hoEval]

@[simp]
theorem res_id {X Y : J ⥤ C} (f : DerivedHom X Y) : res (𝟭 J) f = f :=
  HoAction.same (res (𝟭 J)) .refl (by intros; rw [res_ho]; rfl) f

theorem res_comp (u : I ⥤ J) (v : J ⥤ K) {X Y : K ⥤ C} (f : DerivedHom X Y) :
    res (u ⋙ v) f = res u (res v f) :=
  HoAction.same (res (u ⋙ v)) ((res v).trans (res u)) (by
    intros; rw [HoAction.trans_apply, res_ho, res_ho, res_ho]; rfl) f

theorem hoEval_res (u : I ⥤ J) (i : I) {X Y : J ⥤ C} (f : DerivedHom X Y) :
    hoEval i (res u f) = hoEval (u.obj i) f :=
  HoAction.same ((res u).trans (hoEval i)) (hoEval (u.obj i)) (by
    intros; rw [HoAction.trans_apply, res_ho, hoEval_ho, hoEval_ho]; rfl) f

@[simp]
theorem hoEval_hoConst (j : J) {x y : C} (f : DerivedHom x y) :
    hoEval j (hoConst J f) = f :=
  HoAction.same ((hoConst J).trans (hoEval j)) .refl (by
    intros; rw [HoAction.trans_apply, hoConst_ho, hoEval_ho]; rfl) f

theorem res_hoConst (u : I ⥤ J) {x y : C} (f : DerivedHom x y) :
    res u (hoConst J f) = hoConst I f :=
  HoAction.same ((hoConst J).trans (res u)) (hoConst I) (by
    intros; rw [HoAction.trans_apply, hoConst_ho, res_ho, hoConst_ho]; rfl) f

@[reassoc]
theorem res_natural {u v : I ⥤ J} (α : u ⟶ v) {X Y : J ⥤ C} (f : DerivedHom X Y) :
    res u f ≫ ho (whiskerRight α Y) = ho (whiskerRight α X) ≫ res v f :=
  HoAction.natural (res u) (res v) (fun X => ho (whiskerRight α X)) (by
    intro _ _ g
    rw [res_ho, res_ho, ← ho_comp, ← ho_comp]
    congr 1
    ext
    simp) f

@[reassoc]
theorem hoEval_natural {i j : J} (α : i ⟶ j) {X Y : J ⥤ C} (f : DerivedHom X Y) :
    hoEval i f ≫ ho (Y.map α) = ho (X.map α) ≫ hoEval j f :=
  HoAction.natural (hoEval i) (hoEval j) (fun X => ho (X.map α)) (by
    intro _ _ g
    rw [hoEval_ho, hoEval_ho, ← ho_comp, ← ho_comp, g.naturality]) f

abbrev IsLan (u : I ⥤ J) {X : I ⥤ C} {Y : J ⥤ C} (f : DerivedHom X (u ⋙ Y)) :=
  UniversalArrow (res u) f

abbrev IsRan (u : I ⥤ J) {X : I ⥤ C} {Y : J ⥤ C} (f : DerivedHom (u ⋙ Y) X) :=
  CouniversalArrow (res u) f

abbrev IsHocolim {X : I ⥤ C} {y : C} (f : DerivedHom X ((const I).obj y)) :=
  UniversalArrow (hoConst I) f

abbrev IsHolim {X : I ⥤ C} {y : C} (f : DerivedHom ((const I).obj y) X) :=
  CouniversalArrow (hoConst I) f

@[simps]
def leftLeg (u : I ⥤ J) (j : J) (Y : J ⥤ C) :
    CostructuredArrow.proj u j ⋙ u ⋙ Y ⟶ (const _).obj (Y.obj j) where
  app a := Y.map a.hom
  naturality _ _ f := by
    change Y.map (u.map f.left) ≫ _ = _ ≫ 𝟙 _
    rw [← Y.map_comp, CostructuredArrow.w, comp_id]

@[reassoc]
theorem leftLeg_nat (u : I ⥤ J) (j : J) {Y Z : J ⥤ C} (g : DerivedHom Y Z) :
    res (CostructuredArrow.proj u j) (res u g) ≫ ho (leftLeg u j Z) =
      ho (leftLeg u j Y) ≫ hoConst _ (hoEval j g) :=
  HoAction.natural ((res u).trans (res _)) ((hoEval j).trans (hoConst _))
    (fun Y => ho (leftLeg u j Y)) (by
      intro _ _ f
      simp only [HoAction.trans_apply, res_ho, hoEval_ho, hoConst_ho, ← ho_comp]
      congr 1
      ext a
      exact (f.naturality a.hom).symm) g

def leftAt (u : I ⥤ J) {X : I ⥤ C} {Y : J ⥤ C} (f : DerivedHom X (u ⋙ Y)) (j : J) :
    DerivedHom (CostructuredArrow.proj u j ⋙ X) ((const _).obj (Y.obj j)) :=
  res _ f ≫ ho (leftLeg u j Y)

theorem leftAt_comp (u : I ⥤ J) {X : I ⥤ C} {Y Z : J ⥤ C}
    (f : DerivedHom X (u ⋙ Y)) (g : DerivedHom Y Z) (j : J) :
    leftAt u (f ≫ res u g) j =
      leftAt u f j ≫ hoConst _ (hoEval j g) := by
  rw [leftAt, HoAction.comp, assoc, leftLeg_nat, ← assoc]
  rfl

@[simps]
def rightLeg (u : I ⥤ J) (j : J) (Y : J ⥤ C) :
    (const _).obj (Y.obj j) ⟶ StructuredArrow.proj j u ⋙ u ⋙ Y where
  app a := Y.map a.hom
  naturality _ _ f := by
    change (𝟙 _) ≫ _ = _ ≫ Y.map (u.map f.right)
    rw [← Y.map_comp, StructuredArrow.w, id_comp]

@[reassoc]
theorem rightLeg_nat (u : I ⥤ J) (j : J) {Y Z : J ⥤ C} (g : DerivedHom Y Z) :
    hoConst _ (hoEval j g) ≫ ho (rightLeg u j Z) =
      ho (rightLeg u j Y) ≫ res (StructuredArrow.proj j u) (res u g) :=
  HoAction.natural ((hoEval j).trans (hoConst _)) ((res u).trans (res _))
    (fun Y => ho (rightLeg u j Y)) (by
      intro _ _ f
      simp only [HoAction.trans_apply, res_ho, hoEval_ho, hoConst_ho, ← ho_comp]
      congr 1
      ext a
      exact (f.naturality a.hom).symm) g

def rightAt (u : I ⥤ J) {X : I ⥤ C} {Y : J ⥤ C} (f : DerivedHom (u ⋙ Y) X) (j : J) :
    DerivedHom ((const _).obj (Y.obj j)) (StructuredArrow.proj j u ⋙ X) :=
  ho (rightLeg u j Y) ≫ res _ f

theorem rightAt_comp (u : I ⥤ J) {X : I ⥤ C} {Y Z : J ⥤ C}
    (g : DerivedHom Z Y) (f : DerivedHom (u ⋙ Y) X) (j : J) :
    rightAt u (res u g ≫ f) j =
      hoConst _ (hoEval j g) ≫ rightAt u f j := by
  rw [rightAt, HoAction.comp, ← assoc, ← rightLeg_nat, assoc]
  rfl

class PointwiseConservative (C : Type u) [Category.{v} C] [Relative C] : Prop where
  pointwise : ∀ {I : Type} [SmallCategory I] {X Y : I ⥤ C} (f : DerivedHom X Y),
    (∀ i, IsIso (hoEval i f)) → IsIso f

theorem iso_iff_hoEval [PointwiseConservative C] {X Y : I ⥤ C} (f : DerivedHom X Y) :
    IsIso f ↔ ∀ i, IsIso (hoEval i f) :=
  ⟨fun _ _ => inferInstance, PointwiseConservative.pointwise f⟩

class ExtendsLeft (C : Type u) [Category.{v} C] [Relative C] : Prop where
  local_lan {I J : Type} [SmallCategory I] [SmallCategory J] (u : I ⥤ J) (X : I ⥤ C) :
    ∃ (Y : J ⥤ C) (f : DerivedHom X (u ⋙ Y)), IsLan u f ∧ ∀ j, IsHocolim (leftAt u f j)
  cone {I : Type} [SmallCategory I] (X : I ⥤ C) :
    ∃ (y : C) (f : DerivedHom X ((const I).obj y)), IsHocolim f

theorem lan_exists [ExtendsLeft C] (u : I ⥤ J) (X : I ⥤ C) :
    ∃ (Y : J ⥤ C) (f : DerivedHom X (u ⋙ Y)), IsLan u f := by
  obtain ⟨Y, f, hf, -⟩ := ExtendsLeft.local_lan u X
  exact ⟨Y, f, hf⟩

theorem IsLan.pointwise [ExtendsLeft C] {u : I ⥤ J} {X : I ⥤ C} {Y : J ⥤ C}
    {f : DerivedHom X (u ⋙ Y)} (hf : IsLan u f) (j : J) :
    IsHocolim (leftAt u f j) := by
  obtain ⟨_, _, hg, hj⟩ := ExtendsLeft.local_lan u X
  rw [← hg.fac f, leftAt_comp]
  have := hg.isIso_desc hf
  exact (hj j).post _

theorem isLan_iff [ExtendsLeft C] [PointwiseConservative C]
    (u : I ⥤ J) {X : I ⥤ C} {Y : J ⥤ C} (f : DerivedHom X (u ⋙ Y)) :
    IsLan u f ↔ ∀ j, IsHocolim (leftAt u f j) := by
  refine ⟨IsLan.pointwise, fun h => ?_⟩
  obtain ⟨_, _, hg, hj⟩ := ExtendsLeft.local_lan u X
  apply (hg.iff_isIso_desc f).mpr
  rw [iso_iff_hoEval]
  intro j
  apply ((hj j).post_iff _).mp
  rw [← leftAt_comp, hg.fac]
  exact h j

class ExtendsRight (C : Type u) [Category.{v} C] [Relative C] : Prop where
  local_ran {I J : Type} [SmallCategory I] [SmallCategory J] (u : I ⥤ J) (X : I ⥤ C) :
    ∃ (Y : J ⥤ C) (f : DerivedHom (u ⋙ Y) X), IsRan u f ∧ ∀ j, IsHolim (rightAt u f j)
  cone {I : Type} [SmallCategory I] (X : I ⥤ C) :
    ∃ (y : C) (f : DerivedHom ((const I).obj y) X), IsHolim f

theorem ran_exists [ExtendsRight C] (u : I ⥤ J) (X : I ⥤ C) :
    ∃ (Y : J ⥤ C) (f : DerivedHom (u ⋙ Y) X), IsRan u f := by
  obtain ⟨Y, f, hf, -⟩ := ExtendsRight.local_ran u X
  exact ⟨Y, f, hf⟩

theorem IsRan.pointwise [ExtendsRight C] {u : I ⥤ J} {X : I ⥤ C} {Y : J ⥤ C}
    {f : DerivedHom (u ⋙ Y) X} (hf : IsRan u f) (j : J) :
    IsHolim (rightAt u f j) := by
  obtain ⟨_, _, hg, hj⟩ := ExtendsRight.local_ran u X
  rw [← hg.fac f, rightAt_comp]
  have := hg.isIso_lift hf
  exact (hj j).pre _

theorem isRan_iff [ExtendsRight C] [PointwiseConservative C]
    (u : I ⥤ J) {X : I ⥤ C} {Y : J ⥤ C} (f : DerivedHom (u ⋙ Y) X) :
    IsRan u f ↔ ∀ j, IsHolim (rightAt u f j) := by
  refine ⟨IsRan.pointwise, fun h => ?_⟩
  obtain ⟨_, _, hg, hj⟩ := ExtendsRight.local_ran u X
  apply (hg.iff_isIso_lift f).mpr
  rw [iso_iff_hoEval]
  intro j
  apply ((hj j).pre_iff _).mp
  rw [← rightAt_comp, hg.fac]
  exact h j

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

class Saturated (C : Type u) [Category.{v} C] [Relative C] : Prop where
  sat : ∀ {x y : C} (f : x ⟶ y), IsIso (ho f) → WeakEq f

variable {C : Type u} [Category.{v} C] [Relative C]

instance (priority := low) [HasCofFactorization C] [CofCategory C] : Saturated C where
  sat := CofCategory.sat

universe v' u'

variable [Saturated C]

lemma Saturated.weakEq_iff {x y : C} (f : x ⟶ y) : WeakEq f ↔ IsIso (ho f) :=
  ⟨WeakEq.isIso, Saturated.sat f⟩

instance {J : Type u'} [Category.{v'} J] : Saturated (J ⥤ C) where
  sat {X Y} f h j := by
    let t := (evaluation J C).obj j
    have d : Homotopical t := fun _ _ _ w => w j
    refine Saturated.sat (t.map f) ?_
    rw [← d.map_ho, ← d.hoAction_apply]
    infer_instance

lemma Saturated.square {x y x' y' : C} {f : x ⟶ y} {f' : x' ⟶ y'}
    (a : DerivedHom x x') (b : DerivedHom y y') [IsIso a] [IsIso b]
    (h : ho f ≫ b = a ≫ ho f') : WeakEq f ↔ WeakEq f' := by
  rw [Saturated.weakEq_iff, Saturated.weakEq_iff, ← isIso_comp_right_iff (ho f) b, h,
    isIso_comp_left_iff]

lemma Saturated.hoEval_iff {J : Type} [SmallCategory J] {X Y : J ⥤ C}
    (e : DerivedHom X Y) [IsIso e] {i j : J} (f : i ⟶ j) :
    WeakEq (X.map f) ↔ WeakEq (Y.map f) :=
  Saturated.square _ _ (hoEval_natural f e).symm

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Relative C]
  {D : Type u'} [Category.{v'} D] [Relative D]
  {x y z : C} {a b c : D} {p q : C × D}

instance : Relative (C × D) where
  weakEq _ _ f := WeakEq f.1 ∧ WeakEq f.2
  iso f _ := ⟨WeakEq.iso ((CategoryTheory.Prod.fst C D).map f),
    WeakEq.iso ((CategoryTheory.Prod.snd C D).map f)⟩
  three := {
    comp_mem := fun _ _ h k => ⟨h.1.comp k.1, h.2.comp k.2⟩
    of_postcomp := fun _ _ h k => ⟨h.1.left.mp k.1, h.2.left.mp k.2⟩
    of_precomp := fun _ _ h k => ⟨h.1.right.mp k.1, h.2.right.mp k.2⟩
  }

lemma homotopicalFst : Homotopical (CategoryTheory.Prod.fst C D) := fun _ _ _ h => h.1

lemma homotopicalSnd : Homotopical (CategoryTheory.Prod.snd C D) := fun _ _ _ h => h.2

lemma homotopicalSectL (a : D) : Homotopical (Prod.sectL C a) := fun _ _ _ h => ⟨h, WeakEq.id _⟩

lemma homotopicalSectR (x : C) : Homotopical (Prod.sectR x D) := fun _ _ _ h => ⟨WeakEq.id _, h⟩

namespace DerivedProduct

def fst : HoAction (fun p : C × D => p.1) := homotopicalFst.hoAction

def snd : HoAction (fun p : C × D => p.2) := homotopicalSnd.hoAction

def left (a : D) : HoAction (fun x : C => (x, a)) := (homotopicalSectL a).hoAction

def right (x : C) : HoAction (fun a : D => (x, a)) := (homotopicalSectR x).hoAction

lemma fst_ho (f : p ⟶ q) : fst (ho f) = ho f.1 := homotopicalFst.map_ho f

lemma snd_ho (f : p ⟶ q) : snd (ho f) = ho f.2 := homotopicalSnd.map_ho f

lemma left_ho (a : D) (f : x ⟶ y) : left a (ho f) = ho (Prod.mkHom f (𝟙 a)) :=
  (homotopicalSectL a).map_ho f

lemma right_ho (x : C) (g : a ⟶ b) : right x (ho g) = ho (Prod.mkHom (𝟙 x) g) :=
  (homotopicalSectR x).map_ho g

@[reassoc]
lemma commute (f : DerivedHom x y) (g : DerivedHom a b) :
    left a f ≫ right y g = right x g ≫ left b f := by
  refine HoAction.natural (left a) (left b) (fun x => right x g) ?_ f
  intro x y h
  symm
  refine HoAction.natural (right x) (right y) (fun a => left a (ho h)) ?_ g
  intro a b k
  rw [left_ho, left_ho, right_ho, right_ho, ← ho_comp, ← ho_comp]
  congr 1
  ext <;> simp

end DerivedProduct
open DerivedProduct

namespace DerivedHom

def pair (f : DerivedHom x y) (g : DerivedHom a b) : DerivedHom (x, a) (y, b) :=
  left a f ≫ right y g

lemma pair_ho (f : x ⟶ y) (g : a ⟶ b) :
    pair (ho f) (ho g) = ho (Prod.mkHom f g) := by
  rw [pair, left_ho, right_ho, ← ho_comp]
  congr 1
  ext <;> simp

lemma pair_id (x : C) (a : D) :
    pair (𝟙 (Ho.of x)) (𝟙 (Ho.of a)) = 𝟙 _ := by simp [pair]

@[reassoc]
lemma pair_comp (f : DerivedHom x y) (f' : DerivedHom y z) (g : DerivedHom a b)
    (g' : DerivedHom b c) :
    pair (f ≫ f') (g ≫ g') = pair f g ≫ pair f' g' := by
  simp [pair, commute_assoc]

instance (f : DerivedHom x y) (g : DerivedHom a b) [IsIso f] [IsIso g] :
    IsIso (pair f g) := by unfold pair; infer_instance

lemma fst_pair (f : DerivedHom x y) (g : DerivedHom a b) : fst (pair f g) = f := by
  have l : fst (left a f) = f :=
    ((left a).trans fst).same HoAction.refl (by simp [left_ho, fst_ho]) f
  have r : fst (right y g) = 𝟙 _ :=
    ((right y).trans fst).same ⟨fun _ => 𝟙 _, fun _ => rfl, fun _ _ => (id_comp _).symm⟩
      (fun h => (show fst (right y (ho h)) = 𝟙 _ by rw [right_ho, fst_ho]; exact ho_id _)) g
  rw [pair, HoAction.comp, l, r, comp_id]

lemma snd_pair (f : DerivedHom x y) (g : DerivedHom a b) : snd (pair f g) = g := by
  have l : snd (left a f) = 𝟙 _ :=
    ((left a).trans snd).same ⟨fun _ => 𝟙 _, fun _ => rfl, fun _ _ => (id_comp _).symm⟩
      (fun h => (show snd (left a (ho h)) = 𝟙 _ by rw [left_ho, snd_ho]; exact ho_id _)) f
  have r : snd (right y g) = g :=
    ((right y).trans snd).same HoAction.refl (by simp [right_ho, snd_ho]) g
  rw [pair, HoAction.comp, l, r, id_comp]

@[elab_as_elim] theorem induct₂
    {P : ∀ {x y : C} {a b : D}, DerivedHom x y → DerivedHom a b → Prop}
    (arr : ∀ {x y : C} {a b : D} (f : x ⟶ y) (g : a ⟶ b), P (ho f) (ho g))
    (rev : ∀ {x y : C} {a b : D} {f : x ⟶ y} {g : a ⟶ b}
      (hf : WeakEq f) (hg : WeakEq g), P hf.isoHo.inv hg.isoHo.inv)
    (comp : ∀ {x y z : C} {a b c : D} (f : DerivedHom x y) (f' : DerivedHom y z)
        (g : DerivedHom a b) (g' : DerivedHom b c),
      P f g → P f' g' → P (f ≫ f') (g ≫ g'))
    (f : DerivedHom x y) (g : DerivedHom a b) : P f g := by
  suffices ∀ {p q : C × D} (h : DerivedHom p q), P (fst h) (snd h) by
    simpa [fst_pair, snd_pair] using this (pair f g)
  intro p q h
  induction h using DerivedHom.induct with
  | arr => rw [fst_ho, snd_ho]; exact arr ..
  | rev w =>
    have h : fst w.isoHo.inv = w.1.isoHo.inv := by
      rw [← cancel_epi (fst w.isoHo.hom), ← HoAction.comp, Iso.hom_inv_id,
        HoAction.id, WeakEq.isoHo_hom, fst_ho]
      exact w.1.isoHo.hom_inv_id.symm
    have k : snd w.isoHo.inv = w.2.isoHo.inv := by
      rw [← cancel_epi (snd w.isoHo.hom), ← HoAction.comp, Iso.hom_inv_id,
        HoAction.id, WeakEq.isoHo_hom, snd_ho]
      exact w.2.isoHo.hom_inv_id.symm
    rw [h, k]
    exact rev _ _
  | comp _ _ ha hb =>
    rw [HoAction.comp, HoAction.comp]; exact comp _ _ _ _ ha hb

end DerivedHom

end

end OAI.CategoryTheory.DG
