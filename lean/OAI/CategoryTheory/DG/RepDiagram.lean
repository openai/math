import OAI.CategoryTheory.DG.QuantumShift
import OAI.CategoryTheory.DG.SplitColimits
import OAI.CategoryTheory.DG.SplitData

/-!
A representation diagram over a fixed base records the module data separately and admits a
context-dependent grading shift.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory RepLift TotalRepOver

universe v w u r

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {D : Type r} [Category.{w} D]

namespace RepDiagram
variable {Q : D ⥤ DG.DGCat}

abbrev HomOver (X Y : TotalRepOver Q) (u : X.base ⟶ Y.base) :=
  X.rep ⟶ DGModule.restrict (Q.map u) Y.rep

abbrev toArrow {X Y : TotalRepOver Q} {u : X.base ⟶ Y.base}
    (f : HomOver X Y u) : X ⟶ Y := ⟨u, f⟩

structure IsoOver (X Y : TotalRepOver Q) (e : X.base ≅ Y.base) where
  hom : HomOver X Y e.hom
  inv : HomOver Y X e.inv
  left : toArrow hom ≫ toArrow inv = 𝟙 _
  right : toArrow inv ≫ toArrow hom = 𝟙 _

abbrev IsoOver.toIso {X Y : TotalRepOver Q} {e : X.base ≅ Y.base}
    (f : IsoOver X Y e) : X ≅ Y :=
  ⟨toArrow f.hom, toArrow f.inv, f.left, f.right⟩

abbrev Modules (Q : D ⥤ DG.DGCat) (B : J → D) := ∀ i, DGModule (Q.obj (B i))

abbrev modules {B : J → D} (r : Modules Q B) (i : J) : TotalRepOver Q := ⟨_, r i⟩

end RepDiagram

variable [MonoidalCategory D] [SymmetricCategory D]

namespace RepDiagram
variable {Q : D ⥤ DG.DGCat} [Q.Braided]
variable {x : J → D}

structure StructureMaps (b : SplitData x) (r : Modules Q x) where
  map {i j : J} {f : i ⟶ j} (hf : Active f) :
    HomOver (modules r i) (modules r j) (b.map hf)
  unit {i : J} (hi : IsEmpty (Slot i)) :
    IsoOver (modules r i) (𝟙_ (TotalRepOver Q)) (b.unit hi)
  split {i j k : J} {p : i ⟶ j} {q : i ⟶ k} (c : Cuts p q) :
    HomOver (modules r i) (modules r j ⊗ modules r k) (b.split c)

def StructureMaps.total {b : SplitData x} {r : Modules Q x} (s : StructureMaps b r) :
    SplitData (modules r) :=
  ⟨fun hf => toArrow (s.map hf), fun hi => (s.unit hi).toIso,
    fun c => toArrow (s.split c)⟩

end RepDiagram

/-- Displayed `SplitDiagram` for representations over a fixed base `SplitDiagram`. -/
structure RepDiagram (Q : D ⥤ DG.DGCat) [Q.Braided] (B : SplitDiagram J D) where
  rep : RepDiagram.Modules Q B.obj
  structureMaps : RepDiagram.StructureMaps B.splitData rep
  laws : structureMaps.total.Laws

namespace RepDiagram
variable {Q : D ⥤ DG.DGCat} [Q.Braided]
variable {A B C : SplitDiagram J D}

def total (X : RepDiagram Q B) : SplitDiagram J (TotalRepOver Q) :=
  X.structureMaps.total.complete X.laws

structure Hom (X : RepDiagram Q A) (Y : RepDiagram Q B) (g : A ⟶ B) where
  app (i : J) : HomOver (X.total.obj i) (Y.total.obj i) (g.app i)
  coherent : X.total.splitData.Coherent Y.total.splitData (fun i => toArrow (app i))

variable {X : RepDiagram Q A} {Y : RepDiagram Q B} {Z : RepDiagram Q C}
variable {g : A ⟶ B} {h : B ⟶ C}

def Hom.total (f : X.Hom Y g) : X.total ⟶ Y.total :=
  ⟨fun i => toArrow (f.app i), f.coherent.natural, f.coherent.unit, f.coherent.split⟩

def baseData {t : J → TotalRepOver Q} (s : SplitData t) :
    SplitData (fun i => (t i).base) :=
  ⟨fun hf => (s.map hf).base, fun he => (π Q).mapIso (s.unit he),
    fun c => (s.split c).base⟩

def packStructureMaps {t : J → TotalRepOver Q} (s : SplitData t) :
    StructureMaps (Q := Q) (baseData s) (fun i => (t i).rep) where
  map hf := (s.map hf).hom
  unit he := ⟨(s.unit he).hom.hom, (s.unit he).inv.hom,
    (s.unit he).hom_inv_id, (s.unit he).inv_hom_id⟩
  split c := (s.split c).hom

def baseDiagram (S : SplitDiagram J (TotalRepOver Q)) : SplitDiagram J D :=
  (baseData S.splitData).complete {
    map_id i := congrArg TotalRepOver.Hom.base (S.map_id i)
    map_comp hf hg := congrArg TotalRepOver.Hom.base (S.map_comp hf hg)
    unit_natural hf hx hy := congrArg TotalRepOver.Hom.base (S.unit_natural hf hx hy)
    natural cx cy hf hl hr el er := congrArg TotalRepOver.Hom.base (S.natural cx cy hf hl hr el er)
    flip c := congrArg TotalRepOver.Hom.base (S.flip c)
    cons c eq he := congrArg TotalRepOver.Hom.base (S.cons c eq he)
    coassoc d e f g p q r := congrArg TotalRepOver.Hom.base (S.coassoc d e f g p q r)
  }

def baseDiagramMap {S T : SplitDiagram J (TotalRepOver Q)} (f : S ⟶ T) :
    baseDiagram S ⟶ baseDiagram T where
  app i := (f.app i).base
  natural hf := congrArg TotalRepOver.Hom.base (f.natural hf)
  unit he := congrArg TotalRepOver.Hom.base (f.unit he)
  split c := congrArg TotalRepOver.Hom.base (f.split c)

variable (J Q) in
def baseFunctor : SplitDiagram J (TotalRepOver Q) ⥤ SplitDiagram J D where
  obj := baseDiagram
  map := baseDiagramMap
  map_id _ := rfl
  map_comp _ _ := rfl

def pack (S : SplitDiagram J (TotalRepOver Q)) : RepDiagram Q (baseDiagram S) :=
  ⟨_, packStructureMaps S.splitData, S.laws⟩

def packHom {S T : SplitDiagram J (TotalRepOver Q)} (f : S ⟶ T) :
    RepDiagram.Hom (pack S) (pack T) (baseDiagramMap f) :=
  ⟨fun i => (f.app i).hom, f.coherent⟩

lemma total_pack (S : SplitDiagram J (TotalRepOver Q)) : (pack S).total = S := rfl

lemma project_eq_baseData {t : J → TotalRepOver Q} (s : SplitData t) :
    s.project (π Q) = baseData s := by
  apply SplitData.ext
  · intros; rfl
  · intro i e
    exact comp_id _
  · intro i j k p q c
    exact comp_id _

lemma project_total (X : RepDiagram Q A) :
    (X.total.splitData.project (π Q) : SplitData A.obj) = A.splitData :=
  project_eq_baseData _

private def StructureMaps.of {x : J → D} {r : Modules Q x} (s : SplitData (modules r))
    {b : SplitData x} (e : baseData s = b) : StructureMaps b r :=
  e ▸ packStructureMaps s

private lemma StructureMaps.total_of {x : J → D} {r : Modules Q x} (s : SplitData (modules r))
    {b : SplitData x} (e : baseData s = b) : (StructureMaps.of s e).total = s := by
  subst b; rfl

def of (B : SplitDiagram J D) (r : Modules Q B.obj) (s : SplitData (modules r))
    (e : baseData s = B.splitData) (L : s.Laws) : RepDiagram Q B :=
  ⟨r, StructureMaps.of s e, by rwa [StructureMaps.total_of]⟩

lemma of_splitData (r : Modules Q B.obj) (s : SplitData (modules r))
    (e : baseData s = B.splitData) (L : s.Laws) :
    (of B r s e L).total.splitData = s :=
  StructureMaps.total_of ..

namespace Hom

def cast {g' : A ⟶ B} (f : X.Hom Y g) (e : g = g') : X.Hom Y g' :=
  e ▸ f

@[simp] lemma cast_total {g' : A ⟶ B} (f : X.Hom Y g) (e : g = g') :
    (f.cast e).total = f.total := by subst g'; rfl

def of (f : X.total ⟶ Y.total) (e : (baseDiagramMap f : A ⟶ B) = g) : X.Hom Y g :=
  (packHom f).cast e

@[simp] lemma of_total (f : X.total ⟶ Y.total) (e : (baseDiagramMap f : A ⟶ B) = g) :
    (Hom.of f e).total = f :=
  cast_total ..

lemma total_ext {a b : X.Hom Y g} (e : a.total = b.total) : a = b :=
  have ofEq (f₁ f₂ : X.total ⟶ Y.total) (h : f₁ = f₂)
      (e₁ : (baseDiagramMap f₁ : A ⟶ B) = g) (e₂ : (baseDiagramMap f₂ : A ⟶ B) = g) :
      Hom.of f₁ e₁ = Hom.of f₂ e₂ := by subst f₂; rfl
  ofEq _ _ e rfl rfl

def id (X : RepDiagram Q A) : X.Hom X (𝟙 _) :=
  packHom (𝟙 X.total)

def comp (a : X.Hom Y g) (b : Y.Hom Z h) : X.Hom Z (g ≫ h) :=
  packHom (a.total ≫ b.total)

@[simp] lemma comp_total (a : X.Hom Y g) (b : Y.Hom Z h) :
    (a.comp b).total = a.total ≫ b.total := rfl

end Hom

instance : CategoryStruct (RepDiagram Q A) where
  Hom X Y := X.Hom Y (𝟙 _)
  id := Hom.id
  comp a b := (a.comp b).cast (id_comp _)

@[simp] lemma id_total (X : RepDiagram Q A) :
    (𝟙 X : X ⟶ X).total = 𝟙 _ := rfl

@[simp] lemma comp_total {X Y Z : RepDiagram Q A} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b).total = a.total ≫ b.total :=
  Hom.cast_total ..

instance : Category (RepDiagram Q A) where
  id_comp a := Hom.total_ext (by simp)
  comp_id a := Hom.total_ext (by simp)
  assoc a b c := Hom.total_ext (by simp)

variable (Q) in
def into (A : SplitDiagram J D) : RepDiagram Q A ⥤ SplitDiagram J (TotalRepOver Q) where
  obj := RepDiagram.total
  map := Hom.total
  map_id := id_total
  map_comp := comp_total

instance : (into Q A).Faithful where
  map_injective := Hom.total_ext

/-! ## Lifting -/

omit [Category J] [HasProjections J] in
lemma cartFamily {t u : J → TotalRepOver Q} {a : ∀ i, t i ⟶ u i}
    (h : ∀ i, Cartesian (π Q) (a i)) : SplitData.CartFamily (π Q) a :=
  ⟨h, fun x y => cartesian_tensor (h x) (h y),
    fun x y z => cartesian_tensor (h x) (cartesian_tensor (h y) (h z))⟩

section Cart
variable (Y g)
variable (r : Modules Q A.obj)
  (a : ∀ i, HomOver (modules r i) (Y.total.obj i) (g.app i))
  (cart : ∀ i, Cartesian (π Q) (toArrow (a i)))

include cart in
private lemma exists_cart :
    ∃ S : StructureMaps A.splitData r,
      S.total.Laws ∧ S.total.Coherent Y.total.splitData (fun i => toArrow (a i)) := by
  have h : A.splitData.Coherent (Y.total.splitData.project (π Q)) (fun i => g.app i) := by
    rw [project_total]; exact g.coherent
  obtain ⟨s, L, e, c⟩ := SplitData.extendCart A.laws Y.total.laws
    (a := fun i => toArrow (a i)) h (cartFamily cart)
  rw [project_eq_baseData] at e
  exact ⟨StructureMaps.of s e, by rw [StructureMaps.total_of]; exact ⟨L, c⟩⟩

/-- `Cartesian` lift with specified components. -/
def cartesianPull : RepDiagram Q A :=
  ⟨r, (exists_cart Y g r a cart).choose, (exists_cart Y g r a cart).choose_spec.1⟩

def liftCart : RepDiagram.Hom (Y.cartesianPull g r a cart) Y g :=
  ⟨a, (exists_cart Y g r a cart).choose_spec.2⟩

end Cart

section Co
variable (X g)
variable (r : Modules Q B.obj)
  (a : ∀ i, HomOver (X.total.obj i) (modules r i) (g.app i))
  (cocart : ∀ i, Cocartesian (π Q) (toArrow (a i)))

include cocart in
private lemma exists_co :
    ∃ S : StructureMaps B.splitData r,
      S.total.Laws ∧ X.total.splitData.Coherent S.total (fun i => toArrow (a i)) := by
  have h : (X.total.splitData.project (π Q)).Coherent B.splitData (fun i => g.app i) := by
    rw [project_total]; exact g.coherent
  obtain ⟨s, L, e, c⟩ := SplitData.extendCo X.total.laws B.laws
    (a := fun i => toArrow (a i)) h cocart
  rw [project_eq_baseData] at e
  exact ⟨StructureMaps.of s e, by rw [StructureMaps.total_of]; exact ⟨L, c⟩⟩

def cocartesianPush : RepDiagram Q B :=
  ⟨r, (exists_co X g r a cocart).choose, (exists_co X g r a cocart).choose_spec.1⟩

def liftCo : RepDiagram.Hom X (X.cocartesianPush g r a cocart) g :=
  ⟨a, (exists_co X g r a cocart).choose_spec.2⟩

end Co

section
variable {S T U : SplitDiagram J (TotalRepOver Q)}

private lemma proj_coherent
    (k : baseDiagram S ⟶ baseDiagram T) {a : ∀ i, S.obj i ⟶ T.obj i}
    (h : (fun i => (π Q).map (a i)) = k.app) :
    (S.splitData.project (π Q)).Coherent (T.splitData.project (π Q))
      (fun i => (π Q).map (a i)) := by
  rw [project_eq_baseData, project_eq_baseData, h]
  exact k.coherent

lemma cart_baseFunctor {f : T ⟶ U} (hf : ∀ i, Cartesian (π Q) (f.app i)) :
    Cartesian (baseFunctor J Q) f := by
  intro S g k e
  have lift (i : J) : ∃! h, (π Q).map h = k.app i ∧ h ≫ f.app i = g.app i :=
    hf i _ _ (congrArg (fun m => m.app i) e)
  choose a ha1 ha2 using fun i => (lift i).exists
  have cof : S.splitData.Coherent T.splitData a :=
    f.coherent.via_cart (cartFamily hf) (proj_coherent k (funext ha1))
      ((funext ha2).symm ▸ g.coherent)
  refine ⟨⟨a, cof.natural, cof.unit, cof.split⟩,
    ⟨SplitDiagram.Hom.ext (funext ha1), SplitDiagram.Hom.ext (funext ha2)⟩, ?_⟩
  rintro b ⟨m, n⟩
  exact SplitDiagram.Hom.ext (funext fun i => (lift i).unique
    ⟨congrArg (fun z => z.app i) m, congrArg (fun z => z.app i) n⟩
    ⟨ha1 i, ha2 i⟩)

end

/-- Canonical base restriction with literal modules. -/
def pull (g : A ⟶ B) (Y : RepDiagram Q B) : RepDiagram Q A :=
  Y.cartesianPull g
    (fun i => DGModule.restrict (Q.map (g.app i)) (Y.rep i))
    (fun _ => 𝟙 _) (fun i => cartesian_pullArrow (g.app i) (Y.rep i))

/-- Canonical cartesian arrow. -/
def pullMap (g : A ⟶ B) (Y : RepDiagram Q B) : RepDiagram.Hom (pull g Y) Y g :=
  Y.liftCart g
    (fun i => DGModule.restrict (Q.map (g.app i)) (Y.rep i))
    (fun _ => 𝟙 _) (fun i => cartesian_pullArrow (g.app i) (Y.rep i))

lemma pull_cart (g : A ⟶ B) (Y : RepDiagram Q B) (i : J) :
    Cartesian (π Q) ((pullMap g Y).total.app i) :=
  cartesian_pullArrow (g.app i) (Y.rep i)

end RepDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open TotalRep MonoidalCategory

structure AdditiveWeight (J : Type*) [Category* J] [HasProjections J] where
  val : J → ℤ
  active {x y : J} {f : x ⟶ y} : Active f → val x = val y
  blank {x : J} : IsEmpty (Slot x) → val x = 0
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} :
    Cuts p q → val x = val a + val b

variable {J : Type*} [Category* J] [HasProjections J]

abbrev AdditiveWeight.diagram (w : AdditiveWeight J) : SplitDiagram J QDegree where
  obj x := .ofInt (w.val x)
  map hf := QDegree.hom (w.active hf)
  unit hx := ⟨QDegree.hom (w.blank hx), QDegree.hom (w.blank hx).symm,
    Subsingleton.elim .., Subsingleton.elim ..⟩
  split c := QDegree.hom (w.split c)
  map_id _ := Subsingleton.elim ..
  map_comp _ _ := Subsingleton.elim ..
  unit_natural _ _ _ := Subsingleton.elim ..
  natural _ _ _ _ _ _ _ := Subsingleton.elim ..
  flip _ := Subsingleton.elim ..
  cons _ _ _ := Subsingleton.elim ..
  coassoc _ _ _ _ _ _ _ := Subsingleton.elim ..

def SplitDiagram.directPost
    {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Braided] (B : SplitDiagram J C) : SplitDiagram J D :=
  { B.postObj F with
    unit := fun hx => F.mapIso (B.unit hx) ≪≫ (Monoidal.εIso F).symm }

namespace RepDiagram

variable {A : SplitDiagram J DG.DGCat} (w : AdditiveWeight J) (P : RepDiagram (𝟭 DG.DGCat) A)

/-- `AdditiveWeight` twist. -/
def shift : RepDiagram (𝟭 DG.DGCat) A :=
  pack ((w.diagram.zip P.total).directPost shiftQFun)

lemma shift_unit {x : J} (h : IsEmpty (Slot x)) :
    ((P.shift w).total.unit h).hom =
      TotalRep.shiftQMap (w.blank h) (P.total.unit h).hom ≫ (TotalRep.shiftQZero _).inv := rfl

lemma shift_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    (P.shift w).total.split c =
      TotalRep.shiftQMap (w.split c) (P.total.split c) ≫ (TotalRep.shiftQTensor rfl _ _).inv :=
  rfl

open TotalRepOver

lemma quasiIso_shift_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    FiberQuasi ((P.shift w).total.split c) ↔ FiberQuasi (P.total.split c) := by
  rw [shift_split]
  exact (FiberQuasi.ofIso _).left.trans (TotalRep.fiberQuasi_shiftQMap _ _)

end RepDiagram

end

end OAI.CategoryTheory.DG
