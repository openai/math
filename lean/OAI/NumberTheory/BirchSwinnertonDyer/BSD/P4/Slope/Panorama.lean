module
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.OverH
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Zig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.FaceMap.FaceMapWith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import Mathlib.Basic.Real.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# Panoramas

Along our path diagram the positive list changes. At each node we
have the positive simplex. We organize its coefficient systems
as panoramas of faces.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open Category Rect SharedCat

universe u v
structure Ridge (n : ℕ) where
  list : Zig n → Finset ℝ
  le {i j} (a : i ⟶ j) : list j ⊆ list i

variable {n : ℕ}

namespace Ridge

variable (K : Ridge n)

abbrev Look (i) := Faces (K.list i)

abbrev cell (i) := (simplex (K.list i)).offset 0

abbrev slope {i j} (a : i ⟶ j) :
    Cell.FaceMap (K.cell j) (K.cell i) :=
  (simplexFaceMap (K.le a)).offset 0

abbrev lift {i j} (a : i ⟶ j) : K.Look j ⥤ K.Look i :=
  (K.slope a).functor

end Ridge

structure Pan (K : Ridge n) (C : Type u) [Category.{v} C] where
  node (i) : K.Look i ⥤ C
  edge {i j} (a : i ⟶ j) : K.lift a ⋙ node i ⟶ node j

variable {C D : Type*} [Category* C] [Category* D]
  {K : Ridge n}

namespace Pan

abbrev drop (X : Pan K C) {i j} (a : i ⟶ j) (s) :
    (X.node i).obj ((K.lift a).obj s) ⟶ (X.node j).obj s := (X.edge a).app s

@[reassoc] lemma move (X : Pan K C) {i j} (a : i ⟶ j) {s t} (u : s ⟶ t) :
    (X.node i).map ((K.lift a).map u) ≫ X.drop a t =
      X.drop a s ≫ (X.node j).map u :=
  (X.edge a).naturality u

@[ext]
structure Hom (X Y : Pan K C) where
  app {i} (s : K.Look i) : (X.node i).obj s ⟶ (Y.node i).obj s
  commute {i} {s t : K.Look i} (u : s ⟶ t) :
    (X.node i).map u ≫ app t = app s ≫ (Y.node i).map u
  jump {i j} (a : i ⟶ j) (s) :
    X.drop a s ≫ app s =
      app ((K.lift a).obj s) ≫ Y.drop a s

attribute [reassoc] Hom.commute Hom.jump

instance : Category (Pan K C) where
  Hom := Hom
  id X := ⟨fun _ => 𝟙 _, by simp, by simp⟩
  comp f g :=
    ⟨fun s => f.app s ≫ g.app s,
      fun u => by rw [f.commute_assoc, g.commute, assoc],
      fun a s => by rw [f.jump_assoc, g.jump, assoc]⟩
  id_comp _ := Hom.ext (by funext; exact id_comp _)
  comp_id _ := Hom.ext (by funext; exact comp_id _)
  assoc _ _ _ := Hom.ext (by funext; exact assoc ..)

variable {X Y Z : Pan K C} {i : Zig n}

@[simp] lemma id_app (s : K.Look i) : (𝟙 X : X ⟶ X).app s = 𝟙 _ := rfl

@[simp] lemma comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (s : K.Look i) :
    (f ≫ g).app s = f.app s ≫ g.app s := rfl

@[ext]
lemma hom_ext {f g : X ⟶ Y} (h : ∀ {i} (s : K.Look i), f.app s = g.app s) :
    f = g := Hom.ext (by funext; exact h _)

@[instance_reducible]
def Hom.side (m : X ⟶ Y) (i) : X.node i ⟶ Y.node i where
  app := m.app
  naturality _ _ := m.commute

@[instance_reducible]
def post (X : Pan K C) (F : C ⥤ D) : Pan K D where
  node i := X.node i ⋙ F
  edge a := Functor.whiskerRight (X.edge a) F

@[instance_reducible]
def Hom.post (m : X ⟶ Y) (F : C ⥤ D) : X.post F ⟶ Y.post F :=
  ⟨fun s => F.map (m.app s), fun u => by
    simpa using! F.congr_map (m.commute u), fun a s => by
      simpa using! F.congr_map (m.jump a s)⟩

attribute [local instance] Abelian.hasFiniteBiproducts
variable [Abelian C]

@[instance_reducible]
def route (X : Pan K C) : Track n (VC C) where
  obj i := (K.cell i).cochain (X.node i)
  map a := (K.slope a).resWith (X.edge a)

@[instance_reducible]
def Hom.route (m : X ⟶ Y) : X.route ⟶ Y.route where
  app i := (K.cell i).cochainMap (m.side i)
  naturality a :=
    ((K.slope a).resWith_naturality _ _ _ _ (fun s => (m.jump a s).symm)).symm

lemma Hom.route_iso (m : X ⟶ Y)
    (h : ∀ {i} (s : K.Look i), IsIso (m.app s)) (i) :
    IsIso (m.route.app i) := by
  have : IsIso (m.side i) := (NatTrans.isIso_iff_isIso_app _).mpr h
  exact (K.cell i).cochainFunctor.map_isIso (m.side i)

end Pan

/-- Panorama from systems on all faces. -/
@[instance_reducible]
def Ridge.pull (K : Ridge n)
    (S : Zig n → Finset ℝ ⥤ C) (m : ∀ {i j}, (i ⟶ j) → (S i ⟶ S j)) :
    Pan K C where
  node i := faceIncl _ ⋙ S i
  edge a := Functor.whiskerLeft (faceIncl _) (m a)

attribute [local instance] Abelian.hasFiniteBiproducts

lemma Ridge.pull_map [Abelian C] (K : Ridge n)
    (S : Zig n → Finset ℝ ⥤ C) (m : ∀ {i j}, (i ⟶ j) → (S i ⟶ S j))
    {i j} (a : i ⟶ j) :
    (K.pull S m).route.map a =
      (faceRes 0 (K.le a)).app (S i) ≫ (faceCochain 0 _).map (m a) :=
  rfl

variable [Abelian C]

/-- Vanishing on simplex cohomology through a bound. -/
def Snow (d : ℕ) (k : ℤ) (X : Pan K C) : Prop :=
  Falls d k X.route

namespace Snow

variable {d e : ℕ} {k l : ℤ} {X Y Z : Pan K C}

lemma earlier (x : Snow d k X) (h : l ≤ k) : Snow d l X := Falls.earlier x h

lemma longer (x : Snow d k X) (h : d ≤ e) : Snow e k X := Falls.longer x h

lemma push (x : Snow d k X) (m : X ⟶ Y)
    (h : ∀ {i} (s : K.Look i), IsIso (m.app s)) :
    Snow d k Y :=
  Falls.push x m.route (m.route_iso h)

lemma pull (y : Snow d k Y) (m : X ⟶ Y)
    (h : ∀ {i} (s : K.Look i), IsIso (m.app s)) :
    Snow d k X :=
  Falls.pull y m.route (m.route_iso h)

lemma retract (y : Snow d k Y) (f : X ⟶ Y) (g : Y ⟶ X)
    (h : ∀ {i} (s : K.Look i), f.app s ≫ g.app s = 𝟙 _) :
    Snow d k X := by
  refine Falls.retract y f.route g.route (fun i => ?_)
  have e : f.side i ≫ g.side i = 𝟙 _ := NatTrans.ext (funext h)
  exact ((K.cell i).cochainFunctor.map_comp _ _).symm.trans
    (((K.cell i).cochainFunctor.congr_map e).trans ((K.cell i).cochainFunctor.map_id _))

lemma quotient (x : Snow d k X) (y : Snow e k Y)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ {i} (s : K.Look i), IsSES (f.app s) (g.app s)) :
    Snow (e+d) (k-1) Z := by
  refine Falls.quotient x y f.route g.route (fun i => ?_)
  have : IsSES (f.side i) (g.side i) := .of_app h
  exact this.map (K.cell i).cochainFunctor

end Snow

variable [Abelian D] {d : ℕ} {k : ℤ}
open _root_.HomologicalComplex HomologicalComplex

lemma Snow.post {X : Pan K C} (x : Snow d k X) (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Snow d k (X.post F) := by
  intro n hn
  let m (i) := (K.cell i).cochainIso F (X.node i)
  let g : (H X.route n).post F ⟶ H (X.post F).route n :=
    ⟨fun i => CochainComplex.overH F (m i).hom n,
      fun a => CochainComplex.overH_square F (m _).hom (m _).hom
        (X.route.map a) ((X.post F).route.map a)
        ((K.slope a).compare_resWith F (X.edge a)) n⟩
  exact ((x n hn).post F).push g
    (fun i => inferInstanceAs (IsIso (CochainComplex.overH F (m i).hom n)))

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
