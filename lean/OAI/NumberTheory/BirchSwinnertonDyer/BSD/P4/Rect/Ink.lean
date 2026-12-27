module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FrameTests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Alias.Alias

/-!
# Ink: the raw marked quiver

Extends the frame quiver by coefficient and mark columns at single
vertices. No Laurent objects are needed here, only band truncations.

For a view in an abelian category, `InkRule` asserts:
* pointwise coefficient short exact sequences, vanishing rectangle/step on unit;
* `stroke` columns, viewed in Laurent bands, agree after either switch to
  two-vertex stars;
* above them in the unit, designated columns `up` to section vertices.

A numerical rate delimits the valid regions (for expansion and band
transfer); as in Rect, all quiver arrows are total.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect

/-- Labels for root letter, unit, and extension of each mark. -/
inductive Color (M : Type)
  | main | unit | extension (m : M)

inductive Ink (p : Cfg) (M : Type)
  | base
  | hue (c : Color M) (i : Frame p)

variable {p : Cfg} {M : Type}

namespace Ink

def face : Ink p M → Finset ℝ
  | base => ∅
  | hue _ i => i.face

inductive Edge : Ink p M → Ink p M → Type
  | pigment (c) {i j} (f : i ⟶ j) : Edge (hue c i) (hue c j)
  | inMark (m i) : Edge (hue .main i) (hue (.extension m) i)
  | outMark (m i) : Edge (hue (.extension m) i) (hue .unit i)
  | up (x d a) : Edge base (hue .unit (.high (p.single x) d a))
  | stroke (m x v l) : Edge base (hue (.extension m) (.band (p.single x) v 0 l))

instance : Quiver (Ink p M) := ⟨Edge⟩

lemma face_mono {i j : Ink p M} (f : i ⟶ j) : i.face ⊆ j.face := by
  cases f with
  | pigment _ f => exact Frame.face_mono f
  | up | stroke => exact Finset.empty_subset _
  | _ => exact le_rfl

abbrev fromFrame (c : Color M) : Frame p ⥤q Ink p M where
  obj := hue c
  map := Edge.pigment c

end Ink

abbrev Inks (p : Cfg) (M : Type) (C : Type*) [Category* C] := View (Ink p M) C

variable {C D : Type*} [Category* C] [Category* D]

namespace View

variable (X : Inks p M C)

abbrev pigment (c : Color M) : Raw p C := X.pre (Ink.fromFrame c)

abbrev paper : C := X.obj .base

lemma post_pigment (F : C ⥤ D) (c) :
    (X.post F).pigment c = (X.pigment c).post F := rfl

def Hom.pigment {X Y : Inks p M C} (f : X ⟶ Y) (c) :
    X.pigment c ⟶ Y.pigment c :=
  f.pre _

@[simp]
lemma Hom.pigment_app {X Y : Inks p M C} (f : X ⟶ Y) (c i) :
    (f.pigment c).app i = f.app (.hue c i) := rfl

def inMark (m i) :
    (X.pigment .main).obj i ⟶
      (X.pigment (.extension m)).obj i :=
  X.map (Ink.Edge.inMark m i)

lemma post_inMark (F : C ⥤ D) (m i) :
    (X.post F).inMark m i = F.map (X.inMark m i) := rfl

def outMark (m i) :
    (X.pigment (.extension m)).obj i ⟶
      (X.pigment .unit).obj i :=
  X.map (Ink.Edge.outMark m i)

lemma post_outMark (F : C ⥤ D) (m i) :
    (X.post F).outMark m i = F.map (X.outMark m i) := rfl

def up (x d a) :
    X.paper ⟶
      (X.pigment .unit).high (p.single x) d a :=
  X.map (Ink.Edge.up x d a)

lemma post_up (F : C ⥤ D) (x d a) :
    (X.post F).up x d a = F.map (X.up x d a) := rfl

def stroke (m x v l) :
    X.paper ⟶
      (X.pigment (.extension m)).band (p.single x) v 0 l :=
  X.map (Ink.Edge.stroke m x v l)

lemma post_stroke (F : C ⥤ D) (m x v l) :
    (X.post F).stroke m x v l = F.map (X.stroke m x v l) := rfl

variable {X} {Y : Inks p M C} (f : X ⟶ Y)

@[reassoc]
lemma Hom.nat_inMark (m i) :
    X.inMark m i ≫ (f.pigment (.extension m)).app i =
      (f.pigment .main).app i ≫ Y.inMark m i :=
  f.naturality (Ink.Edge.inMark m i)

@[reassoc]
lemma Hom.nat_outMark (m i) :
    X.outMark m i ≫ (f.pigment .unit).app i =
      (f.pigment (.extension m)).app i ≫ Y.outMark m i :=
  f.naturality (Ink.Edge.outMark m i)

@[reassoc]
lemma Hom.nat_up (x d a) :
    X.up x d a ≫ (f.pigment .unit).app (.high (p.single x) d a) =
      f.app .base ≫ Y.up x d a :=
  f.naturality (Ink.Edge.up x d a)

@[reassoc]
lemma Hom.nat_stroke (m x v l) :
    X.stroke m x v l ≫ (f.pigment (.extension m)).app (.band (p.single x) v 0 l) =
      f.app .base ≫ Y.stroke m x v l :=
  f.naturality (Ink.Edge.stroke m x v l)

end View

open SharedCat

structure Wet [HasZeroMorphisms C] (X : Inks p M C) (r : Rate p) : Prop where
  in_sq (m) {i j} (f : i ⟶ j) :
    (X.pigment .main).map f ≫ X.inMark m j =
      X.inMark m i ≫ (X.pigment (.extension m)).map f
  out_sq (m) {i j} (f : i ⟶ j) :
    (X.pigment (.extension m)).map f ≫ X.outMark m j =
      X.outMark m i ≫ (X.pigment .unit).map f
  unit_eye (i) : IsZero ((X.pigment .unit).sight.obj i)
  trunc (m x v) {l l'} (hl : l ≤ l') :
    X.stroke m x v l' ≫
        (X.pigment (.extension m)).scroll le_rfl v 0 l' 0 l =
      X.stroke m x v l
  shade (m x d a) (ha : r.High (p.single x) d a) (nn : 0 ≤ a) (v l) :
    X.stroke m x v l ≫ X.outMark m (.band (p.single x) v 0 l) ≫
        (X.pigment .unit).scroll le_rfl v 0 l (-a v) l =
      X.up x d a ≫ (X.pigment .unit).expand _ d a v (-a v) l le_rfl
  level (m x y) (lt : x < y) {s : p.Plays} (hs : s.val.face = {x, y})
      {v i j k l} (h : r.Cost (p.single x) s v 0 i k l)
      (g : r.Cost (p.single y) s v 0 j k l) :
    X.stroke m x v i ≫ (X.pigment (.extension m)).scroll h.le v 0 i k l =
      X.stroke m y v j ≫ (X.pigment (.extension m)).scroll g.le v 0 j k l

lemma Wet.post [HasZeroMorphisms C] [HasZeroMorphisms D]
    {r : Rate p} {X : Inks p M C}
    (h : Wet X r) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    Wet (X.post F) r where
  unit_eye i := F.map_isZero (h.unit_eye i)
  in_sq m _ _ f := by
    simpa using! F.congr_map (h.in_sq m f)
  out_sq m _ _ f := by
    simpa using! F.congr_map (h.out_sq m f)
  trunc m x v _ _ hl := by
    simpa using! F.congr_map (h.trunc m x v hl)
  shade m x d a ha nn v l := by
    simpa using! F.congr_map (h.shade m x d a ha nn v l)
  level m x y lt _ hs _ _ _ _ _ c g := by
    simpa using! F.congr_map (h.level m x y lt hs c g)

variable [Abelian C] [Abelian D]

structure InkRule (X : Inks p M C) (r : Rate p) : Prop extends Wet X r where
  ses (m i) : IsSES (X.inMark m i) (X.outMark m i)

namespace InkRule

variable {r : Rate p} {X : Inks p M C}

def inject (h : InkRule X r) (m : M) :
    X.pigment .main ⟶ X.pigment (.extension m) :=
  ⟨X.inMark m, h.in_sq m⟩

def project (h : InkRule X r) (m : M) :
    X.pigment (.extension m) ⟶ X.pigment .unit :=
  ⟨X.outMark m, h.out_sq m⟩

@[simp]
lemma inject_app (h : InkRule X r) (m i) :
    (h.inject m).app i = X.inMark m i := rfl

@[simp]
lemma project_app (h : InkRule X r) (m i) :
    (h.project m).app i = X.outMark m i := rfl

lemma post (h : InkRule X r) (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    InkRule (X.post F) r where
  ses m i := (h.ses m i).map F
  toWet := h.toWet.post F

lemma reflect {P : ObjectProperty C} {ι : Type*} {T : ι → C ⥤ D}
    [∀ i, (T i).Additive] (t : Tests P T)
    (hx : ∀ j, P (X.obj j))
    (h : ∀ i, InkRule (X.post (T i)) r) :
    InkRule X r where
  ses m j := tests_ses t (hx _) (hx _) (hx _) fun i => (h i).ses m j
  unit_eye j := t.isZero_reflect (hx _) fun i => (h i).unit_eye j
  in_sq m _ _ f :=
    t.eq_reflect (hx _) (hx _) fun i => by
      simpa using! (h i).in_sq m f
  out_sq m _ _ f :=
    t.eq_reflect (hx _) (hx _) fun i => by
      simpa using! (h i).out_sq m f
  trunc m x v _ _ hl :=
    t.eq_reflect (hx _) (hx _) fun i => by
      simpa using! (h i).trunc m x v hl
  shade m x d a ha nn v l :=
    t.eq_reflect (hx _) (hx _) fun i => by
      simpa using! (h i).shade m x d a ha nn v l
  level m x y lt _ hs _ _ _ _ _ c g :=
    t.eq_reflect (hx _) (hx _) fun i => by
      simpa using! (h i).level m x y lt hs c g

lemma iso {Y : Inks p M C} (h : InkRule X r) (e : X ≅ Y) : InkRule Y r := by
  have u : InkRule (Alias.pack e) r :=
    reflect (Alias.tests _ false) (fun _ => trivial) fun _ => h
  exact u.post (Alias.proj _ true)

end InkRule

end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
