module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Plates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Fee


@[expose] public section
noncomputable section

universe v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory

abbrev PVec (p : Cfg) := Wide.Pole p.V

inductive Eye (p : Cfg)
  | cell (B : Plate)
  | step (s : p.Plays) (I : Slab)

namespace Eye

variable {p : Cfg}

def face : Eye p → Finset ℝ
  | cell B => B.face
  | step s _ => s.val.face

inductive Edge : Eye p → Eye p → Type
  | act {A B} (h : A ≤ B) : Edge (cell A) (cell B)
  | turn {s t : p.Plays} {I J} (h : Pass s t I J) : Edge (step s I) (step t J)
  | showCell {s : p.Plays} {B} (h : Thick p.height s B) :
      Edge (step s (B.slab s.val.root)) (cell B)
  | skim {s : p.Plays} {B} (h : Gen s B) :
      Edge (cell B) (step s (B.slab s.val.root))

instance : Quiver (Eye p) := ⟨Edge⟩

theorem face_mono {i j : Eye p} (f : i ⟶ j) : i.face ⊆ j.face := by
  cases f with
  | act h => exact h.1
  | turn h => exact h.le.1
  | showCell h => exact h.face.le
  | skim h => exact h.face.ge

end Eye

inductive Frame (p : Cfg)
  | eye (i : Eye p)
  | high (s : p.Plays) (c : ℝ) (a : PVec p)
  | band (s : p.Plays) (v : p.V) (k l : ℝ)

namespace Frame

variable {p : Cfg}

def face : Frame p → Finset ℝ
  | eye i => i.face
  | high s _ _ => s.val.face
  | band s _ _ _ => s.val.face

inductive Edge : Frame p → Frame p → Type
  | eyeEdge {i j} (f : i ⟶ j) : Edge (eye i) (eye j)
  | carry {s t} (h : s ≤ t) (c a d b) : Edge (high s c a) (high t d b)
  | scroll {s t} (h : s ≤ t) (v k l k' l') : Edge (band s v k l) (band t v k' l')
  | expand (s c) (a : PVec p) (v k l) (h : k ≤ -a v) :
      Edge (high s c a) (band s v k l)
  | see (s c a I) : Edge (high s c a) (eye (.step s I))

instance : Quiver (Frame p) := ⟨Edge⟩

theorem face_mono {i j : Frame p} (f : i ⟶ j) : i.face ⊆ j.face := by
  cases f with
  | eyeEdge f => exact Eye.face_mono f
  | carry h => exact h.1
  | scroll h => exact h.1
  | expand => exact le_rfl
  | see => exact le_rfl

abbrev fromEye : Eye p ⥤q Frame p where
  obj := eye
  map := Edge.eyeEdge

end Frame

/-- The reading part of a raw diagram. -/
abbrev Sight (p : Cfg) (C : Type u) [Category.{v} C] := View (Eye p) C

abbrev Raw (p : Cfg) (C : Type u) [Category.{v} C] := View (Frame p) C

namespace View

variable {p : Cfg} {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

abbrev sight (R : Raw p C) : Sight p C := R.pre Frame.fromEye

def Hom.sight {R S : Raw p C} (a : R ⟶ S) : R.sight ⟶ S.sight :=
  a.pre Frame.fromEye

@[simp] theorem Hom.sight_app {R S : Raw p C} (a : R ⟶ S) (i) :
    a.sight.app i = a.app (.eye i) := rfl

section
variable (X : Sight p C)


abbrev cell (B) := X.obj (.cell B)

abbrev step (s I) := X.obj (.step s I)

def act {A B} (h : A ≤ B) :
    X.cell A ⟶ X.cell B :=
  X.map (Eye.Edge.act h)

def turn {s t : p.Plays} {I J} (h : Pass s t I J) :
    X.step s I ⟶ X.step t J :=
  X.map (Eye.Edge.turn h)

def showCell {s : p.Plays} {B} (h : Thick p.height s B) :
    X.step s (B.slab s.val.root) ⟶ X.cell B :=
  X.map (Eye.Edge.showCell h)

def skim {s : p.Plays} {B} (h : Gen s B) :
    X.cell B ⟶ X.step s (B.slab s.val.root) :=
  X.map (Eye.Edge.skim h)

variable (G : C ⥤ D)

theorem post_cell (B) :
    (X.post G).cell B = G.obj (X.cell B) := rfl

theorem post_step (s I) :
    (X.post G).step s I = G.obj (X.step s I) := rfl

theorem post_act {A B} (h : A ≤ B) :
    (X.post G).act h = G.map (X.act h) := rfl

theorem post_turn {s t : p.Plays} {I J} (h : Pass s t I J) :
    (X.post G).turn h = G.map (X.turn h) := rfl

theorem post_showCell {s : p.Plays} {B} (h : Thick p.height s B) :
    (X.post G).showCell h = G.map (X.showCell h) := rfl

theorem post_skim {s : p.Plays} {B} (h : Gen s B) :
    (X.post G).skim h = G.map (X.skim h) := rfl

variable {X} {Y : Sight p C} (α : X ⟶ Y)

@[reassoc]
theorem Hom.nat_act {A B} (h : A ≤ B) :
    X.act h ≫ α.app (.cell B) =
    α.app (.cell A) ≫ Y.act h :=
  α.naturality (Eye.Edge.act h)

@[reassoc]
theorem Hom.nat_turn {s t : p.Plays} {I J} (h : Pass s t I J) :
    X.turn h ≫ α.app (.step t J) =
    α.app (.step s I) ≫ Y.turn h :=
  α.naturality (Eye.Edge.turn h)

@[reassoc]
theorem Hom.nat_showCell {s : p.Plays} {B} (h : Thick p.height s B) :
    X.showCell h ≫ α.app (.cell B) =
    α.app (.step s (B.slab s.val.root)) ≫ Y.showCell h :=
  α.naturality (Eye.Edge.showCell h)

@[reassoc]
theorem Hom.nat_skim {s : p.Plays} {B} (h : Gen s B) :
    X.skim h ≫ α.app (.step s (B.slab s.val.root)) =
    α.app (.cell B) ≫ Y.skim h :=
  α.naturality (Eye.Edge.skim h)

end


section
variable (X : Raw p C)


abbrev high (s c a) := X.obj (.high s c a)

abbrev band (s v k l) := X.obj (.band s v k l)

def carry {s t} (h : s ≤ t) (c a d b) :
    X.high s c a ⟶ X.high t d b :=
  X.map (Frame.Edge.carry h c a d b)

def scroll {s t} (h : s ≤ t) (v k l k' l') :
    X.band s v k l ⟶ X.band t v k' l' :=
  X.map (Frame.Edge.scroll h v k l k' l')

def expand (s c) (a : PVec p) (v k l) (h : k ≤ -a v) :
    X.high s c a ⟶ X.band s v k l :=
  X.map (Frame.Edge.expand s c a v k l h)

def see (s c a I) :
    X.high s c a ⟶ X.sight.step s I :=
  X.map (Frame.Edge.see s c a I)

variable (G : C ⥤ D)

theorem post_high (s c a) :
    (X.post G).high s c a = G.obj (X.high s c a) := rfl

theorem post_band (s v k l) :
    (X.post G).band s v k l = G.obj (X.band s v k l) := rfl

theorem post_carry {s t} (h : s ≤ t) (c a d b) :
    (X.post G).carry h c a d b = G.map (X.carry h c a d b) := rfl

theorem post_scroll {s t} (h : s ≤ t) (v k l k' l') :
    (X.post G).scroll h v k l k' l' = G.map (X.scroll h v k l k' l') := rfl

theorem post_expand (s c) (a : PVec p) (v k l) (h : k ≤ -a v) :
    (X.post G).expand s c a v k l h = G.map (X.expand s c a v k l h) := rfl

theorem post_see (s c a I) :
    (X.post G).see s c a I = G.map (X.see s c a I) := rfl

variable {X} {Y : Raw p C} (α : X ⟶ Y)

@[reassoc]
theorem Hom.nat_carry {s t} (h : s ≤ t) (c a d b) :
    X.carry h c a d b ≫ α.app (.high t d b) =
    α.app (.high s c a) ≫ Y.carry h c a d b :=
  α.naturality (Frame.Edge.carry h c a d b)

@[reassoc]
theorem Hom.nat_scroll {s t} (h : s ≤ t) (v k l k' l') :
    X.scroll h v k l k' l' ≫ α.app (.band t v k' l') =
    α.app (.band s v k l) ≫ Y.scroll h v k l k' l' :=
  α.naturality (Frame.Edge.scroll h v k l k' l')

@[reassoc]
theorem Hom.nat_expand (s c) (a : PVec p) (v k l) (h : k ≤ -a v) :
    X.expand s c a v k l h ≫ α.app (.band s v k l) =
    α.app (.high s c a) ≫ Y.expand s c a v k l h :=
  α.naturality (Frame.Edge.expand s c a v k l h)

@[reassoc]
theorem Hom.nat_see (s c a I) :
    X.see s c a I ≫ α.app (.eye (.step s I)) =
    α.app (.high s c a) ≫ Y.see s c a I :=
  α.naturality (Frame.Edge.see s c a I)

end

end View
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
