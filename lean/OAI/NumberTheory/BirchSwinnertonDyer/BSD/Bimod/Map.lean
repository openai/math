module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Delta

/-! Morphisms of bimodules over additive functors. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Bimod

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]

structure Map (B : Bimod C) (E : Bimod D) (F : C ⥤ D) where
  edge {X Y} : B.Hom X Y → E.Hom (F.obj X) (F.obj Y)
  add {X Y} (a b : B.Hom X Y) : edge (a + b) = edge a + edge b
  pre {X Y Z} (f : X ⟶ Y) (a : B.Hom Y Z) :
    edge (B.pre f a) = E.pre (F.map f) (edge a)
  post {X Y Z} (a : B.Hom X Y) (f : Y ⟶ Z) :
    edge (B.post a f) = E.post (edge a) (F.map f)

attribute [simp] Map.add Map.pre Map.post

namespace Map
variable {B : Bimod C} {E : Bimod D} {F : C ⥤ D} (m : Map B E F)
variable {X Y X' Y' : C}

def hom (X Y) : B.Hom X Y →+ E.Hom (F.obj X) (F.obj Y) :=
  AddMonoidHom.mk' m.edge m.add

@[simp] theorem zero : m.edge (0 : B.Hom X Y) = 0 := map_zero (m.hom X Y)
@[simp] theorem neg (a : B.Hom X Y) : m.edge (-a) = -m.edge a := map_neg (m.hom X Y) _
@[simp] theorem sub (a b : B.Hom X Y) :
    m.edge (a-b) = m.edge a - m.edge b := map_sub (m.hom X Y) _ _
@[simp] theorem sum {ι : Type*} (a : ι → B.Hom X Y) (s : Finset ι) :
    m.edge (∑ i ∈ s, a i) = ∑ i ∈ s, m.edge (a i) := map_sum (m.hom X Y) ..

@[simp] theorem transfer (a : B.Hom X X) (i : Y ⟶ X) (p : X ⟶ Y) :
    m.edge (B.transfer a i p) = E.transfer (m.edge a) (F.map i) (F.map p) := by
  simp [Bimod.transfer]

theorem square {a : B.Hom X X'} {b : B.Hom Y Y'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : B.Square a b f f') : E.Square (m.edge a) (m.edge b) (F.map f) (F.map f') := by
  rw [Square, ← m.post, ← m.pre, h]

@[instance_reducible] def mobile : B.Mobile ⥤ E.Mobile where
  obj M := ⟨F.obj M.obj, m.edge M.act⟩
  map f := ⟨F.map f.1, m.square (B.equivar f)⟩
  map_id _ := Subtype.ext (F.map_id _)
  map_comp _ _ := Subtype.ext (F.map_comp ..)

instance [F.Additive] : m.mobile.Additive where
  map_add := by intros; exact Subtype.ext (F.map_add ..)

@[instance_reducible] def delta : B.Delta ⥤ E.Delta where
  obj X := ⟨F.obj X.obj⟩
  map f := (F.map f.1, m.edge f.2)
  map_id _ := Prod.ext (F.map_id _) m.zero
  map_comp f g := Prod.ext (F.map_comp ..) (by
    change m.edge (_ + _) = _
    rw [m.add, m.post, m.pre]
    rfl)

instance [F.Additive] : m.delta.Additive where
  map_add := by intros; exact Prod.ext (F.map_add ..) (m.add ..)

@[simp] theorem delta_map_inc (f : X ⟶ Y) :
    m.delta.map (B.inc.map f) = E.inc.map (F.map f) :=
  Prod.ext rfl m.zero

@[simp] theorem delta_map_edge [F.Additive] (a : B.Hom X Y) :
    m.delta.map (B.edge a) = E.edge (m.edge a) :=
  Prod.ext (F.map_zero ..) rfl

end Map

/-- Pull a bimodule back along an additive functor. -/
@[instance_reducible] def pull (E : Bimod D) (F : C ⥤ D) [F.Additive] : Bimod C where
  Hom X Y := E.Hom (F.obj X) (F.obj Y)
  pre f a := E.pre (F.map f) a
  post a f := E.post a (F.map f)
  id_pre := by simp
  post_id := by simp
  comp_pre := by simp
  pre_post := by simp
  post_post := by simp
  add_pre := by simp
  add_post := by simp
  pre_add := by simp
  post_add := by simp

variable {A : Type*} [Category A] [Preadditive A]

/-- External product of edges over a product on vertices. -/
structure Map₂ (B : Bimod C) (E : Bimod D) (M : Bimod A) (obj : C → D → A)
    (map : ∀ {X Y U V}, (X ⟶ Y) → (U ⟶ V) → (obj X U ⟶ obj Y V)) where
  edge {X Y U V} : B.Hom X Y → E.Hom U V → M.Hom (obj X U) (obj Y V)
  add_left {X Y U V} (a b : B.Hom X Y) (c : E.Hom U V) :
    edge (a+b) c = edge a c + edge b c
  add_right {X Y U V} (a : B.Hom X Y) (b c : E.Hom U V) :
    edge a (b+c) = edge a b + edge a c
  pre {X Y Z U V W} (f : X ⟶ Y) (a : B.Hom Y Z) (g : U ⟶ V) (b : E.Hom V W) :
    edge (B.pre f a) (E.pre g b) = M.pre (map f g) (edge a b)
  post {X Y Z U V W} (a : B.Hom X Y) (f : Y ⟶ Z) (b : E.Hom U V) (g : V ⟶ W) :
    edge (B.post a f) (E.post b g) = M.post (edge a b) (map f g)

namespace Map₂

attribute [simp] pre post add_left add_right

variable {B : Bimod C} {E : Bimod D} {M : Bimod A} {obj : C → D → A}
    {map : ∀ {X Y U V}, (X ⟶ Y) → (U ⟶ V) → (obj X U ⟶ obj Y V)}
    (m : Map₂ B E M obj map)

variable {X Y X' Y' : C} {U V U' V' : D}

def left (b : E.Hom U V) : B.Hom X Y →+ M.Hom (obj X U) (obj Y V) :=
  AddMonoidHom.mk' (fun a => m.edge a b) (fun _ _ => m.add_left ..)

def right (a : B.Hom X Y) : E.Hom U V →+ M.Hom (obj X U) (obj Y V) :=
  AddMonoidHom.mk' (m.edge a) (m.add_right a)

@[simp] theorem zero_left (b : E.Hom U V) : m.edge (0 : B.Hom X Y) b = 0 :=
  map_zero (m.left b)
@[simp] theorem zero_right (a : B.Hom X Y) : m.edge a (0 : E.Hom U V) = 0 :=
  map_zero (m.right a)

theorem square {a : B.Hom X X'} {b : B.Hom Y Y'} {c : E.Hom U U'} {d : E.Hom V V'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : U ⟶ V} {g' : U' ⟶ V'}
    (h : B.Square a b f f') (k : E.Square c d g g') :
    M.Square (m.edge a c) (m.edge b d) (map f g) (map f' g') := by
  rw [Square, ← m.post, ← m.pre, h, k]

@[simp] theorem transfer (a : B.Hom X X) (i : Y ⟶ X) (p : X ⟶ Y)
    (b : E.Hom U U) (j : V ⟶ U) (q : U ⟶ V) :
    m.edge (B.transfer a i p) (E.transfer b j q) =
      M.transfer (m.edge a b) (map i j) (map p q) := by
  simp [Bimod.transfer]

end Map₂

end BSD.Bimod

end OAI.NumberTheory.BirchSwinnertonDyer
