import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
A bicategory is presented by its hom categories and binary horizontal composition. Lax functors with
invertible comparison cells transport adjunctions.
-/

/-! Bundled bicategories and lax functors, presented via a binary horizontal composition. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

universe w v u

structure BicategoryStruct (I : Type u) where
  hom (i j : I) : Type v
  cat (i j) : Category.{w} (hom i j) := by infer_instance
  unit (i : I) : hom i i
  compose {i j k} : hom i j → hom j k → hom i k
  map {i j k} {x x' : hom i j} {y y' : hom j k} :
    (x ⟶ x') → (y ⟶ y') → (compose x y ⟶ compose x' y')
  map_id {i j k} (x : hom i j) (y : hom j k) :
    map (𝟙 x) (𝟙 y) = 𝟙 _
  map_comp {i j k} {x x' x'' : hom i j} {y y' y'' : hom j k}
    (a : x ⟶ x') (a' : x' ⟶ x'') (b : y ⟶ y') (b' : y' ⟶ y'') :
    map (a ≫ a') (b ≫ b') = map a b ≫ map a' b'
  assoc {i j k l} (x : hom i j) (y : hom j k) (z : hom k l) :
    compose (compose x y) z ≅ compose x (compose y z)
  left {i j} (x : hom i j) : compose (unit i) x ≅ x
  right {i j} (x : hom i j) : compose x (unit j) ≅ x
  assoc_naturality {i j k l} {x x' : hom i j} {y y' : hom j k} {z z' : hom k l}
    (a : x ⟶ x') (b : y ⟶ y') (c : z ⟶ z') :
    map (map a b) c ≫ (assoc x' y' z').hom =
    (assoc x y z).hom ≫ map a (map b c)
  left_naturality {i j} {x x' : hom i j} (a : x ⟶ x') :
    map (𝟙 (unit i)) a ≫ (left x').hom = (left x).hom ≫ a
  right_naturality {i j} {x x' : hom i j} (a : x ⟶ x') :
    map a (𝟙 (unit j)) ≫ (right x').hom = (right x).hom ≫ a

attribute [instance] BicategoryStruct.cat

structure BicategoryData (I : Type u) extends BicategoryStruct.{w,v} I where
  pentagon {i j k l m} (x : hom i j) (y : hom j k) (z : hom k l) (t : hom l m) :
    map (assoc x y z).hom (𝟙 t) ≫
      (assoc x (compose y z) t).hom ≫ map (𝟙 x) (assoc y z t).hom =
    (assoc (compose x y) z t).hom ≫ (assoc x y (compose z t)).hom
  triangle {i j k} (x : hom i j) (y : hom j k) :
    (assoc x (unit j) y).hom ≫ map (𝟙 x) (left y).hom = map (right x).hom (𝟙 y)

variable {I J K : Type*}

instance : CoeOut (BicategoryData I) (BicategoryStruct I) := ⟨BicategoryData.toBicategoryStruct⟩

namespace BicategoryStruct

variable (C : BicategoryStruct I) {i j k l : I}
  {x x' : C.hom i j} {y y' : C.hom j k}

attribute [reassoc] map_comp assoc_naturality left_naturality right_naturality

def mapIso (a : x ≅ x') (b : y ≅ y') : C.compose x y ≅ C.compose x' y' where
  hom := C.map a.hom b.hom
  inv := C.map a.inv b.inv
  hom_inv_id := by rw [← map_comp, a.hom_inv_id, b.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, a.inv_hom_id, b.inv_hom_id, map_id]

instance (a : x ⟶ x') [IsIso a] (b : y ⟶ y') [IsIso b] : IsIso (C.map a b) :=
  inferInstanceAs (IsIso (C.mapIso (asIso a) (asIso b)).hom)

@[reassoc]
lemma map_comp_left {x''} (a : x ⟶ x') (a' : x' ⟶ x'') (y : C.hom j k) :
    C.map (a ≫ a') (𝟙 y) = C.map a (𝟙 y) ≫ C.map a' (𝟙 y) := by
  rw [← map_comp, Category.id_comp]

@[reassoc]
lemma map_comp_right (x : C.hom i j) {y''} (b : y ⟶ y') (b' : y' ⟶ y'') :
    C.map (𝟙 x) (b ≫ b') = C.map (𝟙 x) b ≫ C.map (𝟙 x) b' := by
  rw [← map_comp, Category.id_comp]

@[reassoc]
lemma map_exchange (a : x ⟶ x') (b : y ⟶ y') :
    C.map (𝟙 x) b ≫ C.map a (𝟙 y') = C.map a (𝟙 y) ≫ C.map (𝟙 x') b := by
  simp only [← map_comp, Category.id_comp, Category.comp_id]

def prepend (x : C.hom i j) : C.hom j k ⥤ C.hom i k where
  obj := C.compose x
  map := C.map (𝟙 x)
  map_id := C.map_id x
  map_comp := C.map_comp_right x

def append (y : C.hom j k) : C.hom i j ⥤ C.hom i k where
  obj x := C.compose x y
  map a := C.map a (𝟙 y)
  map_id x := C.map_id x y
  map_comp a a' := C.map_comp_left a a' y

@[reassoc]
lemma left_whisker (a : x ⟶ x') :
    C.map (𝟙 (C.unit i)) a = (C.left x).hom ≫ a ≫ (C.left x').inv := by
  rw [← Category.assoc, ← C.left_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

@[reassoc]
lemma right_whisker (a : x ⟶ x') :
    C.map a (𝟙 (C.unit j)) = (C.right x).hom ≫ a ≫ (C.right x').inv := by
  rw [← Category.assoc, ← C.right_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

lemma left_two (x : C.hom i j) (y : C.hom j k) {z z' : C.hom k l} (a : z ⟶ z') :
    C.map (𝟙 (C.compose x y)) a =
    (C.assoc x y z).hom ≫ C.map (𝟙 x) (C.map (𝟙 y) a) ≫ (C.assoc x y z').inv := by
  rw [← Category.assoc, ← C.assoc_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id, map_id]

lemma right_two (a : x ⟶ x') (y : C.hom j k) (z : C.hom k l) :
    C.map a (𝟙 (C.compose y z)) =
    (C.assoc x y z).inv ≫ C.map (C.map a (𝟙 y)) (𝟙 z) ≫ (C.assoc x' y z).hom := by
  rw [C.assoc_naturality, Iso.inv_hom_id_assoc, map_id]

lemma whisker_middle (x : C.hom i j) (b : y ⟶ y') (z : C.hom k l) :
    C.map (C.map (𝟙 x) b) (𝟙 z) =
    (C.assoc x y z).hom ≫ C.map (𝟙 x) (C.map b (𝟙 z)) ≫ (C.assoc x y' z).inv := by
  rw [← Category.assoc, ← C.assoc_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end BicategoryStruct

namespace BicategoryData

attribute [reassoc] pentagon triangle

/-- Objects for the associated bicategory instance. -/
structure Obj (_ : BicategoryData I) where
  of ::
  index : I

instance (C : BicategoryData I) : Bicategory C.Obj where
  Hom i j := C.hom i.index j.index
  homCategory _ _ := C.cat _ _
  id i := C.unit i.index
  comp := C.compose
  whiskerLeft x _ _ b := C.map (𝟙 x) b
  whiskerRight a y := C.map a (𝟙 y)
  associator := C.assoc
  leftUnitor := C.left
  rightUnitor := C.right
  whiskerLeft_id := C.map_id
  whiskerLeft_comp x _ _ _ b b' := C.map_comp_right x b b'
  id_whiskerLeft := C.left_whisker
  comp_whiskerLeft := C.left_two
  id_whiskerRight := C.map_id
  comp_whiskerRight := C.map_comp_left
  whiskerRight_id := C.right_whisker
  whiskerRight_comp := C.right_two
  whisker_assoc x _ _ b z := C.whisker_middle x b z
  whisker_exchange := C.map_exchange
  pentagon := C.pentagon
  triangle := C.triangle

variable (C : BicategoryData I)

/-- Embed an index into the associated bicategory. -/
abbrev node (i : I) : C.Obj := Obj.of i

/-- Embed an arrow into the associated bicategory. -/
abbrev edge {i j} (x : C.hom i j) : C.node i ⟶ C.node j := x

section

/-- A lax functor with given object function. -/
structure LaxFunctor (C : BicategoryStruct I) (D : BicategoryStruct J) (f : I → J) where
  obj {i j} : C.hom i j → D.hom (f i) (f j)
  map {i j} {x x' : C.hom i j} : (x ⟶ x') → (obj x ⟶ obj x')
  map_id {i j} (x : C.hom i j) : map (𝟙 x) = 𝟙 _
  map_comp {i j} {x x' x'' : C.hom i j} (a : x ⟶ x') (a' : x' ⟶ x'') :
    map (a ≫ a') = map a ≫ map a'
  unit (i : I) : D.unit (f i) ⟶ obj (C.unit i)
  cmp {i j k} (x : C.hom i j) (y : C.hom j k) : D.compose (obj x) (obj y) ⟶ obj (C.compose x y)
  naturality {i j k} {x x' : C.hom i j} {y y' : C.hom j k} (a : x ⟶ x') (b : y ⟶ y') :
    D.map (map a) (map b) ≫ cmp x' y' = cmp x y ≫ map (C.map a b)
  assoc {i j k l} (x : C.hom i j) (y : C.hom j k) (z : C.hom k l) :
    D.map (cmp x y) (𝟙 (obj z)) ≫ cmp (C.compose x y) z ≫ map (C.assoc x y z).hom =
      (D.assoc (obj x) (obj y) (obj z)).hom ≫
        D.map (𝟙 (obj x)) (cmp y z) ≫ cmp x (C.compose y z)
  left {i j} (x : C.hom i j) :
    D.map (unit i) (𝟙 (obj x)) ≫ cmp (C.unit i) x ≫ map (C.left x).hom = (D.left (obj x)).hom
  right {i j} (x : C.hom i j) :
    D.map (𝟙 (obj x)) (unit j) ≫ cmp x (C.unit j) ≫ map (C.right x).hom = (D.right (obj x)).hom

end

namespace LaxFunctor

attribute [reassoc] map_comp naturality assoc left right

variable {C : BicategoryStruct I} {D : BicategoryStruct J} {E : BicategoryStruct K} {f : I → J} {g : J → K}
  {i j k l : I} (F : LaxFunctor C D f)

def functor (i j : I) : C.hom i j ⥤ D.hom (f i) (f j) where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

instance {x x' : C.hom i j} (a : x ⟶ x') [IsIso a] : IsIso (F.map a) :=
  inferInstanceAs (IsIso ((F.functor i j).map a))

structure Strong : Prop where
  unit (i : I) : IsIso (F.unit i)
  cmp {i j k : I} (x : C.hom i j) (y : C.hom j k) : IsIso (F.cmp x y)

/-- Horizontally compose two comparisons into a lax functor. -/
def join {x : C.hom i j} {y : C.hom j k} {X : D.hom (f i) (f j)} {Y : D.hom (f j) (f k)}
    (a : X ⟶ F.obj x) (b : Y ⟶ F.obj y) : D.compose X Y ⟶ F.obj (C.compose x y) :=
  D.map a b ≫ F.cmp x y

variable {x x' x'' : C.hom i j} {y y' : C.hom j k} {z : C.hom k l}
  {X X' X'' : D.hom (f i) (f j)} {Y Y' : D.hom (f j) (f k)} {Z : D.hom (f k) (f l)}

@[reassoc]
lemma map_join (a : X ⟶ X') (b : Y ⟶ Y') (a' : X' ⟶ F.obj x) (b' : Y' ⟶ F.obj y) :
    D.map a b ≫ F.join a' b' = F.join (a ≫ a') (b ≫ b') := by
  rw [join, join, D.map_comp, Category.assoc]

@[reassoc]
lemma join_map (a : X ⟶ F.obj x) (b : Y ⟶ F.obj y) (u : x ⟶ x') (v : y ⟶ y') :
    F.join a b ≫ F.map (C.map u v) = F.join (a ≫ F.map u) (b ≫ F.map v) := by
  rw [join, join, D.map_comp, Category.assoc, Category.assoc, F.naturality]

@[reassoc]
lemma join_assoc (a : X ⟶ F.obj x) (b : Y ⟶ F.obj y) (c : Z ⟶ F.obj z) :
    F.join (F.join a b) c ≫ F.map (C.assoc x y z).hom =
      (D.assoc X Y Z).hom ≫ F.join a (F.join b c) := by
  have h := congrArg (D.map (D.map a b) c ≫ ·) (F.assoc x y z)
  simp only [D.assoc_naturality_assoc, ← D.map_comp_assoc, Category.comp_id] at h
  simpa only [join, Category.assoc] using h

@[reassoc]
lemma join_left (a : X ⟶ F.obj x) :
    F.join (F.unit i) a ≫ F.map (C.left x).hom = (D.left X).hom ≫ a := by
  have h := congrArg (D.map (𝟙 (D.unit (f i))) a ≫ ·) (F.left x)
  simp only [D.left_naturality, ← D.map_comp_assoc, Category.id_comp, Category.comp_id] at h
  simpa only [join, Category.assoc] using h

@[reassoc]
lemma join_right (a : X ⟶ F.obj x) :
    F.join a (F.unit j) ≫ F.map (C.right x).hom = (D.right X).hom ≫ a := by
  have h := congrArg (D.map a (𝟙 (D.unit (f j))) ≫ ·) (F.right x)
  simp only [D.right_naturality, ← D.map_comp_assoc, Category.id_comp, Category.comp_id] at h
  simpa only [join, Category.assoc] using h

/-- A commuting square over `F`. -/
def Intertwines (a : X ⟶ F.obj x) (a' : X' ⟶ F.obj x') (u : x ⟶ x') (v : X ⟶ X') : Prop :=
  a ≫ F.map u = v ≫ a'

lemma intertwines_id (a : X ⟶ F.obj x) : F.Intertwines a a (𝟙 x) (𝟙 X) := by
  rw [Intertwines, F.map_id, Category.comp_id, Category.id_comp]

lemma intertwines_assoc (a : X ⟶ F.obj x) (b : Y ⟶ F.obj y) (c : Z ⟶ F.obj z) :
    F.Intertwines (F.join (F.join a b) c) (F.join a (F.join b c))
      (C.assoc x y z).hom (D.assoc X Y Z).hom :=
  F.join_assoc a b c

lemma intertwines_left (a : X ⟶ F.obj x) :
    F.Intertwines (F.join (F.unit i) a) a (C.left x).hom (D.left X).hom :=
  F.join_left a

lemma intertwines_right (a : X ⟶ F.obj x) :
    F.Intertwines (F.join a (F.unit j)) a (C.right x).hom (D.right X).hom :=
  F.join_right a

namespace Intertwines

variable {F}
  {a : X ⟶ F.obj x} {a' : X' ⟶ F.obj x'} {a'' : X'' ⟶ F.obj x''}
  {b : Y ⟶ F.obj y} {b' : Y' ⟶ F.obj y'}
  {u : x ⟶ x'} {v : X ⟶ X'} {s : y ⟶ y'} {t : Y ⟶ Y'}

@[reassoc]
lemma w (h : F.Intertwines a a' u v) : a ≫ F.map u = v ≫ a' := h

lemma comp {u' : x' ⟶ x''} {v' : X' ⟶ X''} (h : F.Intertwines a a' u v) (h' : F.Intertwines a' a'' u' v') :
    F.Intertwines a a'' (u ≫ u') (v ≫ v') := by
  rw [Intertwines, F.map_comp, h.w_assoc, h'.w, Category.assoc]

lemma map (h : F.Intertwines a a' u v) (h' : F.Intertwines b b' s t) :
    F.Intertwines (F.join a b) (F.join a' b') (C.map u s) (D.map v t) := by
  rw [Intertwines, F.join_map, F.map_join, h.w, h'.w]

lemma eq {u' : x ⟶ x'} {v' : X ⟶ X'} (h : F.Intertwines a a' u v) (h' : F.Intertwines a a' u' v')
    (e : u = u') (iso : IsIso a') : v = v' := by
  rw [← cancel_mono a', ← h.w, e, h'.w]

end Intertwines

structure CoherenceLift where
  admissible {i j : I} : C.hom i j → Prop
  unit (i : I) : admissible (C.unit i)
  compose {i j k : I} {x : C.hom i j} {y : C.hom j k} :
    admissible x → admissible y → admissible (C.compose x y)
  unit_iso (i : I) : IsIso (F.unit i)
  cmp_iso {i j k : I} {x : C.hom i j} {y : C.hom j k} :
    admissible x → admissible y → IsIso (F.cmp x y)
  lift {i j : I} (X : D.hom (f i) (f j)) :
    ∃ x : C.hom i j, admissible x ∧ Nonempty (X ≅ F.obj x)

lemma CoherenceLift.join_iso {F : LaxFunctor C D f} (S : F.CoherenceLift) (hx : S.admissible x) (hy : S.admissible y)
    {a : X ⟶ F.obj x} {b : Y ⟶ F.obj y} (ia : IsIso a) (ib : IsIso b) : IsIso (F.join a b) := by
  have := S.cmp_iso hx hy
  unfold join
  infer_instance

end LaxFunctor

namespace LaxFunctor.CoherenceLift

variable {C : BicategoryData I} {D : BicategoryStruct J} {f : I → J} {F : LaxFunctor C D f} {i j k l m : I}

lemma pentagon (S : F.CoherenceLift)
    (X : D.hom (f i) (f j)) (Y : D.hom (f j) (f k)) (Z : D.hom (f k) (f l)) (T : D.hom (f l) (f m)) :
    D.map (D.assoc X Y Z).hom (𝟙 T) ≫
      (D.assoc X (D.compose Y Z) T).hom ≫ D.map (𝟙 X) (D.assoc Y Z T).hom =
      (D.assoc (D.compose X Y) Z T).hom ≫ (D.assoc X Y (D.compose Z T)).hom := by
  obtain ⟨x,hx,⟨a⟩⟩ := S.lift X
  obtain ⟨y,hy,⟨b⟩⟩ := S.lift Y
  obtain ⟨z,hz,⟨c⟩⟩ := S.lift Z
  obtain ⟨t,ht,⟨d⟩⟩ := S.lift T
  have p := (F.intertwines_assoc a.hom b.hom c.hom).map (F.intertwines_id d.hom)
  have q := F.intertwines_assoc a.hom (F.join b.hom c.hom) d.hom
  have r := (F.intertwines_id a.hom).map (F.intertwines_assoc b.hom c.hom d.hom)
  have p' := F.intertwines_assoc (F.join a.hom b.hom) c.hom d.hom
  have q' := F.intertwines_assoc a.hom b.hom (F.join c.hom d.hom)
  refine (p.comp (q.comp r)).eq (p'.comp q') (C.pentagon _ _ _ _) ?_
  exact S.join_iso hx (S.compose hy (S.compose hz ht)) inferInstance
    (S.join_iso hy (S.compose hz ht) inferInstance (S.join_iso hz ht inferInstance inferInstance))

lemma triangle (S : F.CoherenceLift)
    (X : D.hom (f i) (f j)) (Y : D.hom (f j) (f k)) :
    (D.assoc X (D.unit (f j)) Y).hom ≫ D.map (𝟙 X) (D.left Y).hom =
      D.map (D.right X).hom (𝟙 Y) := by
  obtain ⟨x,hx,⟨a⟩⟩ := S.lift X
  obtain ⟨y,hy,⟨b⟩⟩ := S.lift Y
  have p := F.intertwines_assoc a.hom (F.unit j) b.hom
  have q := (F.intertwines_id a.hom).map (F.intertwines_left b.hom)
  have p' := (F.intertwines_right a.hom).map (F.intertwines_id b.hom)
  exact (p.comp q).eq p' (C.triangle _ _) (S.join_iso hx hy inferInstance inferInstance)

end LaxFunctor.CoherenceLift

namespace LaxFunctor

def identity (C : BicategoryStruct I) : LaxFunctor C C (fun i => i) where
  obj x := x
  map a := a
  map_id _ := rfl
  map_comp _ _ := rfl
  unit i := 𝟙 (C.unit i)
  cmp x y := 𝟙 (C.compose x y)
  naturality _ _ := by rw [Category.id_comp, Category.comp_id]
  assoc _ _ _ := by simp only [C.map_id, Category.id_comp, Category.comp_id]
  left _ := by rw [C.map_id, Category.id_comp, Category.id_comp]
  right _ := by rw [C.map_id, Category.id_comp, Category.id_comp]

variable {C : BicategoryStruct I} {D : BicategoryStruct J} {E : BicategoryStruct K} {f : I → J} {g : J → K}
  (F : LaxFunctor C D f) (G : LaxFunctor D E g)

variable {i j k : I}

@[reassoc]
lemma naturality_left {x x' : C.hom i j} (a : x ⟶ x') (y : C.hom j k) :
    D.map (F.map a) (𝟙 (F.obj y)) ≫ F.cmp x' y =
      F.cmp x y ≫ F.map (C.map a (𝟙 y)) := by
  rw [← F.map_id y, F.naturality]

@[reassoc]
lemma naturality_right (x : C.hom i j) {y y' : C.hom j k} (b : y ⟶ y') :
    D.map (𝟙 (F.obj x)) (F.map b) ≫ F.cmp x y' =
      F.cmp x y ≫ F.map (C.map (𝟙 x) b) := by
  rw [← F.map_id x, F.naturality]

def comp : LaxFunctor C E (fun i => g (f i)) where
  obj x := G.obj (F.obj x)
  map a := G.map (F.map a)
  map_id x := by rw [F.map_id, G.map_id]
  map_comp _ _ := by rw [F.map_comp, G.map_comp]
  unit i := G.unit _ ≫ G.map (F.unit i)
  cmp x y := G.cmp _ _ ≫ G.map (F.cmp x y)
  naturality a b := by
    rw [G.naturality_assoc, ← G.map_comp, F.naturality, G.map_comp, Category.assoc]
  assoc x y z := by
    rw [E.map_comp_left_assoc, Category.assoc, G.naturality_left_assoc,
      E.map_comp_right_assoc, G.naturality_right_assoc]
    simp only [← G.map_comp, F.assoc]
    rw [G.map_comp, G.assoc_assoc]
  left x := by
    rw [E.map_comp_left_assoc, Category.assoc, G.naturality_left_assoc]
    simp only [← G.map_comp, F.left, G.left]
  right x := by
    rw [E.map_comp_right_assoc, Category.assoc, G.naturality_right_assoc]
    simp only [← G.map_comp, F.right, G.right]

lemma comp_map {x x' : C.hom i j} (a : x ⟶ x') :
    (F.comp G).map a = G.map (F.map a) := rfl

lemma comp_unit (i : I) : (F.comp G).unit i = G.unit (f i) ≫ G.map (F.unit i) := rfl

lemma comp_cmp (x : C.hom i j) (y : C.hom j k) :
    (F.comp G).cmp x y = G.cmp _ _ ≫ G.map (F.cmp x y) := rfl

end LaxFunctor

variable {B : BicategoryStruct I} {D : BicategoryStruct J} {f : I → J}

structure Icon (F G : LaxFunctor B D f) where
  app {i j} (x : B.hom i j) : F.obj x ⟶ G.obj x
  naturality {i j} {x x' : B.hom i j} (a : x ⟶ x') :
    F.map a ≫ app x' = app x ≫ G.map a
  unit (i : I) : F.unit i ≫ app (B.unit i) = G.unit i
  cmp {i j k} (x : B.hom i j) (y : B.hom j k) :
    F.cmp x y ≫ app (B.compose x y) = D.map (app x) (app y) ≫ G.cmp x y

attribute [reassoc] Icon.naturality Icon.unit Icon.cmp

end BicategoryData

abbrev BicategoryStruct.reindex (C : BicategoryStruct J) (r : I → J) : BicategoryStruct I where
  hom i j := C.hom (r i) (r j)
  unit i := C.unit (r i)
  compose := C.compose
  map := C.map
  map_id := C.map_id
  map_comp := C.map_comp
  assoc := C.assoc
  left := C.left
  right := C.right
  assoc_naturality := C.assoc_naturality
  left_naturality := C.left_naturality
  right_naturality := C.right_naturality

abbrev BicategoryData.reindex (C : BicategoryData J) (r : I → J) : BicategoryData I where
  toBicategoryStruct := C.toBicategoryStruct.reindex r
  pentagon := C.pentagon
  triangle := C.triangle

def BicategoryData.LaxFunctor.reindex {C : BicategoryStruct I} {D : BicategoryStruct J} {f : I → J} (F : LaxFunctor C D f) (r : K → I) :
    LaxFunctor (C.reindex r) D (fun i => f (r i)) where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp
  unit i := F.unit (r i)
  cmp := F.cmp
  naturality := F.naturality
  assoc := F.assoc
  left := F.left
  right := F.right

def BicategoryData.LaxFunctor.changeTarget {C : BicategoryStruct I} {D : BicategoryStruct J} {r : K → J} (f : I → K)
    (F : LaxFunctor C D (fun i => r (f i))) : LaxFunctor C (D.reindex r) f where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp
  unit := F.unit
  cmp := F.cmp
  naturality := F.naturality
  assoc := F.assoc
  left := F.left
  right := F.right

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

universe w v u

namespace BicategoryData

variable {I J : Type*}

structure Adj (C : BicategoryData I) {i j : I} (x : C.hom i j) (y : C.hom j i) where
  unit : C.unit i ⟶ C.compose x y
  counit : C.compose y x ⟶ C.unit j
  left :
    C.map unit (𝟙 x) ≫ (C.assoc x y x).hom ≫
      C.map (𝟙 x) counit ≫ (C.right x).hom =
      (C.left x).hom
  right :
    C.map (𝟙 y) unit ≫ (C.assoc y x y).inv ≫
      C.map counit (𝟙 y) ≫ (C.left y).hom =
      (C.right y).hom

attribute [reassoc] Adj.left Adj.right

open Bicategory

lemma left_path {B : Type*} [Bicategory B] {i j : B} {f : i ⟶ j} {g : j ⟶ i}
    (u : 𝟙 i ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 j) :
    leftZigzag u v = u ▷ f ≫ (α_ f g f).hom ≫ f ◁ v := by
  unfold leftZigzag
  bicategory

lemma right_path {B : Type*} [Bicategory B] {i j : B} {f : i ⟶ j} {g : j ⟶ i}
    (u : 𝟙 i ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 j) :
    rightZigzag u v = g ◁ u ≫ (α_ g f g).inv ≫ v ▷ g := by
  unfold rightZigzag
  bicategory

variable {i j : I}

namespace Adj

variable {C : BicategoryData I} {x : C.hom i j} {y : C.hom j i}

def toAdj (a : Adj C x y) : Bicategory.Adjunction (C.edge x) (C.edge y) where
  unit := a.unit
  counit := a.counit
  left_triangle := by
    rw [left_path, ← cancel_mono (ρ_ (C.edge x)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact a.left
  right_triangle := by
    rw [right_path, ← cancel_mono (λ_ (C.edge y)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact a.right

def ofAdj (a : Bicategory.Adjunction (C.edge x) (C.edge y)) : Adj C x y where
  unit := a.unit
  counit := a.counit
  left := by
    have h := congrArg (· ≫ (ρ_ (C.edge x)).hom) a.left_triangle
    simp only [left_path, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  right := by
    have h := congrArg (· ≫ (λ_ (C.edge y)).hom) a.right_triangle
    simp only [right_path, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h

end Adj

namespace LaxFunctor

variable {C : BicategoryData I} {D : BicategoryData J} {f : I → J} (F : LaxFunctor C D f)
  {x : C.hom i j} {y : C.hom j i}

lemma Intertwines.inverse {F : LaxFunctor C D f}
    {x' : C.hom i j} {X X' : D.hom (f i) (f j)}
    {a : X ⟶ F.obj x} {a' : X' ⟶ F.obj x'}
    {u : x ≅ x'} {v : X ≅ X'}
    (h : F.Intertwines a a' u.hom v.hom) :
    F.Intertwines a' a u.inv v.inv := by
  rw [Intertwines, ← cancel_epi v.hom, Iso.hom_inv_id_assoc,
    ← h.w_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

/-- Transport an adjunction through a lax functor, specifying the would-be unit and counit in
the target. -/
def transportAdj (h : Adj C x y)
    {X : D.hom (f i) (f j)} {Y : D.hom (f j) (f i)}
    (a : X ⟶ F.obj x) (b : Y ⟶ F.obj y) [IsIso a] [IsIso b]
    (u : D.unit (f i) ⟶ D.compose X Y) (v : D.compose Y X ⟶ D.unit (f j))
    (hu : F.Intertwines (F.unit i) (F.join a b) h.unit u)
    (hv : F.Intertwines (F.join b a) (F.unit j) h.counit v) : Adj D X Y where
  unit := u
  counit := v
  left := by
    have p := hu.map (F.intertwines_id a)
    have q := F.intertwines_assoc a b a
    have r := (F.intertwines_id a).map hv
    have s := F.intertwines_right a
    exact (p.comp (q.comp (r.comp s))).eq (F.intertwines_left a) h.left inferInstance
  right := by
    have p := (F.intertwines_id b).map hu
    have q := (F.intertwines_assoc b a b).inverse
    have r := hv.map (F.intertwines_id b)
    have s := F.intertwines_left b
    exact (p.comp (q.comp (r.comp s))).eq (F.intertwines_right b) h.right inferInstance

def adj (h : Adj C x y)
    (u : D.unit (f i) ⟶ D.compose (F.obj x) (F.obj y))
    (v : D.compose (F.obj y) (F.obj x) ⟶ D.unit (f j))
    (hu : u ≫ F.cmp x y = F.unit i ≫ F.map h.unit)
    (hv : v ≫ F.unit j = F.cmp y x ≫ F.map h.counit) :
    Adj D (F.obj x) (F.obj y) :=
  F.transportAdj h (𝟙 _) (𝟙 _) u v
    (by rw [Intertwines, join, D.map_id, Category.id_comp, hu])
    (by rw [Intertwines, join, D.map_id, Category.id_comp, hv])

/-- Map an adjunction through a lax functor. In addition to invertibility of the lax functor
unit at one object, only requires invertibility of the comparison on `(x,y)` (not `(y,x)`). -/
def mapAdj (h : Adj C x y) [IsIso (F.cmp x y)] [IsIso (F.unit j)] :
    Adj D (F.obj x) (F.obj y) :=
  F.adj h
    (F.unit i ≫ F.map h.unit ≫ inv (F.cmp x y))
    (F.cmp y x ≫ F.map h.counit ≫ inv (F.unit j))
    (by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    (by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id])

end LaxFunctor

variable (B : Type*) [Bicategory B]

/-- Bundle a bicategory as a `BicategoryData`. Horizontal composition starts by whiskering the
first 2-cell. -/
def ofBicategory : BicategoryData B where
  hom i j := i ⟶ j
  unit i := 𝟙 i
  compose x y := x ≫ y
  map {_ _ _ _ x' y _} a b := a ▷ y ≫ x' ◁ b
  map_id _ _ := by rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  map_comp _ _ _ _ := by
    rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      Category.assoc, whisker_exchange_assoc]
  assoc x y z := α_ x y z
  left x := λ_ x
  right x := ρ_ x
  assoc_naturality _ _ _ := by
    rw [comp_whiskerRight, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [associator_naturality_right, associator_naturality_middle_assoc,
      associator_naturality_left_assoc]
  left_naturality _ := by rw [id_whiskerRight, Category.id_comp, leftUnitor_naturality]
  right_naturality _ := by rw [whiskerLeft_id, Category.comp_id, rightUnitor_naturality]
  pentagon _ _ _ _ := by
    rw [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp, Bicategory.pentagon]
  triangle _ _ := by
    rw [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp, Bicategory.triangle]

end BicategoryData

end

end OAI.CategoryTheory.DG
