import OAI.CategoryTheory.DG.SlotProjections

/-!
Strictly indexed categories give rise to a Grothendieck construction with covariant transport in the
fibers.
-/

/-! A functor into categories as an action (`IndexedCat`). -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

universe v v' u u' w w' t t'
variable {I : Type u} [Category.{v} I] {J : Type u'} [Category.{v'} J]

structure IndexedCat (B : I → Type t) [∀ i, Category.{w} (B i)] where
  act {i j : I} (f : i ⟶ j) : B i ⥤ B j
  id_act (i : I) : act (𝟙 i) = 𝟭 _
  comp_act {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    act (f ≫ g) = act f ⋙ act g

variable {B : I → Type t} [∀ i, Category.{w} (B i)]
  (s : IndexedCat B) {i j k : I}

attribute [simp] IndexedCat.id_act IndexedCat.comp_act

structure Grothendieck (s : IndexedCat B) where
  base : I
  fiber : B base

theorem cast_map {F G : I ⥤ J} (h : F = G) {X Y} (f : X ⟶ Y) :
    F.map f = eqToHom (by rw [h]) ≫ G.map f ≫ eqToHom (by rw [h]) := by subst G; simp

@[simp] theorem IndexedCat.id_map {x y : B i} (f : x ⟶ y) :
    (s.act (𝟙 i)).map f = eqToHom (by simp) ≫ f ≫ eqToHom (by simp) :=
  cast_map (s.id_act i) f

@[simp] theorem IndexedCat.comp_map {x y : B i} (a : i ⟶ j) (b : j ⟶ k) (f : x ⟶ y) :
    (s.act (a ≫ b)).map f =
      eqToHom (by simp) ≫ (s.act b).map ((s.act a).map f) ≫ eqToHom (by simp) :=
  cast_map (s.comp_act a b) f

namespace Grothendieck

attribute [local simp] eqToHom_map

variable {s}

structure Hom (x y : Grothendieck s) where
  base : x.base ⟶ y.base
  fiber : (s.act base).obj x.fiber ⟶ y.fiber

variable {x y z : Grothendieck s}

def Hom.id (x : Grothendieck s) : Hom x x :=
  ⟨𝟙 _, eqToHom (by simp)⟩

def castSrc {a b c : I} (h : a = b) (f : b ⟶ c) : a ⟶ c := h ▸ f

@[simp] theorem castSrc_eq {a b c : I} (h : a = b) (f : b ⟶ c) :
    castSrc h f = eqToHom h ≫ f := by subst a; simp [castSrc]

def Hom.comp (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.base ≫ g.base, castSrc (by simp) ((s.act g.base).map f.fiber ≫ g.fiber)⟩

theorem Hom.ext {f g : Hom x y} (h : f.base = g.base)
    (e : f.fiber = eqToHom (by rw [h]) ≫ g.fiber) :
    f = g := by
  rcases f with ⟨a, _⟩
  rcases g with ⟨b, _⟩
  change a = b at h
  subst b
  simpa using e

instance : Category (Grothendieck s) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (id_comp _) (by simp [Hom.comp, Hom.id])
  comp_id _ := Hom.ext (comp_id _) (by simp [Hom.comp, Hom.id])
  assoc _ _ _ := Hom.ext (assoc ..) (by simp [Hom.comp])

theorem ext {f g : x ⟶ y} (h : f.base = g.base)
    (e : f.fiber = eqToHom (by rw [h]) ≫ g.fiber) : f = g := Hom.ext h e

@[simp] theorem id_fiber (x : Grothendieck s) :
    Hom.fiber (𝟙 x) = eqToHom (congrArg (fun F : B x.base ⥤ B x.base => F.obj x.fiber)
      (s.id_act x.base)) := rfl

@[simp] theorem comp_base (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).base = f.base ≫ g.base := rfl

@[simp] theorem comp_fiber (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).fiber = eqToHom (by simp) ≫ (s.act g.base).map f.fiber ≫ g.fiber :=
  castSrc_eq _ _

variable (s)

@[simps] def projection : Grothendieck s ⥤ I where
  obj x := x.base
  map f := f.base

abbrev fiberInclusion (i : I) : B i ⥤ Grothendieck s where
  obj x := ⟨i, x⟩
  map f := ⟨𝟙 _, castSrc (by simp) f⟩
  map_id _ := ext rfl (by simp)
  map_comp _ _ := ext (comp_id _).symm (by simp)

@[simp] theorem fiberInclusion_fiber {a b : B i} (f : a ⟶ b) :
    ((fiberInclusion s i).map f).fiber = eqToHom (by simp) ≫ f :=
  castSrc_eq _ _

theorem fiberInclusion_pre {a b : B i} (f : a ⟶ b)
    (g : (fiberInclusion s i).obj b ⟶ z) :
    ((fiberInclusion s i).map f ≫ g).fiber = eqToHom (by simp) ≫ (s.act g.base).map f ≫
      g.fiber := by
  simp

abbrev lift (h : i ⟶ j) (x : B i) :
    (fiberInclusion s i).obj x ⟶ (fiberInclusion s j).obj ((s.act h).obj x) :=
  ⟨h, 𝟙 _⟩

@[simp] theorem lift_fiber (h : i ⟶ j) (x : B i) :
    (lift s h x).fiber = 𝟙 ((s.act h).obj x) := rfl

theorem factor (f : x ⟶ y) :
    lift s f.base x.fiber ≫ (fiberInclusion s y.base).map f.fiber = f :=
  ext (comp_id _) (by simp)

@[reassoc] theorem lift_nat (h : i ⟶ j) {a b : B i} (f : a ⟶ b) :
    (fiberInclusion s i).map f ≫ lift s h b =
      lift s h a ≫ (fiberInclusion s j).map ((s.act h).map f) :=
  ext (by simp) (by simp)

end Grothendieck

variable {C : J → Type t'} [∀ j, Category.{w'} (C j)]
  (t : IndexedCat C)

/-- Strict change of action along `F`. -/
structure IndexedCat.Change (F : I ⥤ J) where
  fiberMap (i : I) : B i ⥤ C (F.obj i)
  match_act {i j : I} (f : i ⟶ j) :
    fiberMap i ⋙ t.act (F.map f) = s.act f ⋙ fiberMap j

namespace IndexedCat.Change

variable {s t} {F : I ⥤ J} (c : s.Change t F)
open Grothendieck
attribute [local simp] eqToHom_map

theorem agree (f : i ⟶ j) (a : B i) :
    (t.act (F.map f)).obj ((c.fiberMap i).obj a) = (c.fiberMap j).obj ((s.act f).obj a) :=
  congrArg (fun G => G.obj a) (c.match_act f)

@[simp] theorem match_map (f : i ⟶ j) {a b : B i} (g : a ⟶ b) :
    (t.act (F.map f)).map ((c.fiberMap i).map g) = eqToHom (c.agree f a) ≫
      (c.fiberMap j).map ((s.act f).map g) ≫ eqToHom (c.agree f b).symm :=
  cast_map (c.match_act f) g

abbrev totalMap : Grothendieck s ⥤ Grothendieck t where
  obj x := ⟨F.obj x.base, (c.fiberMap x.base).obj x.fiber⟩
  map f := ⟨F.map f.base, castSrc (c.agree ..) ((c.fiberMap _).map f.fiber)⟩
  map_id x := ext (F.map_id _) (by simp)
  map_comp f g := ext (F.map_comp ..) (by simp)

@[simp] theorem totalMap_fiber {x y : Grothendieck s} (f : x ⟶ y) :
    (c.totalMap.map f).fiber = eqToHom (c.agree f.base _) ≫ (c.fiberMap _).map f.fiber :=
  castSrc_eq ..

theorem totalMap_fiberInclusion (i : I) :
    fiberInclusion s i ⋙ c.totalMap = c.fiberMap i ⋙ fiberInclusion t (F.obj i) := by
  refine _root_.CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  simp only [eqToHom_refl, id_comp, comp_id, Functor.comp_map]
  exact Grothendieck.ext (by simp) (by simp)

end IndexedCat.Change

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

universe v v' u u' w w' t t'
variable {I : Type u} [Category.{v} I] {J : Type u'} [Category.{v'} J]

structure StrictOnSlots [HasProjections I] [HasProjections J] (F : I ⥤ J) : Prop where
  slots (i : I) : Slot i = Slot (F.obj i)
  slotMaps {i j : I} (f : i ⟶ j) (s : Slot i) :
    slotMap (F.map f) (cast (slots i) s) = (slotMap f s).map (cast (slots j))
  proj : ∀ {i j : I} {f : i ⟶ j}, Projects f → Projects (F.map f)

section

variable [HasProjections I] [HasProjections J] {F : I ⥤ J} {i j : I}

theorem StrictOnSlots.live_eq (h : StrictOnSlots F) (f : i ⟶ j) (s : Slot i) :
    cast (h.slots i) s ∈ live (F.map f) ↔ s ∈ live f := by
  simp only [live, Set.mem_ofPred, h.slotMaps]
  cases slotMap f s <;> simp

theorem StrictOnSlots.preservesSlots (h : StrictOnSlots F) : PreservesSlots F where
  active {x y f} a := by
    rintro s
    obtain ⟨s, rfl⟩ := (Equiv.cast (h.slots x)).surjective s
    exact (h.live_eq f s).mpr (a s)
  blank x e := (h.slots x) ▸ e
  projects := h.proj
  cuts {x _ _ p q} c := ⟨h.proj c.fst, h.proj c.snd, by
    ext s
    obtain ⟨s, rfl⟩ := (Equiv.cast (h.slots x)).surjective s
    refine (h.live_eq q s).trans ?_
    rw [c.compl]
    exact not_congr (h.live_eq p s).symm⟩
  slots := ⟨fun i => Equiv.cast (h.slots i), h.slotMaps⟩

theorem slotMap_eqToHom {i j : I} (h : i = j) (s : Slot i) :
    slotMap (eqToHom h) s = some (cast (by rw [h]) s) := by subst j; simp

end

private theorem factor_active [HasProjections I] {a b c : I} {p : a ⟶ b}
    (hp : Projects p) (f : a ⟶ c) (e : live f = live p) :
    ∃ g : b ⟶ c, Active g ∧ p ≫ g = f := by
  obtain ⟨d, q, g, hq, hg, rfl⟩ := HasProjections.factor f
  have : live (q ≫ g) = live q := by
    ext s
    simp only [live, Set.mem_ofPred, slotMap_comp]
    cases slotMap q s with
    | none => simp
    | some t => simp [hg t]
  obtain ⟨rfl, k⟩ := HasProjections.proj_unique hp hq (e.symm.trans this)
  simp at k
  subst q
  exact ⟨g, hg, rfl⟩

variable {B : I → Type t} [∀ i, Category.{w} (B i)] [∀ i, HasProjections (B i)]

class IndexedCat.StrictTransport (s : IndexedCat B) : Prop where
  strictOnSlots_act {i j : I} (f : i ⟶ j) : StrictOnSlots (s.act f)

namespace Grothendieck
variable {s : IndexedCat B} [s.StrictTransport] {i j : I}

abbrev strictTransport (s : IndexedCat B) [s.StrictTransport] {i j : I} (f : i ⟶ j) :
    StrictOnSlots (s.act f) :=
  IndexedCat.StrictTransport.strictOnSlots_act f

local instance totalSlot : HasSlots (Grothendieck s) where
  Slot x := Slot x.fiber
  slotMap f k := slotMap f.fiber (cast ((strictTransport s f.base).slots _) k)
  slotMap_id _ := by simp [slotMap_eqToHom]
  slotMap_comp f g k := by
    simp only [comp_fiber, slotMap_comp, slotMap_eqToHom, Option.bind_some, cast_cast]
    simpa only [cast_cast, Option.bind_map, Function.comp_def] using
      congrArg (fun r => r.bind (slotMap g.fiber))
        ((strictTransport s g.base).slotMaps f.fiber (cast ((strictTransport s f.base).slots _) k))

variable (s) {a b : B i}

theorem slotMap_fiberInclusion (p : a ⟶ b) (k : Slot a) :
    slotMap ((fiberInclusion s i).map p) k = slotMap p k := by
  unfold slotMap totalSlot
  simp [slotMap_eqToHom]
  rfl

theorem live_fiberInclusion (p : a ⟶ b) : live ((fiberInclusion s i).map p) = live p :=
  Set.ext fun _ => exists_congr fun _ => by rw [slotMap_fiberInclusion]

inductive Proj : {x y : Grothendieck s} → (x ⟶ y) → Prop
| mk {i : I} {a b : B i} (p : a ⟶ b) (h : Projects p) : Proj ((fiberInclusion s i).map p)

theorem fiberInclusion_epi (p : a ⟶ b) (hp : Projects p) :
    Epi ((fiberInclusion s i).map p) := by
  constructor
  rintro z ⟨f, u⟩ ⟨g, v⟩ e
  have l := congrArg Hom.base e
  simp at l
  subst g
  dsimp [CategoryStruct.comp, Hom.comp] at e
  injection e with _ e
  simp [eqToHom_map] at e
  have := HasProjections.proj_epi ((strictTransport s f).proj hp)
  rw [cancel_epi, cancel_epi] at e
  cases e
  rfl

variable {s}

instance : HasProjections (Grothendieck s) where
  toHasSlots := totalSlot
  Projects _ _ p := Proj s p
  proj_mult := {
    id_mem := by
      rintro ⟨i, a⟩
      change Proj s (𝟙 ((fiberInclusion s i).obj a))
      rw [← (fiberInclusion s i).map_id]
      exact Proj.mk (s := s) (𝟙 a) (Projects.id_mem _)
    comp_mem := by
      rintro _ _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩
      rw [← map_comp]
      exact .mk _ (Projects.comp_mem _ _ hp hq)
  }
  proj_inert := by
    rintro _ _ _ ⟨p, hp⟩ t
    obtain ⟨k, h, u⟩ := HasProjections.proj_inert hp t
    exact ⟨k, (slotMap_fiberInclusion s p k).trans h, fun l e => u l
        ((slotMap_fiberInclusion s p l).symm.trans e)⟩
  proj_exists x L := by
    obtain ⟨b, p, hp, e⟩ := HasProjections.proj_exists x.fiber L
    exact ⟨_, _, Proj.mk p hp, (live_fiberInclusion s p).trans e⟩
  proj_unique := by
    rintro _ _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ h
    rw [live_fiberInclusion, live_fiberInclusion] at h
    obtain ⟨rfl, e⟩ := HasProjections.proj_unique hp hq h
    simp at e
    subst q
    exact ⟨rfl, comp_id _⟩
  proj_epi := by
    rintro _ _ _ ⟨p, hp⟩
    exact fiberInclusion_epi s p hp
  factor f := by
    rename_i x y
    obtain ⟨b, p, hp, e⟩ := HasProjections.proj_exists x.fiber (live (J := Grothendieck s) f)
    let t := strictTransport s f.base
    obtain ⟨g, hg, eg⟩ := factor_active (t.proj hp) f.fiber (by
      ext u
      obtain ⟨k, rfl⟩ := (Equiv.cast (t.slots x.fiber)).surjective u
      refine Iff.trans ?_ (t.live_eq p k).symm
      rw [e]
      rfl)
    refine ⟨_, (fiberInclusion s _).map p, ⟨f.base, g⟩, Proj.mk p hp, fun k => hg _, ?_⟩
    apply ext (id_comp _)
    rw [fiberInclusion_pre]
    exact congrArg (fun v => eqToHom _ ≫ v) eg

theorem strictOnSlots_fiberInclusion (s : IndexedCat B) [s.StrictTransport] (i : I) :
    StrictOnSlots (fiberInclusion s i) where
  slots _ := rfl
  slotMaps p k := by
    refine (slotMap_fiberInclusion s p k).trans ?_
    exact (congrFun Option.map_id _).symm
  proj h := Proj.mk _ h

end Grothendieck

namespace IndexedCat.Change
open Grothendieck

variable {C : J → Type t'} [∀ j, Category.{w'} (C j)] [∀ j, HasProjections (C j)]
  {s : IndexedCat B} {t : IndexedCat C} {F : I ⥤ J} (c : s.Change t F)
  [s.StrictTransport] [t.StrictTransport]

omit [∀ i, HasProjections (B i)] [∀ j, HasProjections (C j)] [s.StrictTransport]
  [t.StrictTransport] in
theorem map_fiber {i : I} {a b : B i} (p : a ⟶ b) :
    c.totalMap.map ((fiberInclusion s i).map p) =
      (fiberInclusion t _).map ((c.fiberMap i).map p) :=
  Grothendieck.ext (F.map_id _) (by simp [eqToHom_map])

theorem strictOnSlots (h : ∀ i, StrictOnSlots (c.fiberMap i)) : StrictOnSlots c.totalMap where
  slots x := (h _).slots x.fiber
  proj := by
    rintro _ _ _ ⟨p, hp⟩
    rw [map_fiber]
    exact Proj.mk _ ((h _).proj hp)
  slotMaps {x y} f k := by
    change slotMap (c.totalMap.map f).fiber (cast _ (cast _ k)) = (slotMap f.fiber (cast _ k)).map _
    simp only [castSrc_eq, slotMap_comp, slotMap_eqToHom, cast_cast, Option.bind_some]
    have := (h _).slotMaps f.fiber (cast ((strictTransport s f.base).slots _) k)
    rwa [cast_cast] at this

end IndexedCat.Change

end

end OAI.CategoryTheory.DG
