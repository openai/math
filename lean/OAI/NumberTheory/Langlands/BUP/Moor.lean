module

public import OAI.NumberTheory.Langlands.BUP.Issue

/-! Representatives for assembly of sparse diagrams.
Work with chosen representatives for objects (`Moor`) and arrows
(`Moor.Haul`). A path equation among hauled arrows follows as soon as
it holds on their evaluations almost everywhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory DG Filter

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}}
  [∀ i, Stable (C i)] (K : BUP U C)

/-- A sparse representative of an object, with framing isomorphisms. -/
structure Moor (p : I → Prop) (x : ∀ i, p i → (C i).Obj) (X : K.cat.Obj) where
  large : ∀ᶠ i in U.f, p i
  keel : K.pre.Obj
  wet i a : (K.eval i).h.obj keel ≅ x i a
  dry : K.q.h.obj keel ≅ X

/-- Respect eventual equations of coordinates. -/
def Afloat : Prop := K.Valid ∧ K.Thin

namespace Moor

variable {K} {p q s : I → Prop}
  {x : ∀ i, p i → (C i).Obj} {y : ∀ i, q i → (C i).Obj}
  {z : ∀ i, s i → (C i).Obj}
  {X Y Z : K.cat.Obj}
  (m : K.Moor p x X) (n : K.Moor q y Y) (o : K.Moor s z Z)

/-- Arrow with chosen representative. -/
structure Haul (f : X ⟶ Y) where
  rod : m.keel ⟶ n.keel
  eq : K.q.h.map rod ≫ n.dry.hom = m.dry.hom ≫ f

attribute [reassoc] Haul.eq

def straight : m.Haul m (𝟙 _) where
  rod := 𝟙 _
  eq := by simp

namespace Haul

variable {m n o} {f : X ⟶ Y} {g : Y ⟶ Z} (r : m.Haul n f) (t : n.Haul o g)

/-- Evaluation at a coordinate. -/
def sees i a b : x i a ⟶ y i b :=
  (m.wet i a).inv ≫ (K.eval i).h.map r.rod ≫ (n.wet i b).hom

@[reassoc] theorem sq (i a b) :
    (K.eval i).h.map r.rod ≫ (n.wet i b).hom =
      (m.wet i a).hom ≫ r.sees i a b := by
  simp [sees]

@[simp] theorem sees_straight (i a) :
    m.straight.sees i a a = 𝟙 _ := by simp [sees, straight]

def seq : m.Haul o (f ≫ g) where
  rod := r.rod ≫ t.rod
  eq := by rw [Functor.map_comp, Category.assoc, t.eq, r.eq_assoc]

theorem sees_seq (i a b c) :
    (r.seq t).sees i a c = r.sees i a b ≫ t.sees i b c := by simp [sees, seq]

theorem detect {h} (u : m.Haul n h) (k : K.Afloat)
    (e : ∀ᶠ i in U.f, ∀ a b, r.sees i a b = u.sees i a b) :
    f = h := by
  rw [← cancel_epi m.dry.hom, ← r.eq, ← u.eq]
  congr 1
  apply (k.1.evExact k.2).map_eq
  filter_upwards [m.large, n.large, e] with i a b E
  rw [← cancel_mono (n.wet i b).hom, r.sq i a, E, ← u.sq]

theorem detect_sq {s' : I → Prop} {z' : ∀ i, s' i → (C i).Obj} {Z'}
    {o' : K.Moor s' z' Z'}
    {f' : X ⟶ Z'} {g' : Z' ⟶ Z}
    (r' : m.Haul o' f') (t' : o'.Haul o g') (k : K.Afloat)
    (e : ∀ᶠ i in U.f, ∀ a b c d,
      r.sees i a b ≫ t.sees i b c =
      r'.sees i a d ≫ t'.sees i d c) :
    f ≫ g = f' ≫ g' := by
  apply (r.seq t).detect (r'.seq t') k
  filter_upwards [n.large, o'.large, e] with i b d E a c
  rw [sees_seq r t i a b, E a b c d, ← sees_seq]

theorem detect_iso (k : K.Afloat)
    (e : ∀ᶠ i in U.f, ∀ a b, IsIso (r.sees i a b)) :
    IsIso f := by
  have : IsIso (K.q.h.map r.rod) := by
    apply (k.1.evExact k.2).map_isIso
    filter_upwards [m.large,n.large,e] with i a b E
    have := E a b
    rw [← Category.comp_id ((K.eval i).h.map r.rod), ← (n.wet i b).hom_inv_id,
      r.sq_assoc i a]
    infer_instance
  rw [← Category.id_comp f, ← m.dry.inv_hom_id, Category.assoc, ← r.eq]
  infer_instance

end Haul

theorem haul {d : I → Prop}
    (v : ∀ i, d i → ∀ a b, x i a ⟶ y i b) :
    ∃ (f : X ⟶ Y) (r : m.Haul n f), ∀ i h a b, r.sees i a b = v i h a b := by
  classical
  let rod : m.keel ⟶ n.keel := K.hom fun i =>
    if h : d i ∧ p i ∧ q i then
      (m.wet i h.2.1).hom ≫ v i h.1 _ _ ≫ (n.wet i h.2.2).inv
    else 0
  refine ⟨m.dry.inv ≫ K.q.h.map rod ≫ n.dry.hom, ⟨rod,by simp⟩, ?_⟩
  intro i h a b
  have D : d i ∧ p i ∧ q i := ⟨h,a,b⟩
  simp [Haul.sees, rod, dite_eq_left D]
  change (m.wet i a).inv ≫
    ((m.wet i a).hom ≫ v i h a b ≫ (n.wet i b).inv) ≫ (n.wet i b).hom = _
  simp

theorem iso (k : K.Afloat) {d : I → Prop} (l : ∀ᶠ i in U.f, d i)
    (v : ∀ i, d i → ∀ a b, x i a ≅ y i b) :
    ∃ (f : X ≅ Y) (r : m.Haul n f.hom), ∀ i h a b, r.sees i a b = (v i h a b).hom := by
  obtain ⟨g,r,e⟩ := m.haul n (fun i h a b => (v i h a b).hom)
  have : IsIso g := by
    apply r.detect_iso k
    filter_upwards [l] with i h a b
    rw [e i h]
    infer_instance
  exact ⟨asIso g,r,e⟩

end Moor

variable {D : I → DGCat.{0}} [∀ i, Stable (D i)] (L : BUP U D)

/-- Ordinary functor synchronized on bulk categories. -/
structure Ferry (F : ∀ i, (C i).Obj ⥤ (D i).Obj)
    (G : K.cat.Obj ⥤ L.cat.Obj) where
  path : K.pre.Obj ⥤ L.pre.Obj
  wet (i) : path ⋙ (L.eval i).h ≅ (K.eval i).h ⋙ F i
  dry : path ⋙ L.q.h ≅ K.q.h ⋙ G

namespace Ferry

variable {K L}
  {F F' : ∀ i, (C i).Obj ⥤ (D i).Obj} {G G' : K.cat.Obj ⥤ L.cat.Obj}
  (a : K.Ferry L F G) (b : K.Ferry L F' G')

/-- A synchronized natural transformation. -/
structure Move (σ : ∀ i, F i ⟶ F' i) (τ : G ⟶ G') where
  path : a.path ⟶ b.path
  wet i z : (L.eval i).h.map (path.app z) ≫ (b.wet i).hom.app z =
    (a.wet i).hom.app z ≫ (σ i).app _
  dry z : L.q.h.map (path.app z) ≫ b.dry.hom.app z =
    a.dry.hom.app z ≫ τ.app _

variable {p q : I → Prop}
  {x : ∀ i, p i → (C i).Obj} {y : ∀ i, q i → (C i).Obj}
  {X Y : K.cat.Obj}
  (m : K.Moor p x X)

def sail : L.Moor p (fun i h => (F i).obj (x i h)) (G.obj X) where
  large := m.large
  keel := a.path.obj m.keel
  wet i h := (a.wet i).app _ ≪≫ (F i).mapIso (m.wet i h)
  dry := a.dry.app _ ≪≫ G.mapIso m.dry

variable {m} {n : K.Moor q y Y} {f : X ⟶ Y} (r : m.Haul n f)

theorem turn {A B C D : Type} [Category.{0} A] [Category.{0} B]
    [Category.{0} C] [Category.{0} D]
    {H : A ⥤ C} {F : A ⥤ B} {K : B ⥤ D} {G : C ⥤ D}
    (i : F ⋙ K ≅ H ⋙ G)
    {x y : A} {r : x ⟶ y}
    {X Y : C} {f : X ⟶ Y} {u : H.obj x ≅ X} {v : H.obj y ≅ Y}
    (e : H.map r ≫ v.hom = u.hom ≫ f) :
    K.map (F.map r) ≫ (i.app y ≪≫ G.mapIso v).hom =
      (i.app x ≪≫ G.mapIso u).hom ≫ G.map f := by
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  erw [← Functor.comp_map, i.hom.naturality_assoc, Category.assoc,
    Functor.comp_map, ← G.map_comp, ← G.map_comp, e]

def carry : (a.sail m).Haul (a.sail n) (G.map f) where
  rod := a.path.map r.rod
  eq := turn a.dry r.eq

@[simp] theorem sees_carry (i h k) :
    (a.carry r).sees i h k = (F i).map (r.sees i h k) := by
  rw [← cancel_epi ((a.sail m).wet i h).hom, ← Moor.Haul.sq]
  exact turn (a.wet i) (r.sq i h k)

variable {a b} {σ : ∀ i, F i ⟶ F' i} {τ : G ⟶ G'}
  (M : a.Move b σ τ) (m)

theorem tilt {C D : Type} [Category.{0} C] [Category.{0} D]
    {F G : C ⥤ D} {s : F ⟶ G} {x y : C} (u : x ≅ y)
    {A B : D} {f : A ⟶ B} {i : A ≅ F.obj x} {j : B ≅ G.obj x}
    (e : f ≫ j.hom = i.hom ≫ s.app x) :
    f ≫ (j ≪≫ G.mapIso u).hom = (i ≪≫ F.mapIso u).hom ≫ s.app y := by
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, e, Category.assoc, ← s.naturality, Category.assoc]

def Move.cargo : (a.sail m).Haul (b.sail m) (τ.app X) where
  rod := M.path.app m.keel
  eq := tilt m.dry (M.dry _)

@[simp] theorem Move.sees_cargo (i h) :
    (M.cargo m).sees i h h = (σ i).app (x i h) := by
  rw [← cancel_epi ((a.sail m).wet i h).hom, ← Moor.Haul.sq]
  exact tilt (m.wet i h) (M.wet i _)

end Ferry
end OAI.NumberTheory.Langlands.BUP
