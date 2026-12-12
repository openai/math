import OAI.CategoryTheory.DG.CyclicBarStrings
import OAI.CategoryTheory.DG.DerivedDiagrams
import OAI.CategoryTheory.DG.MonoidalProduct

/-!
A split diagram acts on active arrows and decomposes along complementary projections. The Segal
condition requires these decompositions to be weak equivalences.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open MonoidalCategory

/-- An oplax diagram on J, values in C. -/
structure SplitDiagram (J : Type u) [Category.{v} J] [HasProjections J]
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] where
  obj (x : J) : C
  map {x y : J} {f : x ⟶ y} (hf : Active f) : obj x ⟶ obj y
  map_id (x : J) : map (Active.id x) = 𝟙 _
  map_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g) :
    map (hf.comp hg) = map hf ≫ map hg
  unit {x : J} (hx : IsEmpty (Slot x)) : obj x ≅ 𝟙_ C
  unit_natural {x y : J} {f : x ⟶ y} (hf : Active f) (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y)) :
    map hf ≫ (unit hy).hom = (unit hx).hom
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    obj x ⟶ obj a ⊗ obj b
  natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) :
    map hf ≫ split cy = split cx ≫ (map hl ⊗ₘ map hr)
  flip {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    split c.flip = split c ≫ (β_ _ _).hom
  cons {x e : J} {p : x ⟶ e} {q : x ⟶ x} (c : Cuts p q) (eq : q = 𝟙 x) (he : IsEmpty (Slot e)) :
    split c ≫ (unit he).hom ▷ obj x = (λ_ _).inv
  coassoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
      (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) :
    split f ≫ split d ▷ obj c ≫ (α_ _ _ _).hom =
      split g ≫ obj a ◁ split e

attribute [reassoc] SplitDiagram.map_comp SplitDiagram.unit_natural SplitDiagram.natural
  SplitDiagram.flip SplitDiagram.cons SplitDiagram.coassoc
attribute [simp] SplitDiagram.map_id SplitDiagram.map_comp

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

namespace SplitDiagram

variable (F G : SplitDiagram J C)

/-- Use ordinary diagram constructions through this. -/
@[simps]
def activeCat : ActiveCat J ⥤ C where
  obj x := F.obj x.underlying
  map f := F.map f.active
  map_id _ := F.map_id _
  map_comp _ _ := F.map_comp _ _

@[ext]
structure Hom where
  app (x : J) : F.obj x ⟶ G.obj x
  natural {x y : J} {f : x ⟶ y} (hf : Active f) :
    F.map hf ≫ app y = app x ≫ G.map hf
  unit {e : J} (he : IsEmpty (Slot e)) :
    app e ≫ (G.unit he).hom = (F.unit he).hom
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    app x ≫ G.split c = F.split c ≫ (app a ⊗ₘ app b)

attribute [reassoc] Hom.natural Hom.unit Hom.split

@[simps]
instance : Category.{max u v'} (SplitDiagram J C) where
  Hom := Hom
  id X := {
    app := fun _ => 𝟙 _
    natural := by simp
    unit := by simp
    split := by simp
  }
  comp f g := {
    app := fun x => f.app x ≫ g.app x
    natural := by intros; rw [f.natural_assoc, g.natural, assoc]
    unit := by intros; rw [assoc, g.unit, f.unit]
    split := by intros; rw [assoc, g.split, f.split_assoc, tensorHom_comp_tensorHom]
  }

@[simps]
def forget (J : Type u) [Category.{v} J] [HasProjections J]
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :
    SplitDiagram J C ⥤ ActiveCat J ⥤ C where
  obj := activeCat
  map f := {
    app := fun x => f.app x.underlying
    naturality := fun _ _ _ => f.natural _
  }

instance [Relative C] : Relative (SplitDiagram J C) :=
  Relative.detect fun x : J =>
    { obj := fun F => F.obj x, map := fun f => f.app x }

def Segal [Relative C] : Prop :=
  ∀ ⦃x a b : J⦄ {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q), WeakEq (F.split c)

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.SplitDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

universe v w t u r s

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type r} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type s} [Category.{t} D] [MonoidalCategory D] [SymmetricCategory D]

def zip (X : SplitDiagram J C) (Y : SplitDiagram J D) : SplitDiagram J (C × D) where
  obj x := (X.obj x, Y.obj x)
  map hf := ⟨X.map hf, Y.map hf⟩
  split c := ⟨X.split c, Y.split c⟩
  unit he := (X.unit he).prod (Y.unit he)
  map_id x := Prod.hom_ext (X.map_id x) (Y.map_id x)
  map_comp hf hg := Prod.hom_ext (X.map_comp hf hg) (Y.map_comp hf hg)
  unit_natural hf hx hy := Prod.hom_ext (X.unit_natural hf hx hy) (Y.unit_natural hf hx hy)
  natural c d f l r p q := Prod.hom_ext (X.natural c d f l r p q) (Y.natural c d f l r p q)
  flip c := Prod.hom_ext (X.flip c) (Y.flip c)
  cons c eq he := Prod.hom_ext (X.cons c eq he) (Y.cons c eq he)
  coassoc d e f g p q r := Prod.hom_ext (X.coassoc d e f g p q r) (Y.coassoc d e f g p q r)

variable {X X' : SplitDiagram J C} {Y Y' : SplitDiagram J D}

def Hom.zip (f : X ⟶ X') (g : Y ⟶ Y') : X.zip Y ⟶ X'.zip Y' where
  app x := ⟨f.app x, g.app x⟩
  natural ha := Prod.hom_ext (f.natural ha) (g.natural ha)
  unit he := Prod.hom_ext (f.unit he) (g.unit he)
  split c := Prod.hom_ext (f.split c) (g.split c)

variable (J C D) in
def zipping : SplitDiagram J C × SplitDiagram J D ⥤ SplitDiagram J (C × D) where
  obj X := zip X.1 X.2
  map f := Hom.zip f.1 f.2
  map_id _ := rfl
  map_comp _ _ := rfl

variable {S T : SplitDiagram J (C × D)}

def fst (S : SplitDiagram J (C × D)) : SplitDiagram J C where
  obj x := (S.obj x).1
  map hf := (S.map hf).1
  split c := (S.split c).1
  unit he := (CategoryTheory.Prod.fst C D).mapIso (S.unit he)
  map_id x := congrArg (fun a => a.1) (S.map_id x)
  map_comp hf hg := congrArg (fun a => a.1) (S.map_comp hf hg)
  unit_natural hf hx hy := congrArg (fun a => a.1) (S.unit_natural hf hx hy)
  natural c d f l r p q := congrArg (fun a => a.1) (S.natural c d f l r p q)
  flip c := congrArg (fun a => a.1) (S.flip c)
  cons c eq he := congrArg (fun a => a.1) (S.cons c eq he)
  coassoc d e f g p q r := congrArg (fun a => a.1) (S.coassoc d e f g p q r)

def Hom.fst (f : S ⟶ T) : S.fst ⟶ T.fst where
  app x := (f.app x).1
  natural ha := congrArg (fun a => a.1) (f.natural ha)
  unit he := congrArg (fun a => a.1) (f.unit he)
  split c := congrArg (fun a => a.1) (f.split c)

def snd (S : SplitDiagram J (C × D)) : SplitDiagram J D where
  obj x := (S.obj x).2
  map hf := (S.map hf).2
  split c := (S.split c).2
  unit he := (CategoryTheory.Prod.snd C D).mapIso (S.unit he)
  map_id x := congrArg (fun a => a.2) (S.map_id x)
  map_comp hf hg := congrArg (fun a => a.2) (S.map_comp hf hg)
  unit_natural hf hx hy := congrArg (fun a => a.2) (S.unit_natural hf hx hy)
  natural c d f l r p q := congrArg (fun a => a.2) (S.natural c d f l r p q)
  flip c := congrArg (fun a => a.2) (S.flip c)
  cons c eq he := congrArg (fun a => a.2) (S.cons c eq he)
  coassoc d e f g p q r := congrArg (fun a => a.2) (S.coassoc d e f g p q r)

def Hom.snd (f : S ⟶ T) : S.snd ⟶ T.snd where
  app x := (f.app x).2
  natural ha := congrArg (fun a => a.2) (f.natural ha)
  unit he := congrArg (fun a => a.2) (f.unit he)
  split c := congrArg (fun a => a.2) (f.split c)

end

end OAI.CategoryTheory.DG.SplitDiagram

/-! ## Cyclic bar -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

section
set_option backward.isDefEq.respectTransparency false

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {C : Type u} [Category.{v} C] [Relative C]

/-- For a cocone internal to a diagram. -/
@[simps]
def whiskerPoint {I : Type u'} {J : Type u''} [Category.{v'} I] [Category.{v''} J]
    {u : I ⥤ J} {j : J} (a : u ⟶ (const I).obj j) (X : J ⥤ C) :
    u ⋙ X ⟶ (const I).obj (X.obj j) where
  app i := X.map (a.app i)
  naturality _ _ f := by
    erw [CategoryTheory.Functor.comp_map, const_obj_map, comp_id,
      ← X.map_comp, a.naturality, const_obj_map, comp_id]

@[reassoc]
theorem whiskerPoint_natural {u : I ⥤ J} {j : J} (a : u ⟶ (const I).obj j)
    {X Y : J ⥤ C} (f : DerivedHom X Y) :
    res u f ≫ ho (whiskerPoint a Y) =
      ho (whiskerPoint a X) ≫ hoConst I (hoEval j f) :=
  HoAction.natural (res u) ((hoEval j).trans (hoConst I))
    (fun X => ho (whiskerPoint a X)) (by
      intro _ _ f
      simp only [HoAction.trans_apply, res_ho, hoEval_ho, hoConst_ho, ← ho_comp]
      congr 1
      ext i
      exact (f.naturality (a.app i)).symm) f

/-- Split cone lemma for strict cones. -/
theorem isCocone_split {X : I ⥤ C} {z : C}
    (t : X ⟶ (const I).obj z)
    (i : I) (s : z ⟶ X.obj i) (hs : s ≫ t.app i = 𝟙 z)
    (p : I ⥤ I) (a : p ⟶ 𝟭 I) (b : p ⟶ (const I).obj i)
    (r : X ⟶ p ⋙ X)
    (ha : ∀ j, r.app j ≫ X.map (a.app j) = 𝟙 _)
    (hb : ∀ j, r.app j ≫ X.map (b.app j) = t.app j ≫ s) :
    IsHocolim (ho t) where
  exists_desc := by
    intro w f
    refine ⟨ho s ≫ hoEval i f, ?_⟩
    have e₁ : r ≫ whiskerRight a X = 𝟙 X := by ext; exact ha _
    have e₂ : r ≫ whiskerPoint b X = t ≫ (const I).map s := by ext; exact hb _
    have hb0 : ho (whiskerPoint b ((const I).obj w)) = 𝟙 _ := ho_id _
    have ha0 : ho (whiskerRight a ((const I).obj w)) = 𝟙 _ := ho_id _
    rw [HoAction.comp, hoConst_ho, ← assoc, ← ho_comp, ← e₂, ho_comp, assoc,
      ← whiskerPoint_natural, hb0, comp_id]
    have e := res_natural a f
    rw [ha0, comp_id, res_id] at e
    rw [e, ← assoc, ← ho_comp, e₁, ho_id, id_comp]
  ext := by
    intro w f g h
    have e := congrArg (fun l => ho s ≫ hoEval i l) h
    simp only [HoAction.comp, hoEval_ho, hoEval_hoConst, ← assoc, ← ho_comp, hs,
      ho_id, id_comp] at e
    exact e

end

namespace VertexString
variable {V : Type u} (p : V)

def atColor {l : VertexString V} (i : l.Pos) (h : l.color i = p) :
    l ⟶ one p := ⟨fun _ => i, monotone_const, fun _ => h⟩

variable {p} {l m : VertexString V}

def consMap (p : V) (f : l ⟶ m) : l.cons p ⟶ m.cons p where
  atPos := Fin.cases 0 (fun i => (f i).succ)
  mono := by
    intro i j h
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        exact Fin.succ_le_succ_iff.mpr (f.mono (Fin.succ_le_succ_iff.mp h))
  preservesColor i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact f.preservesColor i

variable (p)

/-- Prepend a vertex. -/
@[simps]
def prepend : VertexString V ⥤ VertexString V where
  obj := cons p
  map := consMap p
  map_id _ := hom_ext (by intro i; cases i using Fin.cases <;> rfl)
  map_comp _ _ := hom_ext (by intro i; cases i using Fin.cases <;> rfl)

/-- Drop the first vertex. -/
def drop : prepend p ⟶ 𝟭 _ where
  app _ := ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h, fun _ => rfl⟩
  naturality _ _ _ := rfl

/-- Keep only the first vertex. -/
def first : prepend p ⟶ (const _).obj (one p) where
  app _ := atColor p 0 rfl
  naturality _ _ _ := rfl

private def dupMap (l : VertexString V) : cons p l ⟶ cons p (cons p l) where
  atPos := Fin.cases 0 id
  mono := by
    intro i j h
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j => exact Fin.succ_le_succ_iff.mp h
  preservesColor i := by cases i using Fin.cases <;> rfl

def duplicate : prepend p ⟶ prepend p ⋙ prepend p where
  app := dupMap p
  naturality _ _ _ := hom_ext (by intro i; cases i using Fin.cases <;> rfl)

def double : one p ⟶ cons p (one p) :=
  ⟨fun _ => 0, monotone_const, fun i => by cases i using Fin.cases <;> rfl⟩

end VertexString
namespace VertexString

variable {V : Type} (p : V) {C : Type u} [Category.{v} C] [Relative C]

def firstCocone (X : VertexString V ⥤ C) :
    prepend p ⋙ X ⟶ (const _).obj (X.obj (one p)) :=
  whiskerPoint (first p) X

theorem isCocone_first (X : VertexString V ⥤ C) :
    IsHocolim (ho (firstCocone p X)) := by
  refine isCocone_split _ (one p) (X.map (double p)) ?_ (prepend p)
    (drop p) (first p) (whiskerRight (duplicate p) X) ?_ ?_
  · have h : double p ≫ (first p).app (one p) = 𝟙 (one p) :=
      hom_ext (fun _ => (Subsingleton.elim (α := Fin 1)) _ _)
    exact (X.map_comp _ _).symm.trans ((congrArg X.map h).trans (X.map_id _))
  · intro j
    have h : (duplicate p).app j ≫ (prepend p).map ((drop p).app j) =
        𝟙 ((prepend p).obj j) :=
      hom_ext (by intro i; cases i using Fin.cases <;> rfl)
    exact (X.map_comp _ _).symm.trans ((congrArg X.map h).trans (X.map_id _))
  · intro j
    have h : (duplicate p).app j ≫ (prepend p).map ((first p).app j) =
        (first p).app j ≫ double p :=
      hom_ext (by intro i; cases i using Fin.cases <;> rfl)
    exact (X.map_comp _ _).symm.trans ((congrArg X.map h).trans (X.map_comp _ _))

end VertexString

namespace VertexString

variable {V : Type u} {k : ℕ}

def dropHead (v : Fin (k+2) → V) :
    (mk (k+1) v) ⟶ mk k (fun i => v i.succ) :=
  (mk (k+1) v).select Fin.succ fun _ _ h => Fin.succ_le_succ_iff.mpr h

def dropLast (v : Fin (k+2) → V) :
    (mk (k+1) v) ⟶ mk k (fun i => v i.castSucc) :=
  (mk (k+1) v).select Fin.castSucc fun _ _ h => h

variable {l m : VertexString V}

@[elab_as_elim]
theorem generate {motive : (l m : VertexString V) → (l ⟶ m) → Prop}
    (inside : ∀ (l : VertexString V) {k} (r : Fin (k+1) → l.Pos) (hr),
        r 0 = 0 → r (Fin.last k) = l.top → motive _ _ (l.select r hr))
    (head : ∀ {k} (v : Fin (k+2) → V), motive _ _ (dropHead v))
    (tail : ∀ {k} (v : Fin (k+2) → V), motive _ _ (dropLast v))
    (comp : ∀ {l m n : VertexString V} (f : l ⟶ m) (g : m ⟶ n),
        motive _ _ f → motive _ _ g → motive _ _ (f ≫ g))
    (f : l ⟶ m) : motive l m f := by
  have mid {k} (r : Fin (k+1) → l.Pos) (hr) (h : r 0 = 0) :
      motive _ _ (l.select r hr) := by
    let t : Fin (k+2) → l.Pos := Fin.lastCases l.top r
    have ht : Monotone t := by
      intro i j hij
      cases j using Fin.lastCases with
      | last => simpa [t, top] using Fin.le_last (t i)
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact (j.castSucc_lt_last.not_ge hij).elim
        | cast i => simpa [t] using hr (show i ≤ j from hij)
    have ht0 : t 0 = 0 := by
      change t (Fin.castSucc 0) = 0
      simpa only [t, Fin.lastCases_castSucc] using h
    have a : t (Fin.last _) = l.top := Fin.lastCases_last ..
    have e : ∀ r' : Fin (k+1) → l.Pos, ∀ hr',
        r' = (fun i => t i.castSucc) → motive _ _ (l.select r' hr') := by
      intro r' hr' e
      subst r'
      exact comp (l.select t ht) _ (inside _ _ ht ht0 a)
        (tail (fun i => l.color (t i)))
    exact e r hr (by simp [t])
  induction f using selection with
  | select r hr =>
    rename_i k
    let t : Fin (k+2) → l.Pos := Fin.cases 0 r
    have ht : Monotone t := by
      intro i j hij
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j => exact hr (Fin.succ_le_succ_iff.mp hij)
    exact comp (l.select t ht) _ (mid t ht rfl) (head (fun i => l.color (t i)))

end VertexString

namespace SplitDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section
variable {J : Type u'} [Category.{v'} J] [HasProjections J]
  {x y z : J} (F : SplitDiagram J C)

/-- Applying a `SplitDiagram` to envelope arrows. -/
def act (f : ActiveCat.mk x ⟶ ActiveCat.mk y) : F.obj x ⟶ F.obj y := F.map f.active

@[simp] theorem act_id : F.act (𝟙 (ActiveCat.mk x)) = 𝟙 _ := F.map_id _

@[simp, reassoc]
theorem act_comp (f : ActiveCat.mk x ⟶ ActiveCat.mk y) (g : ActiveCat.mk y ⟶ ActiveCat.mk z) :
    F.act (f ≫ g) = F.act f ≫ F.act g :=
  F.map_comp f.active g.active

@[reassoc]
theorem Hom.act_natural {F G : SplitDiagram J C} (τ : F ⟶ G) (f : ActiveCat.mk x ⟶ ActiveCat.mk y) :
    F.act f ≫ τ.app y = τ.app x ≫ G.act f :=
  τ.natural _

end

variable {s : Seam.{u'}} (F : SplitDiagram (TermContext s.Color) C)

open Seam.Color

/-- Cyclic bar diagram. -/
@[simps]
def barDiagram : VertexString s.Node ⥤ C where
  obj l := F.obj l.barContext
  map f := F.act (VertexString.barMap f)
  map_id l := (VertexString.cyclicBar s ⋙ F.activeCat).map_id l
  map_comp f g := (VertexString.cyclicBar s ⋙ F.activeCat).map_comp f g

/-- Closing cocone. -/
def joinCone (h : s.Closed) :
    F.barDiagram ⟶ (const _).obj (F.obj ctx⟦join h⟧) :=
  whiskerPoint (VertexString.augmentation s h) F.activeCat

/-- Vertex leg of any cocone. -/
def leg {F : SplitDiagram (TermContext s.Color) C} {z : C}
    (t : F.barDiagram ⟶ (const _).obj z) (p : s.Node) :
    F.obj ctx⟦bimodule p p⟧ ⟶ z :=
  t.app (VertexString.one p)

@[simp] theorem leg_joinCone (h : s.Closed) (p : s.Node) :
    leg (F.joinCone h) p = F.act (Seam.close p h) :=
  congrArg F.act (VertexString.cycle_one p h)

/-- Balance for span. -/
@[reassoc]
theorem balance {z : C} (t : F.barDiagram ⟶ (const _).obj z) (p q : s.Node) :
    F.act (Seam.left p q p) ≫ leg t p =
    F.act (Seam.right q p q) ≫ leg t q := by
  rw [← VertexString.barMap_left, ← VertexString.barMap_right]
  exact (t.naturality ((tune⟦p, q⟧).vertex 0)).trans
    (t.naturality ((tune⟦p, q⟧).vertex (Fin.last 1))).symm

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

variable {C : Type u}

structure ContextPartition (x y z : TermContext C) where
  leftIndex : y.Pos → x.Pos
  rightIndex : z.Pos → x.Pos
  left_mono : StrictMono leftIndex
  right_mono : StrictMono rightIndex
  left_color : ∀ i, x.color (leftIndex i) = y.color i
  right_color : ∀ i, x.color (rightIndex i) = z.color i
  parts : Set.range rightIndex = (Set.range leftIndex)ᶜ

namespace ContextPartition

variable {x y z : TermContext C} (c : ContextPartition x y z)

def swap : ContextPartition x z y :=
  ⟨c.rightIndex, c.leftIndex, c.right_mono, c.left_mono, c.right_color,
      c.left_color, by rw [c.parts, compl_compl]⟩

local instance (x : TermContext C) (a : C) : NeZero (x.cons a).len :=
  ⟨Nat.succ_ne_zero _⟩

local instance : IsEmpty (TermContext.nil (C := C)).Pos :=
  ⟨fun i => Fin.elim0 i⟩

def rightEmpty (x : TermContext C) : ContextPartition x x ctx⟦⟧ :=
  ⟨id, Fin.elim0, strictMono_id, fun {i} => Fin.elim0 i, fun _ => rfl, fun i => Fin.elim0 i,
    by
      rw [Set.range_id, Set.compl_univ]
      exact Set.range_eq_empty _⟩

def leftEmpty (x : TermContext C) : ContextPartition x ctx⟦⟧ x :=
  (rightEmpty x).swap

def consLeft (a : C) (c : ContextPartition x y z) :
    ContextPartition (x.cons a) (y.cons a) z where
  leftIndex := Fin.cases 0 (fun i => (c.leftIndex i).succ)
  rightIndex i := (c.rightIndex i).succ
  left_mono := by
    intro i j h
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ h).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact Fin.succ_pos _
      | succ i =>
        exact Fin.succ_lt_succ_iff.mpr (c.left_mono (Fin.succ_lt_succ_iff.mp h))
  right_mono := fun _ _ h => Fin.succ_lt_succ_iff.mpr (c.right_mono h)
  left_color := Fin.cases rfl (fun i => c.left_color i)
  right_color := c.right_color
  parts := by
    ext i
    cases i using Fin.cases with
    | zero =>
      exact ⟨by rintro ⟨i,h⟩; exact ((Fin.succ_ne_zero _) h).elim,
        fun h => (h ⟨0, rfl⟩).elim⟩
    | succ i =>
      let f : (y.cons a).Pos → (x.cons a).Pos := Fin.cases 0 (fun j => (c.leftIndex j).succ)
      have e₁ : i.succ ∈ Set.range f ↔ i ∈ Set.range c.leftIndex :=
        ⟨by
          rintro ⟨j, h⟩
          cases j using Fin.cases with
          | zero => exact (Fin.succ_ne_zero _ h.symm).elim
          | succ j => exact ⟨j,Fin.succ_inj.mp h⟩,
        by rintro ⟨j,rfl⟩; exact ⟨j.succ,rfl⟩⟩
      rw [Set.mem_compl_iff, e₁, ← Set.mem_compl_iff, ← c.parts]
      exact exists_congr fun _ => Fin.succ_inj

def consRight (a : C) (c : ContextPartition x y z) :
    ContextPartition (x.cons a) y (z.cons a) :=
  (consLeft a c.swap).swap

def first (a : C) (x : TermContext C) : ContextPartition (x.cons a) ctx⟦a⟧ x :=
  consLeft a (leftEmpty x)

def second (a b : C) (x : TermContext C) :
    ContextPartition ((x.cons b).cons a) ctx⟦b⟧ (x.cons a) :=
  consRight a (first b x)

variable [SubstitutionSystem.{v} C]

def fst : x ⟶ y := x.select y c.leftIndex c.left_mono.injective c.left_color

def snd : x ⟶ z := x.select z c.rightIndex c.right_mono.injective c.right_color

theorem cuts : Cuts c.fst c.snd :=
  ⟨TermContext.projects_select _ c.left_mono _, TermContext.projects_select _ c.right_mono _, by
    rw [fst, snd, TermContext.select_live, TermContext.select_live, c.parts]⟩

end ContextPartition

namespace SplitDiagram

open MonoidalCategory

variable [SubstitutionSystem.{v} C] {x y z : TermContext C}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]

abbrev splitPartition (F : SplitDiagram (TermContext C) D) (c : ContextPartition x y z) :
    F.obj x ⟶ F.obj y ⊗ F.obj z :=
  F.split c.cuts

end SplitDiagram

end

end OAI.CategoryTheory.DG
