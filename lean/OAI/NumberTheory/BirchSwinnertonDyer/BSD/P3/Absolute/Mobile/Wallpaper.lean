module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Mobile

/-!
# Collecting over tiles

One sector term on each face for each tuple, depending only on the
coordinates in that face (with coherent isomorphisms, rather than
actual equalities). We can collect over any set of tuples: projections
presenting the compatible families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Absolute
open SharedCat

namespace Mobile
universe v u
variable {C : Type u} [Category.{v} C]
variable {J K R : Finset ℝ}

variable {T : Type} {s r : Faces J} {a b c : ℝ → T}

def Same (s : Faces J) (a b : ℝ → T) : Prop :=
  ∀ i ∈ s.val, a i = b i

namespace Same

@[refl] lemma refl : Same s a a := fun _ _ => rfl

@[symm] lemma symm (h : Same s a b) : Same s b a := fun i hi => (h i hi).symm

lemma trans (h : Same s a b) (k : Same s b c) : Same s a c :=
  fun i hi => (h i hi).trans (k i hi)

lemma drop (h : Same r a b) (u : s ≤ r) : Same s a b :=
  fun i hi => h i (u hi)

lemma post (h : Same s a b) {U : Type} (f : T → U) :
    Same s (fun i => f (a i)) (fun i => f (b i)) :=
  fun i hi => congrArg f (h i hi)

end Same

structure Wallpaper (J : Finset ℝ) (T : Type) (A : C) where
  obj (s : Faces J) (a : ℝ → T) : C
  act {s r : Faces J} {a b : ℝ → T} (u : s ≤ r) (h : Same s a b) : obj s a ⟶ obj r b
  self (s : Faces J) (a : ℝ → T) : act (le_refl s) (Same.refl (a := a)) = 𝟙 _
  two {s r p : Faces J} {a b c : ℝ → T} (u : s ≤ r) (v : r ≤ p)
      (h : Same s a b) (k : Same r b c) :
    act u h ≫ act v k = act (u.trans v) (h.trans (k.drop u))
  leg (s : Faces J) (a : ℝ → T) : A ⟶ obj s a
  along {s r : Faces J} {a b : ℝ → T} (u : s ≤ r) (h : Same s a b) :
    leg s a ≫ act u h = leg r b

namespace Wallpaper

attribute [reassoc] two along

variable {A : C} (W : Wallpaper J T A)

instance act_iso (h : Same s a b) : IsIso (W.act le_rfl h) :=
  ⟨W.act le_rfl h.symm, by rw [two,self], by rw [two,self]⟩

abbrev row (a : ℝ → T) : Diagram J C where
  obj s := W.obj s a
  map f := W.act (leOfHom f) .refl
  map_id _ := W.self ..
  map_comp _ _ := (W.two ..).symm

def single (a : ℝ → T) : Legs (W.row a) A where
  app s := W.leg s a
  along _ := W.along ..

structure Point (s : Faces J) (U : Set (ℝ → T)) where
  val : ℝ → T
  mem : val ∈ U

instance (s : Faces J) (U : Set (ℝ → T)) : Preorder (Point s U) where
  le t t' := Same s t.val t'.val
  le_refl _ := .refl
  le_trans _ _ _ := Same.trans

def patches (s : Faces J) (U : Set (ℝ → T)) : Point s U ⥤ C where
  obj t := W.obj s t.val
  map f := W.act le_rfl (leOfHom f)
  map_id _ := W.self ..
  map_comp _ _ := (W.two ..).symm

variable [HasLimitsOfSize.{0,0} C]

def board (U : Set (ℝ → T)) (s : Faces J) : C :=
  limit (W.patches s U)

variable {U V : Set (ℝ → T)} {B : C}

def π (s : Faces J) (a) (ha : a ∈ U) :
    W.board U s ⟶ W.obj s a :=
  limit.π (W.patches s U) ⟨a,ha⟩

@[reassoc] lemma change_to (h : Same s a b) (ha : a ∈ U) (hb : b ∈ U) :
    W.π s a ha ≫ W.act le_rfl h = W.π s b hb :=
  limit.w _ (homOfLE (show Point.mk (s := s) a ha ≤ .mk b hb from h))

lemma ext_board {f g : B ⟶ W.board U s}
    (h : ∀ a ha, f ≫ W.π s a ha = g ≫ W.π s a ha) : f = g :=
  limit.hom_ext (fun t => h t.val t.mem)

section
variable (f : ∀ a, a ∈ U → (B ⟶ W.obj s a))
  (k : ∀ ⦃a b⦄ (h : Same s a b) ha hb, f a ha ≫ W.act le_rfl h = f b hb)
include k

def lift : B ⟶ W.board U s :=
  limit.lift (W.patches s U) {
    pt := B
    π := { app t := f t.val t.mem
           naturality _ _ g := (Category.id_comp _).trans (k (leOfHom g) _ _).symm }
  }

@[reassoc] lemma lift_π (a) (ha : a ∈ U) :
    W.lift f k ≫ W.π s a ha = f a ha :=
  limit.lift_π ..

end

def alongBoard (u : s ≤ r) : W.board U s ⟶ W.board U r :=
  W.lift (fun a ha => W.π s a ha ≫ W.act u .refl) (by
    intro a b h ha hb
    rw [Category.assoc,two, ← W.change_to_assoc (h.drop u) ha hb, two])

@[reassoc] lemma alongBoard_π (u : s ≤ r) (a) (ha : a ∈ U) :
    W.alongBoard u ≫ W.π r a ha = W.π s a ha ≫ W.act u .refl :=
  W.lift_π ..

abbrev paper (U : Set (ℝ → T)) : Diagram J C where
  obj := W.board U
  map f := W.alongBoard (leOfHom f)
  map_id _ := W.ext_board (fun _ _ => by
    rw [alongBoard_π,self,Category.comp_id,Category.id_comp])
  map_comp _ _ := W.ext_board (fun _ _ => by
    rw [Category.assoc,alongBoard_π,alongBoard_π,alongBoard_π_assoc,two])

@[reassoc] lemma map_π (f : s ⟶ r) (a) (ha : a ∈ U) :
    (W.paper U).map f ≫ W.π r a ha = W.π s a ha ≫ W.act (leOfHom f) .refl :=
  W.alongBoard_π ..

def hang (U : Set (ℝ → T)) : Legs (W.paper U) A where
  app s := W.lift (fun a _ => W.leg s a) (fun _ _ _ _ _ => W.along ..)
  along f := W.ext_board (fun _ _ => by rw [Category.assoc, map_π, lift_π_assoc, lift_π, along])

@[reassoc] lemma app_π (s) (a) (ha : a ∈ U) :
    (W.hang U).app s ≫ W.π s a ha = W.leg s a :=
  by simp [hang,lift_π]

def resHere (h : V ⊆ U) (s) : W.board U s ⟶ W.board V s :=
  W.lift (fun a ha => W.π s a (h ha)) (fun _ _ _ _ _ => W.change_to ..)

@[reassoc] lemma resHere_π (h : V ⊆ U) (s) (a) (ha : a ∈ V) :
    W.resHere h s ≫ W.π s a ha = W.π s a (h ha) := by
  simp [resHere,lift_π]

def res (h : V ⊆ U) : W.paper U ⟶ W.paper V where
  app := W.resHere h
  naturality _ _ _ := W.ext_board (fun _ _ => by
    rw [Category.assoc,resHere_π,map_π,Category.assoc,map_π,resHere_π_assoc])

@[reassoc] lemma res_π (h : V ⊆ U) (s) (a) (ha : a ∈ V) :
    (W.res h).app s ≫ W.π s a ha = W.π s a (h ha) :=
  W.resHere_π ..

lemma hang_res (h : V ⊆ U) (s) :
    (W.hang U).app s ≫ (W.res h).app s = (W.hang V).app s :=
  W.ext_board (fun _ _ => by rw [Category.assoc,res_π,app_π,app_π])

lemma iso_res_app (sub : V ⊆ U)
    (covers : ∀ a ∈ U, ∃ b ∈ V, Same s b a) :
    IsIso ((W.res sub).app s) := by
  choose b hb h using covers
  let g : W.board V s ⟶ W.board U s :=
    W.lift (fun a ha => W.π s _ (hb a ha) ≫ W.act le_rfl (h a ha)) (by
      intro a a' k ha ha'
      have m := ((h a ha).trans k).trans (h a' ha').symm
      rw [Category.assoc, two, ← W.change_to_assoc m (hb ..) (hb ..), two])
  refine ⟨g, W.ext_board ?_, W.ext_board ?_⟩
  · intro a ha
    unfold g
    rw [Category.assoc,lift_π,res_π_assoc,Category.id_comp,change_to]
  · intro a ha
    unfold g
    rw [Category.assoc,res_π,lift_π,Category.id_comp,change_to]

lemma iso_π (ha : a ∈ U) (k : ∀ b ∈ U, Same s a b) :
    IsIso (W.π s a ha) := by
  let g : W.obj s a ⟶ W.board U s :=
    W.lift (fun b hb => W.act le_rfl (k b hb)) (by intros; rw [two])
  refine ⟨g, W.ext_board ?_, ?_⟩
  · intro b hb
    unfold g
    rw [Category.assoc,lift_π,Category.id_comp,change_to]
  · unfold g; rw [lift_π,self]

def pick (ha : a ∈ U) : W.paper U ⟶ W.row a where
  app s := W.π s a ha
  naturality _ _ _ := W.map_π ..

/-! ## The whole -/

abbrev whole := W.paper Set.univ

abbrev start := W.hang Set.univ

def atTile (s : Faces J) (a : ℝ → T) : W.whole.obj s ⟶ W.obj s a :=
  W.π s a (Set.mem_univ _)

lemma whole_ext {f g : B ⟶ W.whole.obj s}
    (h : ∀ a, f ≫ W.atTile s a = g ≫ W.atTile s a) :
    f = g :=
  W.ext_board (fun a _ => h a)

@[reassoc] lemma map_atTile (f : s ⟶ r) (a) :
    W.whole.map f ≫ W.atTile r a = W.atTile s a ≫ W.act (leOfHom f) .refl :=
  W.map_π ..

@[reassoc] lemma same_atTile (h : Same s a b) :
    W.atTile s a ≫ W.act le_rfl h = W.atTile s b :=
  W.change_to ..

@[reassoc] lemma start_atTile (s a) :
    W.start.app s ≫ W.atTile s a = W.leg s a :=
  W.app_π ..

section
variable (f : ∀ a, B ⟶ W.obj s a)
  (h : ∀ ⦃a b⦄ (k : Same s a b), f a ≫ W.act le_rfl k = f b)

def draw : B ⟶ W.whole.obj s :=
  W.lift (fun a _ => f a) (fun _ _ k _ _ => h k)

@[reassoc] lemma draw_atTile (a) :
    W.draw f h ≫ W.atTile s a = f a := by
  simp [draw, atTile, lift_π]

end

end Wallpaper
end Mobile
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
