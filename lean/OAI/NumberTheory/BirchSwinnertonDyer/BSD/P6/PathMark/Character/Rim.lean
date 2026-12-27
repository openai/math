module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Rake

/-!
# Tiles with an extra basepoint

We will use `Tile` in the category of objects under an object `A`.
These give exactly a tile in the original category plus an arrow from
`A` to its first vertex. This file sets up functorialities and products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark.Character

open BSD.Plate Paint Function

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']
variable {A B X : C} {A' B' : C'}

attribute [local instance_reducible] Tile.push

/-- Category under an object. -/
structure Rim (A : C) where
  over : C
  tip : A ⟶ over

namespace Rim

@[ext]
structure Hom (U V : Rim A) where
  over : U.over ⟶ V.over
  w : U.tip ≫ over = V.tip

instance : Category (Rim A) where
  Hom := Hom
  id _ := ⟨𝟙 _,Category.comp_id _⟩
  comp f g := ⟨f.over ≫ g.over, by rw [← Category.assoc,f.w,g.w]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

abbrev out (A : C) : Rim A ⥤ C where
  obj U := U.over
  map f := f.over
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible] def attach (t : Tile C) (u : ∀ i, A ⟶ t.p.obj i)
    (h : ∀ {i j} (f : i ⟶ j), u i ≫ t.p.map f = u j) : Tile (Rim A) :=
  ⟨t.n,{
    obj i := ⟨_,u i⟩
    map f := ⟨_,h f⟩
    map_id i := Hom.ext (t.p.map_id i)
    map_comp f g := Hom.ext (t.p.map_comp f g) }⟩

lemma attach_eq (t : Tile C) {u v : ∀ i, A ⟶ t.p.obj i}
    (h k) (e : ∀ i, u i = v i) : attach t u h = attach t v k := by
  cases funext e; rfl

abbrev pre (u : A ⟶ B) : Rim B ⥤ Rim A where
  obj U := ⟨U.over, u ≫ U.tip⟩
  map f := ⟨f.over, (Category.assoc ..).trans (by rw [f.w])⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev onRim (F : C ⥤ C') (A : C) : Rim A ⥤ Rim (F.obj A) where
  obj U := ⟨_,F.map U.tip⟩
  map f := ⟨F.map f.over, by dsimp; rw [← F.map_comp,f.w]⟩
  map_id _ := Hom.ext (F.map_id _)
  map_comp _ _ := Hom.ext (F.map_comp ..)


abbrev pair (A : C) (A' : C') : Rim A × Rim A' ⥤ Rim (A,A') where
  obj s := ⟨_,Prod.mkHom s.1.tip s.2.tip⟩
  map f := ⟨Prod.mkHom f.1.over f.2.over, Prod.hom_ext f.1.w f.2.w⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev base (t : Tile C) : C := t.p.obj 0

abbrev core (t : Tile (Rim A)) : Tile C := t.push (out A)

abbrev first (t : Tile (Rim A)) : A ⟶ base (core t) :=
  (t.p.obj 0).tip

abbrev heap (t : Tile (Rim A)) : Σ s : Tile C, A ⟶ base s := ⟨core t, first t⟩

abbrev crown (t : Tile C) : Tile (Rim (base t)) :=
  attach t (fun i => t.p.map (hop 0 i)) (fun f => (t.p.map_comp _ f).symm)

abbrev turn (u : A ⟶ B) (t : Tile (Rim B)) : Tile (Rim A) := t.push (pre u)

lemma turn_crown (t : Tile (Rim A)) :
    turn (first t) (crown (core t)) = t :=
  attach_eq (core t) _ _ (fun i => (t.p.map (hop 0 i)).w)


lemma heap_inj : Injective (heap (A := A)) :=
  LeftInverse.injective (g := fun s : Σ t : Tile C, A ⟶ base t => turn s.2 (crown s.1)) turn_crown

lemma first_crown (t : Tile C) : first (crown t) = 𝟙 (base t) := t.p.map_id _

lemma heap_turn (t : Tile C) (u : A ⟶ base t) : heap (turn u (crown t)) = ⟨t,u⟩ :=
  congrArg (fun x => (⟨t,x⟩ : Σ s : Tile C, A ⟶ base s))
    (show u ≫ first (crown t) = u from by rw [first_crown,Category.comp_id])

lemma weave (s : Tile C) {u v : A ⟶ base s} (e : u = v) :
    (⟨s,u⟩ : Σ t : Tile C, A ⟶ base t) = ⟨s,v⟩ := by rw [e]

lemma turn_id (t : Tile (Rim A)) : turn (𝟙 _) t = t :=
  heap_inj (weave _ (Category.id_comp (first t)))

lemma turn_turn (t : Tile (Rim A)) (u : X ⟶ B) (v : B ⟶ A) :
    turn u (turn v t) = turn (u ≫ v) t :=
  heap_inj (weave _ (Category.assoc u v (first t)).symm)

abbrev carry (F : C ⥤ C') (t : Tile (Rim A)) : Tile (Rim (F.obj A)) := t.push (onRim F A)

lemma carry_turn (F : C ⥤ C') (u : A ⟶ B) (t : Tile (Rim B)) :
    carry F (turn u t) = turn (F.map u) (carry F t) :=
  heap_inj (weave _ (F.map_comp u (first t)))

abbrev cross (t : Tile (Rim A)) (t' : Tile (Rim A')) : Tile (Rim (A,A')) :=
  (t.cross t').push (pair A A')

lemma cross_core (t : Tile (Rim A)) (t' : Tile (Rim A')) :
    core (cross t t') = (core t).cross (core t') := rfl

lemma cross_turn (t : Tile (Rim A)) (t' : Tile (Rim A')) (u : B ⟶ A) (v : B' ⟶ A') :
    cross (turn u t) (turn v t') = turn (Prod.mkHom u v) (cross t t') := rfl

lemma cross_turn_left (t : Tile (Rim A)) (t' : Tile (Rim A')) (u : B ⟶ A) :
    cross (turn u t) t' = turn (Prod.mkHom u (𝟙 A')) (cross t t') := by
  rw [← cross_turn, turn_id]

lemma cross_turn_right (t : Tile (Rim A)) (t' : Tile (Rim A')) (v : B' ⟶ A') :
    cross t (turn v t') = turn (Prod.mkHom (𝟙 A) v) (cross t t') := by
  rw [← cross_turn, turn_id]

lemma rake_turn (u : A ⟶ B) (t : Tile (Rim B)) :
    rake (turn u t) = (rake t).map (turn u) :=
  rake_push ..

lemma rake_core (t : Tile (Rim A)) : rake (core t) = (rake t).map core :=
  rake_push ..

lemma rake_carry (F : C ⥤ C') (t : Tile (Rim A)) :
    rake (carry F t) = (rake t).map (carry F) :=
  rake_push ..

lemma rake_cross (t : Tile (Rim A)) (t' : Tile (Rim A')) :
    rake (cross t t') =
      (rake t).map (cross · t') + Dia.sg t.n • (rake t').map (cross t) := by
  rw [cross,rake_push,Character.rake_cross]; rfl

end Rim

/-! ### Labelling a matrix of arrows -/

variable {I J : Type} {P : I → C} {Q : J → C}

abbrev Tag (P : I → C) := ∀ i, Tile (Rim (P i))

namespace Tag
open Rim

variable (t : Tag P)

abbrev bare (i : I) : Tile C := core (t i)

abbrev zip (a : Σ i, A ⟶ P i) : Tile (Rim A) := turn a.2 (t a.1)

lemma zip_core (a : Σ i, A ⟶ P i) : core (t.zip a) = t.bare a.1 := rfl

lemma zip_comp (u : A ⟶ B) (a : Σ i, B ⟶ P i) :
    t.zip ⟨a.1,u ≫ a.2⟩ = turn u (t.zip a) :=
  (turn_turn ..).symm

def Fits (δ : DMat P P) : Prop := ∀ i, (δ i).map t.zip = rake (t i)

def Touch (s : Tag Q) (m : DMat P Q) : Prop :=
  ∀ i, (m i).map s.zip = Word.single (t i)

lemma zip_seq (m : DMat Q P) (w : Word (Σ j, A ⟶ Q j)) :
    (w.bind (fun a => (m a.1).map (fun b => ⟨b.1,a.2 ≫ b.2⟩))).map t.zip =
      w.bind (fun a => ((m a.1).map t.zip).map (turn a.2)) := by
  simp [zip_comp]

variable {t} {s : Tag Q} {δ : DMat P P} {δ' : DMat Q Q}

lemma Fits.bare (h : t.Fits δ) (i) :
    (δ i).map (fun a => t.bare a.1) = rake (t.bare i) :=
  (congrArg (fun w => w.map core) (h i)).trans (rake_core _).symm

lemma Fits.seq (h : t.Fits δ) (m : DMat Q P) (j) :
    ((m ≫ₘ δ) j).map t.zip = ((m j).map t.zip).bind rake := by
  rw [DMat.seq_apply, zip_seq]
  simp_rw [h _, ← rake_turn]
  rfl

lemma Fits.square (h : t.Fits δ) (inj : ∀ {A}, Injective (t.zip (A := A))) :
    δ ≫ₘ δ = 0 :=
  funext fun i => Word.map_injective inj (by beta_reduce; rw [h.seq,h i, rake_rake]; rfl)

variable {m : DMat P Q}

lemma Touch.bare (h : t.Touch s m) (i) :
    (m i).map (fun a => s.bare a.1) = Word.single (t.bare i) :=
  congrArg (fun w => w.map core) (h i)

lemma Touch.closed (h : t.Touch s m) (ht : t.Fits δ) (hs : s.Fits δ')
    (inj : ∀ {A}, Injective (s.zip (A := A))) :
    δ ≫ₘ m = m ≫ₘ δ' := by
  funext i
  apply Word.map_injective inj
  beta_reduce
  rw [hs.seq,h i,Word.single_bind,DMat.seq_apply,zip_seq]
  simp_rw [h _]
  exact ht i

end Tag
end BSD.P6.PathMark.Character

end OAI.NumberTheory.BirchSwinnertonDyer
