module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake.Springs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open BSDSpec.Laurent Impact BSDSpec.Laurent.Layers Replay Opposite

section

variable {L : Type} [SmallCategory L] {J A D : Type*}
  [Category* J] [Category* A] [Category* D]
  (B : A ⥤ J ⥤ D)

variable (L J D) in
abbrev repeatOn : (J ⥤ D) ⥤ L × J ⥤ D :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd L J)

abbrev cross : (L ⥤ A) ⥤ L × J ⥤ D :=
  (Functor.whiskeringRight _ _ _).obj B ⋙ Functor.uncurry
variable {a b : A} {X Y : L ⥤ A}

def rise (i : (Functor.const _).obj a ⟶ X) :
    (repeatOn L J D).obj (B.obj a) ⟶ (cross B).obj X where
  app z := (B.map (i.app z.1)).app z.2
  naturality z w h := by
    change (B.obj a).map h.2 ≫ _ =
      _ ≫ (B.map (X.map h.1)).app z.2 ≫ (B.obj (X.obj w.1)).map h.2
    erw [← Category.assoc, ← NatTrans.comp_app, ← B.map_comp, ← i.naturality,
      Functor.const_obj_map, Category.id_comp]
    exact (B.map (i.app w.1)).naturality h.2

lemma ridge (i : (Functor.const _).obj a ⟶ X) (j : (Functor.const _).obj b ⟶ Y)
    (f : a ⟶ b) (g : X ⟶ Y)
    (h : i ≫ g = (Functor.const _).map f ≫ j) :
    rise B i ≫ (cross B).map g =
      (repeatOn L J D).map (B.map f) ≫ rise B j := by
  ext z
  change ((B.map (i.app z.1)) ≫ B.map (g.app z.1)).app z.2 =
    (B.map f ≫ B.map (j.app z.1)).app z.2
  rw [← B.map_comp, ← NatTrans.comp_app, h, NatTrans.comp_app, B.map_comp]
  rfl

end
variable {C D : Type 1} [LargeCategory C] [LargeCategory D]
  [Abelian C] [Abelian D]

variable (D) in
abbrev Pool (V : Type) (J : Type 1) [LargeCategory J] :=
  Side (fun _ : V ↦ 𝟭 J) D

section

variable {V : Type} {E : Type 1} [LargeCategory E]
  {F : V → Type 1} [∀ v, LargeCategory (F v)] {res : ∀ v, E ⥤ F v}
variable {J : Type 1} [LargeCategory J] {p : J ⥤ E}
variable {L : Type} [SmallCategory L]

abbrev Springs.pool {Y : Side res D} (u : Springs p Y) : Pool D V J where
  center := p ⋙ Y.center
  zone := u.water
  hook := u.inlet

abbrev build {A : Type*} [Category* A] (B : A ⥤ J ⥤ Cpx D)
    {X : L ⥤ A} {a : A} (i : (Functor.const _).obj a ⟶ X)
    {z : V → J ⥤ Cpx D} (h : ∀ v, z v ⟶ B.obj a) :
    Pool D V (L × J) where
  center := (cross B).obj X
  zone v := (repeatOn L J _).obj (z v)
  hook v := (repeatOn L J _).map (h v) ≫ rise B i

variable (L) in
abbrev extendPool (X : Pool D V J) : Pool D V (L × J) where
  center := (repeatOn L J _).obj X.center
  zone v := (repeatOn L J _).obj (X.zone v)
  hook v := (repeatOn L J _).map (X.hook v)

variable {A : Type*} [Category* A] (B : A ⥤ J ⥤ Cpx D)
  {X Y : L ⥤ A} {a b : A} {i : (Functor.const _).obj a ⟶ X}
  {j : (Functor.const _).obj b ⟶ Y}
  {z w : V → J ⥤ Cpx D}
  (h : ∀ v, z v ⟶ B.obj a) (k : ∀ v, w v ⟶ B.obj b)

abbrev stream (f : a ⟶ b) (g : X ⟶ Y)
    (c : i ≫ g = (Functor.const _).map f ≫ j)
    (u : ∀ v, z v ⟶ w v)
    (d : ∀ v, h v ≫ B.map f = u v ≫ k v) :
    Route (build B i h) (build B j k) where
  center := (cross B).map g
  zone v := (repeatOn L J _).map (u v)
  hook v := by
    let R := repeatOn L J (Cpx D)
    change (R.map (h v) ≫ rise B i) ≫ (cross B).map g =
      R.map (u v) ≫ R.map (k v) ≫ rise B j
    rw [Category.assoc, ridge B i j f g c, ← Category.assoc, ← R.map_comp, d,
      R.map_comp, Category.assoc]

end

variable {V : Type} [Finite V] {E : Type 1} [LargeCategory E]
  [Preadditive E] {F : V → Type 1} [∀ v, LargeCategory (F v)] [∀ v, Preadditive (F v)]
  {res : ∀ v, E ⥤ F v}
  {S : Finset Nat.Primes} {Q : Type} [Group Q] [TopologicalSpace Q]
  {R : V → Type} [∀ v, Group (R v)] [∀ v, TopologicalSpace (R v)]
  {loc : ∀ v, R v →ₜ* Q}
  {t : Tableau S loc} {r : Rack S loc res} {art pg : Side res D}
  {e : Route art pg} {d : ℤ}
  (s : Stage t r e d) (hd : 2 ≤ d)
variable {J : Type 1} [LargeCategory J] {p : J ⥤ E}

variable (u : Springs p art)

abbrev target : Pool D V ((Level Q)ᵒᵖ × J) :=
  build (beam D p V) s.fromArt u.inlet

abbrev pour : Route (extendPool _ u.pool) (target s u) where
  center := rise (beam D p V) s.fromArt
  zone _ := 𝟙 _
  hook _ := (Category.id_comp _).symm

variable {s u}
namespace Course
variable (c : Course s u)

abbrev middle : Pool D V ((Level Q)ᵒᵖ × J) :=
  build (beam D p V) s.bridge c.left

/-- Selmer-complex model before taking cones.
Its incoming arrows are exactly the condition → compact cut lifts,
followed by the model entrance. -/
abbrev model : Pool D V ((Level Q)ᵒᵖ × J) :=
  build (beam D p V) s.enter c.right

abbrev step : Route c.middle (target s u) :=
  stream (beam D p V) c.left u.inlet _ _ s.left (fun _ ↦ 𝟙 _)
    fun v ↦ (c.left_fac v).trans (Category.id_comp _).symm

abbrev finish : Route c.middle c.model :=
  stream (beam D p V) c.left c.right _ _ s.right c.flow c.square

end Course

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
