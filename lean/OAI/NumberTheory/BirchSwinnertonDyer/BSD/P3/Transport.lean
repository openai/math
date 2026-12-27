module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Comparison

/-!
# Families of engines

We regard the engines of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay` as a category (morphisms are natural
transformations). This will let us operate uniformly on families indexed by e.g.
level, place, both, or slots in a retrieval diagram.

This file provides the transport API:
* precompose in coefficients, postcompose in output;
* functoriality of the period replacement;
* running on bounded complexes functorially, commuting with pre and post;
* `feed`, running a family on a diagram of coefficients;
* `Bridge`, quasi-isomorphism comparison on a specified class of inputs.

These are applied in output abelian categories, though less would suffice for some parts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Replay

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open BSD.SharedCat _root_.CochainComplex CochainComplex HomologicalComplex

namespace Engine

variable {E D : Type*} [Category* E] [Preadditive E] [Category* D]

section
variable [Preadditive D]

/-- Morphism of engines (just a natural transformation). -/
structure Hom (A B : Engine E D) extends NatTrans A.F B.F

variable {A B C : Engine E D}

abbrev Hom.nt (f : Hom A B) : A.F ⟶ B.F := f.toNatTrans

instance : Category (Engine E D) where
  Hom := Hom
  id A := ⟨𝟙 A.F⟩
  comp f g := ⟨f.nt ≫ g.nt⟩
  id_comp f := by exact congrArg Hom.mk (Category.id_comp f.nt)
  comp_id f := by exact congrArg Hom.mk (Category.comp_id f.nt)
  assoc f g h := by
    exact congrArg Hom.mk (Category.assoc f.nt g.nt h.nt)

/-- For deriving extensionality via `app`. -/
theorem hom_ext {f g : A ⟶ B} (h : ∀ M, f.app M = g.app M) : f = g := by
  have he : f.nt = g.nt := by ext : 1; exact funext h
  exact congrArg Hom.mk he

theorem eq_app {f g : A ⟶ B} (h : f = g) (M : E) : f.app M = g.app M := by rw [h]

theorem id_app (A : Engine E D) (M : E) : (𝟙 A : A ⟶ A).app M = 𝟙 (A.F.obj M) := rfl

theorem comp_app (f : A ⟶ B) (g : B ⟶ C) (M : E) :
    (f ≫ g).app M = f.app M ≫ g.app M := rfl

variable {E' D' : Type*} [Category* E'] [Preadditive E'] [Category* D'] [Preadditive D']

/-- Precompose engines with an additive functor. -/
def pre (U : E' ⥤ E) [U.Additive] : Engine E D ⥤ Engine E' D where
  obj A := { F := U ⋙ A.F, add := inferInstance, ge := fun _ => A.ge _ }
  map f := ⟨Functor.whiskerLeft U f.nt⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pre_app (U : E' ⥤ E) [U.Additive] (f : A ⟶ B) (M : E') :
    ((pre U).map f).app M = f.app (U.obj M) := rfl

/-- Postcompose engines with an additive functor. -/
def post (W : D ⥤ D') [W.Additive] : Engine E D ⥤ Engine E D' where
  obj A := {
    F := A.F ⋙ W.mapHomologicalComplex _
    add := inferInstance
    ge M := (isStrictlyGE_iff _ _).mpr (fun j hj => W.map_isZero (A.geX M j hj))
  }
  map f := ⟨Functor.whiskerRight f.nt (W.mapHomologicalComplex _)⟩
  map_id A := hom_ext fun M => (W.mapHomologicalComplex _).map_id (A.F.obj M)
  map_comp f g := hom_ext fun M =>
    (W.mapHomologicalComplex _).map_comp (f.app M) (g.app M)

theorem post_app (W : D ⥤ D') [W.Additive] (f : A ⟶ B) (M : E) :
    ((post W).map f).app M = (W.mapHomologicalComplex _).map (f.app M) := rfl

end

attribute [local instance] Abelian.hasFiniteBiproducts
variable [Abelian D] {A B C : Engine E D}

lemma playStep_id (A : Engine E D) (M : CochainComplex E ℤ) [CochainLower M] :
    playStep (𝟙 A.F) M = 𝟙 _ :=
  Bichain.map_id (K := A.bi.obj M)

lemma playStep_comp (f : A.F ⟶ B.F) (g : B.F ⟶ C.F)
    (M : CochainComplex E ℤ) [CochainLower M] :
    playStep (f ≫ g) M = playStep f M ≫ playStep g M :=
  Bichain.map_comp ((biMap f).app M) ((biMap g).app M)

/-- The functorial period replacement. -/
def period (P : Engine E E) : Engine E D ⥤ Engine E D where
  obj A := A.per P
  map f := ⟨perStep f.nt P⟩
  map_id A := hom_ext fun M => playStep_id A (P.F.obj M)
  map_comp f g := hom_ext fun M => playStep_comp f.nt g.nt (P.F.obj M)

theorem period_quasi (P : Engine E E) (f : A ⟶ B) (M : E)
    (h : ∀ i, QuasiIso (f.app ((P.F.obj M).X i))) :
    QuasiIso (((period P).map f).app M) :=
  quasi_perStep f.nt P M h

/-- The period augmentation, natural also in the engine. -/
def augment {P : Engine E E} (e : Aug P) :
    𝟭 (Engine E D) ⟶ period P where
  app A := ⟨A.aug e⟩
  naturality A B f := hom_ext fun M =>
    fromLeft_natural (A.bi.obj (P.F.obj M))
      (L := B.bi.obj (P.F.obj M))
      (A.F.map (e.ι.app M)) (aug_d A e M)
      (B.F.map (e.ι.app M)) (aug_d B e M)
      (f.app M) ((biMap f.nt).app (P.F.obj M))
      (f.naturality (e.ι.app M)).symm

theorem augment_quasi {P : Engine E E} (e : Aug P) (M : E) (h : A.Resolved e M) :
    QuasiIso (((augment e).app A).app M) := A.quasi_aug e M h

/-- Effect on `run`. -/
def runStep (f : A ⟶ B) : A.run ⟶ B.run where
  app x := playStep f.nt x.obj
  naturality _ _ t := playStep_nat f.nt t.hom

lemma runStep_id (A : Engine E D) : runStep (𝟙 A) = 𝟙 _ :=
  NatTrans.ext (funext fun x => playStep_id A x.obj)

lemma runStep_comp (f : A ⟶ B) (g : B ⟶ C) :
    runStep (f ≫ g) = runStep f ≫ runStep g :=
  NatTrans.ext (funext fun x => playStep_comp f.nt g.nt x.obj)

theorem runStep_quasi (f : A ⟶ B) (x : Bd E)
    (h : ∀ i, QuasiIso (f.app (x.obj.X i))) :
    QuasiIso ((runStep f).app x) := quasi_playStep f.nt x.obj h

variable {D' : Type*} [Category* D'] [Abelian D'] (W : D ⥤ D') [W.Additive]

/-- Comparing running a post-composed engine with post-composing the result of run. -/
def runPost (A : Engine E D) (x : Bd E) :
    ((post W).obj A).run.obj x ≅ (W.mapHomologicalComplex _).obj (A.run.obj x) :=
  Bichain.mapTotIso W (A.bi.obj x.obj)

theorem runPost_natural (A : Engine E D) {x y : Bd E} (f : x ⟶ y) :
    ((post W).obj A).run.map f ≫ (runPost W A y).hom =
      (runPost W A x).hom ≫ (W.mapHomologicalComplex _).map (A.run.map f) :=
  Bichain.mapTotIso_naturality W (A.bi.map f.hom)

theorem runPost_step (f : A ⟶ B) (x : Bd E) :
    (runStep ((post W).map f)).app x ≫ (runPost W B x).hom =
      (runPost W A x).hom ≫ (W.mapHomologicalComplex _).map ((runStep f).app x) :=
  Bichain.mapTotIso_naturality W ((biMap f.nt).app x.obj)

end Engine

end BSD.P3.Replay

/-! ## Feeding complexes to a family of engines -/

namespace BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits HomologicalComplex _root_.CochainComplex CochainComplex
open Replay Engine

attribute [local instance] Abelian.hasFiniteBiproducts

variable {E D J : Type*}
  [Category* E] [Preadditive E]
  [Category* D] [Abelian D]
  [Category* J]

variable (A : J ⥤ Engine E D) (X : J ⥤ Bd E)

/-- Feed the coefficients to a family of engines, running at each slot. -/
def feed : J ⥤ CochainComplex D ℤ where
  obj j := (A.obj j).run.obj (X.obj j)
  map {i j} f :=
    (runStep (A.map f)).app (X.obj i) ≫ (A.obj j).run.map (X.map f)
  map_id i := by
    rw [A.map_id, runStep_id, NatTrans.id_app, X.map_id, (A.obj i).run.map_id, Category.id_comp]
  map_comp f g := by
    rw [A.map_comp, runStep_comp, NatTrans.comp_app, X.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc,
      NatTrans.naturality_assoc]

lemma feed_map {i j : J} (f : i ⟶ j) :
    (feed A X).map f = (runStep (A.map f)).app (X.obj i) ≫ (A.obj j).run.map (X.map f) :=
  rfl

variable {A X} {B : J ⥤ Engine E D} {Y : J ⥤ Bd E}

def feedStep (f : A ⟶ B) (X : J ⥤ Bd E) :
    feed A X ⟶ feed B X where
  app j := (runStep (f.app j)).app _
  naturality i j t := by
    dsimp only [feed]
    rw [Category.assoc, NatTrans.naturality,
      ← Category.assoc, ← Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← runStep_comp, ← runStep_comp, f.naturality]

def feedMap (A : J ⥤ Engine E D) (f : X ⟶ Y) : feed A X ⟶ feed A Y where
  app j := (A.obj j).run.map (f.app j)
  naturality i j t := by
    dsimp only [feed]
    rw [Category.assoc, ← Functor.map_comp, f.naturality, Functor.map_comp,
      NatTrans.naturality_assoc]

/-- As a functor in the input diagram. -/
def feeder (A : J ⥤ Engine E D) : (J ⥤ Bd E) ⥤ J ⥤ CochainComplex D ℤ where
  obj := feed A
  map := feedMap A
  map_id X := NatTrans.ext (funext fun j => (A.obj j).run.map_id (X.obj j))
  map_comp f g := NatTrans.ext (funext fun j => (A.obj j).run.map_comp (f.app j) (g.app j))

instance (A : J ⥤ Engine E D) : (feeder A).Additive :=
  ⟨fun {_ _ f g} => NatTrans.ext (funext fun j =>
    (A.obj j).run.map_add (f := f.app j) (g := g.app j))⟩

lemma feedStep_natural (f : A ⟶ B) (g : X ⟶ Y) :
    feedMap A g ≫ feedStep f Y = feedStep f X ≫ feedMap B g :=
  NatTrans.ext (funext fun j => (runStep (f.app j)).naturality (g.app j))

variable (A X)

lemma feed_pre {E' : Type*} [Category* E'] [Preadditive E'] (U : E' ⥤ E) [U.Additive]
    (Y : J ⥤ Bd E') :
    feed (A ⋙ pre U) Y = feed A (Y ⋙ Bd.map U) := rfl

variable {D' : Type*} [Category* D'] [Abelian D']
  (W : D ⥤ D') [W.Additive]

def feedPost :
    feed (A ⋙ post W) X ≅ feed A X ⋙ W.mapHomologicalComplex _ :=
  NatIso.ofComponents (fun j => runPost W (A.obj j) (X.obj j)) (by
    intro i j f
    dsimp only [feed, CategoryTheory.Functor.comp]
    rw [Category.assoc, runPost_natural, ← Category.assoc, runPost_step,
      Category.assoc, Functor.map_comp])

lemma feedPost_natural {X Y : J ⥤ Bd E} (f : X ⟶ Y) :
    feedMap (A ⋙ post W) f ≫ (feedPost A Y W).hom =
      (feedPost A X W).hom ≫ Functor.whiskerRight (feedMap A f) (W.mapHomologicalComplex _) :=
  NatTrans.ext (funext fun j => runPost_natural W (A.obj j) (f.app j))

/-! ## Conditional comparisons of families -/

variable {A X}

/-- Two families of engines are bridged if related by a zigzag of natural
transformations, pointwise quasi-isomorphisms on the indicated coefficients. -/
def Bridge (P : J → E → Prop) : (J ⥤ Engine E D) → (J ⥤ Engine E D) → Prop :=
  Relation.EqvGen fun A B => ∃ f : A ⟶ B, ∀ j M, P j M → QuasiIso ((f.app j).app M)

namespace Bridge

variable {P : J → E → Prop}

theorem step (f : A ⟶ B) (q : ∀ j M, P j M → QuasiIso ((f.app j).app M)) : Bridge P A B :=
  Relation.EqvGen.rel _ _ ⟨f, q⟩

theorem refl (A : J ⥤ Engine E D) : Bridge P A A := Relation.EqvGen.refl _

theorem symm (h : Bridge P A B) : Bridge P B A := Relation.EqvGen.symm _ _ h

theorem trans {C} (h : Bridge P A B) (h' : Bridge P B C) : Bridge P A C :=
  Relation.EqvGen.trans _ _ _ h h'

theorem pre (h : Bridge P A B) {E' : Type*} [Category* E'] [Preadditive E']
    (U : E' ⥤ E) [U.Additive] :
    Bridge (fun j M => P j (U.obj M)) (A ⋙ Engine.pre U) (B ⋙ Engine.pre U) := by
  induction h with
  | refl => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel _ _ g =>
    obtain ⟨f, hf⟩ := g
    exact step (Functor.whiskerRight f _) (fun j M => hf j (U.obj M))

theorem period (h : Bridge P A B) (T : Engine E E)
    (Q : J → E → Prop) (hq : ∀ j M, Q j M → ∀ i, P j ((T.F.obj M).X i)) :
    Bridge Q (A ⋙ Engine.period T) (B ⋙ Engine.period T) := by
  induction h with
  | refl => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel _ _ g =>
    obtain ⟨f, hf⟩ := g
    exact step (Functor.whiskerRight f _) (fun j M hm =>
      period_quasi T (f.app j) M (fun i => hf j _ (hq j M hm i)))

private theorem across {K L K' L' : CochainComplex D ℤ}
    {a : K ⟶ L} {b : K' ⟶ L'} (f : K ⟶ K') (g : L ⟶ L')
    (w : a ≫ g = f ≫ b) (hf : QuasiIso f) (hg : QuasiIso g) :
    QuasiIso a ↔ QuasiIso b := by
  constructor
  · intro ha
    have : QuasiIso (f ≫ b) := by rw [← w]; infer_instance
    exact quasiIso_of_comp_left f b
  · intro hb
    have : QuasiIso (a ≫ g) := by rw [w]; infer_instance
    exact quasiIso_of_comp_right a g

theorem augment_iff (h : Bridge P A B) {T : Engine E E} (e : Aug T)
    (j : J) (M : E) (hm : P j M) (hp : ∀ i, P j ((T.F.obj M).X i)) :
    QuasiIso (((augment e).app (A.obj j)).app M) ↔
      QuasiIso (((augment e).app (B.obj j)).app M) := by
  induction h with
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel _ _ g =>
    obtain ⟨f, hf⟩ := g
    exact across ((f.app j).app M) (((Engine.period T).map (f.app j)).app M)
      (eq_app ((augment e).naturality (f.app j)).symm M)
      (hf j _ hm) (period_quasi T _ M (fun i => hf j _ (hp i)))

theorem quasi_iff (h : Bridge P A B) {i j : J} (t : i ⟶ j) (M : E)
    (hi : P i M) (hj : P j M) :
    QuasiIso ((A.map t).app M) ↔ QuasiIso ((B.map t).app M) := by
  induction h with
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel _ _ g =>
    obtain ⟨f, hf⟩ := g
    exact across ((f.app i).app M) ((f.app j).app M) (eq_app (f.naturality t) M)
      (hf i _ hi) (hf j _ hj)

end Bridge

end BSD.P3.Wrap

end OAI.NumberTheory.BirchSwinnertonDyer
