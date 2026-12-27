module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Cross


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

namespace Compatible

attribute [local instance] Abelian.hasFiniteBiproducts
open Category Preadditive mappingFiber

variable {D : Type*} [Category* D] [Abelian D] {V : Type}
    {J : Type*} [Category* J]
    (P : Palette V D)

set_option backward.isDefEq.respectTransparency false

abbrev globals (V : Type) (D : Type*) [Category* D] [Abelian D] :
    ChDiagram (Leg V) D ⥤ CochainComplex D ℤ :=
  ev _ .star

def products : ChDiagram (Leg V) D ⥤ CochainComplex D ℤ where
  obj := P.prod
  map := P.onto
  map_id _ := P.onto_id
  map_comp := P.onto_comp

instance : (products P).Additive := ⟨by
  intro X Y f g
  apply P.ext
  intro v
  dsimp only [products]
  rw [P.onto_out, add_comp, P.onto_out, P.onto_out, ← comp_add]; rfl⟩

def loc : globals V D ⟶ products P where
  app := P.loc
  naturality _ _ f := P.loc_nat f

abbrev cap := Common.fiberComplexFunctor (loc P)

/-- Horizontal complex of Leg diagrams of complexes. -/
abbrev Stack (V : Type) (D : Type*) [Category* D] [Abelian D] :=
  CochainComplex (ChDiagram (Leg V) D) ℤ

/-- The compact fiber bicomplex functor. -/
abbrev fibers : Stack V D ⥤ Bichain D :=
  (cap P).mapHomologicalComplex _

def prod : Stack V D ⥤ Bichain D :=
  (products P).mapHomologicalComplex _

abbrev strand (V : Type) (D : Type*) [Category* D] [Abelian D] :
    Stack V D ⥤ Leg V ⥤ Bichain D :=
  send _ _

variable (x y : Stack V D)

abbrev heart (a : Leg V) := ((strand V D).obj x).obj a

def φ : heart x .star ⟶ (prod P).obj x where
  f i := P.loc (x.X i)
  comm' _ _ _ := (P.loc_nat _).symm

def proj (v : V) : (prod P).obj x ⟶ heart x (.place v) where
  f i := P.out (x.X i) v
  comm' _ _ _ := (P.onto_out ..).symm

lemma φ_proj (v : V) :
    φ P x ≫ proj P x v = ((strand V D).obj x).map (.loc v) :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ P.loc_out _

lemma fibers_obj : (fibers P).obj x = Cross.row (φ P x) := rfl

variable {x y}

abbrev pulse (f : x ⟶ y) (a : Leg V) : heart x a ⟶ heart y a :=
  ((strand V D).map f).app a

lemma square (f : x ⟶ y) :
    pulse f .star ≫ φ P y = φ P x ≫ (prod P).map f :=
  HomologicalComplex.hom_ext _ _ fun i ↦ P.loc_nat (f.f i)

lemma fibers_map (f : x ⟶ y) :
    (fibers P).map f = Cross.rowMap _ _ _ _ (square P f) := rfl

lemma proj_nat (f : x ⟶ y) (v : V) :
    (prod P).map f ≫ proj P y v = proj P x v ≫ pulse f (.place v) :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ P.onto_out _ _

/-- Has a common horizontal and vertical lower bound. -/
class Clear (x : Stack V D) : Prop where
  clear : ∃ a b : ℤ, ∀ v i j, i < a ∨ j < b → IsZero (((heart x v).X i).X j)

instance (x : Stack V D) [Clear x] (v : Leg V) : (heart x v).Lower := by
  obtain ⟨a,b,h⟩ := Clear.clear (x := x)
  exact ⟨⟨a,b,h v⟩⟩

abbrev diag (x : Stack V D) [Clear x] : ChDiagram (Leg V) D where
  obj a := (heart x a).tot
  map f := Bichain.map (((strand V D).obj x).map f)
  map_id _ := by rw [CategoryTheory.Functor.map_id, Bichain.map_id]
  map_comp _ _ := by rw [CategoryTheory.Functor.map_comp, Bichain.map_comp]

def diagMap [Clear x] [Clear y] (f : x ⟶ y) : diag x ⟶ diag y where
  app v := Bichain.map (pulse f v)
  naturality _ _ g := by
    dsimp only [diag, pulse]
    rw [← Bichain.map_comp, ← Bichain.map_comp, ((strand V D).map f).naturality]

variable [Finite V]

def projLimit (x : Stack V D) (i j : ℤ) :
    IsLimit (Fan.mk _ fun v ↦ ((proj P x v).f i).f j) :=
  P.mappedFan (eval _ _ j) (x.X i)

instance (x : Stack V D) [Clear x] : ((prod P).obj x).Lower := by
  obtain ⟨a,b,h⟩ := Clear.clear (x := x)
  refine ⟨⟨a,b,fun i j e ↦ (IsZero.iff_id_eq_zero _).mpr ?_⟩⟩
  exact (projLimit P x i j).hom_ext fun _ ↦ (h _ _ _ e).eq_of_tgt ..

instance (x : Stack V D) [Clear x] : ((fibers P).obj x).Lower := by
  rw [fibers_obj]
  infer_instance

variable [Clear x] [Clear y]

def fan (x : Stack V D) [Clear x] :
    ((prod P).obj x).tot ⟶ P.prod (diag x) :=
  P.lift _ fun v ↦ Bichain.map (proj P x v)

@[reassoc] lemma fan_out (v : V) :
    fan P x ≫ P.out (diag x) v = Bichain.map (proj P x v) :=
  P.lift_out ..

instance fan_piece (n : ℤ) : IsIso ((fan P x).f n) :=
  Palette.iso_fans (TotFan.limit _ (projLimit P x) n)
    (P.mappedFan (eval _ _ n) (diag x)) _
    (fun v ↦ 𝟙 _) (fun v ↦ inferInstance)
    (fun v ↦ by
      rw [comp_id]
      exact congrArg (fun f ↦ f.f n) (fan_out P (x := x) v))

instance : IsIso (fan P x) := Hom.isIso_of_components _

lemma fan_nat (f : x ⟶ y) :
    Bichain.map ((prod P).map f) ≫ fan P y =
    fan P x ≫ P.onto (diagMap f) :=
  P.ext (fun v ↦ by
    rw [assoc, fan_out, ← Bichain.map_comp, proj_nat,
        assoc, P.onto_out, fan_out_assoc, Bichain.map_comp]; rfl)

lemma fan_loc :
    𝟙 _ ≫ P.loc (diag x) = Bichain.map (φ P x) ≫ fan P x :=
  P.ext (fun v ↦ by
    rw [id_comp, P.loc_out, assoc, fan_out, ← Bichain.map_comp, φ_proj])

abbrev total (x : Stack V D) [Clear x] :=
  ((fibers P).obj x).tot

/-- Interchange for the compact fiber. -/
def switch (x : Stack V D) [Clear x] :
    (Cross.row (φ P x)).tot ⟶ mappingFiber (P.loc (diag x)) :=
  Cross.switch (φ P x) ≫ mappingFiber.map _ _ _ _ (fan_loc P (x := x))

lemma switch_π :
    switch P x ≫ π (P.loc (diag x)) = Bichain.map (Cross.pr (φ P x)) := by
  unfold switch
  rw [assoc, map_π, comp_id, Cross.switch_π]

instance : IsIso (switch P x) := by
  unfold switch
  infer_instance

lemma switch_nat (f : x ⟶ y) :
    Bichain.map ((fibers P).map f) ≫ switch P y =
    switch P x ≫ (cap P).map (diagMap f) := by
  change Bichain.map (Cross.rowMap _ _ _ _ (square P f)) ≫ switch P y =
    switch P x ≫ mappingFiber.map _ _ _ _ (P.loc_nat (diagMap f))
  unfold switch
  rw [← assoc, Cross.switch_nat, assoc, assoc,
      ← mappingFiber.map_comp, ← mappingFiber.map_comp]
  congr 2
  · rw [comp_id, id_comp]; rfl
  · exact fan_nat ..

def stack (G : Grid (J × Leg V) D) : J ⥤ Stack V D :=
  Functor.curry.obj ((sendGrid _ _).obj G) ⋙ pack _ _

abbrev capGrid (G : Grid (J × Leg V) D) :=
  stack G ⋙ fibers P

variable {a : J → ℤ} {G : Grid (J × Leg V) D}
    (h : Gate (a ∘ Prod.fst) G)

omit [Finite V] in
lemma clearGate (h : Gate (a ∘ Prod.fst) G) (j : J) :
    Clear ((stack G).obj j) := ⟨⟨a j, 0, fun v ↦ h (j,v)⟩⟩

abbrev Low (M : J ⥤ Bichain D) := ∀ j, (M.obj j).Lower

def totals (M : J ⥤ Bichain D) (h : Low M) : ChDiagram J D where
  obj j := (M.obj j).tot
  map f := Bichain.map (M.map f)
  map_id j := by rw [M.map_id, Bichain.map_id]
  map_comp f g := by rw [M.map_comp, Bichain.map_comp]

include h in
lemma low : Low (capGrid P G) := by
  have := clearGate h
  intro j
  change ((fibers P).obj ((stack G).obj j)).Lower
  infer_instance

/-- Compact vertex. -/
abbrev vertex (L : ChDiagram (J × Leg V) D) :=
  Functor.curry.obj L ⋙ cap P

def interchange :
    totals _ (low P h) ≅ vertex P h.collapse :=
  have := clearGate h
  NatIso.ofComponents (fun j ↦ asIso (switch P ((stack G).obj j)))
    (fun f ↦ switch_nat P ((stack G).map f))

abbrev atCap (T : ChDiagram (J × Tri V) D) :=
  Functor.curry.obj T ⋙ ev _ ((Paths.of _).obj (Node.compact (V := V)))

omit [Finite V] in
lemma atCap_eq (L : ChDiagram (J × Leg V) D) :
    atCap ((P.amplify J).obj L) = vertex P L :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    erw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]
    exact P.amplify_map L f _

end Compatible

namespace Compatible
open BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {J : Type*} [Category* J]
    (r : Ref K) (X : Inputs K S R J)

-- Actual compact bicomplex agrees with that of `compactFunctor`.

local instance : (singleLoc S R r).Additive := by
  have : (singleBanner S R r).Additive := ⟨by intros; rfl⟩
  unfold singleLoc
  infer_instance

lemma strand_inj {V : Type} {D : Type*} [Category* D] [Abelian D]
    (A B : J ⥤ Stack V D)
    (e : A ⋙ strand V D = B ⋙ strand V D) : A = B :=
  congrArg (fun T ↦ T ⋙ pack _ _) e

lemma stack_eq :
    stack (actual r X) = X ⋙ (singleLoc S R r).mapHomologicalComplex _ := by
  apply strand_inj
  refine ext₂ (fun _ _ ↦ rfl) (fun j _ _ g ↦ ?_) (fun _ _ ↦ ?_)
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact HomologicalComplex.hom_ext _ _ fun i ↦ actual_vert r X i j g
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

section
variable {V : Type} (T : J ⥤ ChDiagram (Leg V) (Modules R))

-- Explicit pi version to speed up the defeq in cap_eq.
def concreteProduct : J ⥤ CochainComplex (Modules R) ℤ where
  obj j := piComplex (fun v ↦ (T.obj j).obj (.place v))
  map f := piComplex.map (fun v ↦ (T.map f).app (.place v))
  map_id j := (T ⋙ products (standard _ _)).map_id j
  map_comp f g := (T ⋙ products (standard _ _)).map_comp f g

def concreteLoc : T ⋙ globals _ _ ⟶ concreteProduct T where
  app j := piComplex.lift (fun v ↦ (T.obj j).map (.loc v))
  naturality _ _ f := (Functor.whiskerLeft T (loc (standard _ _))).naturality f

lemma repackage :
    T ⋙ cap (standard _ R) = fiberComplexFunctor (concreteLoc T) :=
  rfl

end

lemma cap_eq :
    singleLoc S R r ⋙ cap (standard _ R) = CRep.compactFunctor R S r :=
  repackage (singleLoc S R r)

lemma mapCh_through {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    (U : J ⥤ CochainComplex A ℤ)
    (F : A ⥤ B) (G : B ⥤ C) (H : A ⥤ C) [F.Additive] [G.Additive] [H.Additive]
    (e : F ⋙ G = H) :
    (U ⋙ F.mapHomologicalComplex _) ⋙ G.mapHomologicalComplex _ =
      U ⋙ H.mapHomologicalComplex _ := by subst H; rfl

abbrev compactGrid : J ⥤ Bichain (Modules R) :=
  X ⋙ (CRep.compactFunctor R S r).mapHomologicalComplex _

lemma capGrid_eq :
    capGrid (standard _ R) (actual r X) = compactGrid r X :=
  (congrArg (· ⋙ fibers (standard _ R)) (stack_eq r X)).trans
    (mapCh_through X _ _ _ (cap_eq r))

variable {X} {a b : J → ℤ}

lemma compactLow (h : Bound X a b) : Low (compactGrid r X) := by
  rw [← capGrid_eq]
  exact low _ (h.gate r)

abbrev compactTotal (h : Bound X a b) := totals _ (compactLow r h)

lemma totals_congr {D : Type*} [Category* D] [Abelian D]
    {A B : J ⥤ Bichain D} {m : Low A} {n : Low B} (e : A = B) :
    totals A m = totals B n := by subst B; rfl

/-- Diagram isomorphism with compact vertex. Definition:
under the tautological equalities of compact *bicomplex* and
of compact vertex, the canonical interchange. In particular
ordinary projection (by `switch_π`); gives the triangle
convention through this isomorphism. -/
def compactIso (h : Bound X a b) :
    compactTotal r h ≅ atCap (localizationTriangle r h none) :=
  eqToIso (totals_congr (capGrid_eq r X).symm) ≪≫
    interchange _ (h.gate r) ≪≫
    eqToIso (atCap_eq _ (localizationDiagram r h none)).symm

end Compatible

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
