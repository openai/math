module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Banner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.TriangleMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact

/-!
# The localization diagram itself

* `singleLoc`: the functor taking a coefficient to its localization diagram
  in ordinary cochains.
* `actual`: for a coefficient diagram of complexes, the localization bicomplex,
  on the **product** shape. By totalization, this gives localization also
  for diagrams of bounded complexes.

Totalization convention for compact support: take compact support fiber
**of** the above localization diagram of complexes. (So no sign conventions
for commuting fibers through totals are needed.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {J : Type*} [Category* J]

abbrev Arms (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :=
  Leg (SPlace K S)

/-- Profinite groups. -/
abbrev trunkPG (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :
    PG := ⟨GalS K S⟩

abbrev branchPG (v : SPlace K S) : PG :=
  ⟨GalAbs ((v : Place K).Completion)⟩

def groupAt : Arms K S → PG :=
  Leg.groups (trunkPG K S) branchPG

variable (r : Ref K)

def placeInto : (a : Arms K S) → groupAt a →ₜ* GalS K S :=
  Leg.root (trunkPG K S) branchPG (fun v => GalS.loc S r v.val)

def placeMap : {a b : Arms K S} → (a ⟶ b) → groupAt b →ₜ* groupAt a :=
  Leg.along (trunkPG K S) branchPG (fun v => GalS.loc S r v.val)

variable (S) in
def world : Scene (Arms K S) where
  grp := groupAt
  φ := placeMap r
  id _ := rfl
  comp f g := by cases f <;> cases g <;> rfl
  thin f g := by cases f <;> cases g <;> rfl


variable {M N : CRep R (GalS K S)} {a b : Arms K S}

def across (f : M ⟶ N) (g : a ⟶ b) :
    (M.res (placeInto r a)).res (placeMap r g) ⟶ N.res (placeInto r b) :=
  ⟨f.hom, fun h x ↦ by cases g <;> exact f.comm _ x, f.cont⟩

variable (S R) in
def singleBanner : CRep R (GalS K S) ⥤ Banner (world S r) R none where
  obj M := {
    obj a := M.res (placeInto r a)
    map g := across r (𝟙 M) g
    map_id _ _ := rfl
    map_comp _ _ _ := rfl
    good' _ h := nomatch h
  }
  map f := ⟨fun a ↦ f.res (placeInto r a), fun _ _ _ _ ↦ rfl⟩

variable (S R) in
/-- Ordinary localization diagram. -/
def singleLoc : CRep R (GalS K S) ⥤ ChDiagram (Arms K S) (Modules R) :=
  singleBanner S R r ⋙ Banner.cochainsFun _ _ _

lemma singleLoc_loc (v : SPlace K S) :
    ((singleLoc S R r).obj M).map (.loc v) = M.locAt r v := rfl

lemma singleLoc_map (f : M ⟶ N) (a : Arms K S) :
    ((singleLoc S R r).map f).app a = (f.res (placeInto r a)).cochains :=
  rfl


lemma standard_singleLoc :
    (standard _ R).loc ((singleLoc S R r).obj M) = M.locMap r :=
  rfl


lemma standard_compact_obj :
    ((standard _ R).inflate.obj ((singleLoc S R r).obj M)).obj
      ((Paths.of _).obj .compact) = M.compact r := by rfl

/-- Diagram type of coefficient complexes. -/
abbrev Inputs (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes)
    (R : Type) [CommRing R] (J : Type*) [Category* J] :=
  J ⥤ CochainComplex (CRep R (GalS K S)) ℤ

variable (S J) in
abbrev stage := (world S r).reindex (CategoryTheory.Prod.snd J _)

variable (X : Inputs K S R J)

/-- Finite discrete coefficients, admissible. -/
def SmallInput : Prop := ∀ j i, Good S ((X.obj j).X i)

def Allowed (s : Option (Finset Nat.Primes)) : Prop :=
  ∀ S', s = some S' → ∀ j i, Good S' ((X.obj j).X i)

variable {X} {s : Option (Finset Nat.Primes)}

lemma SmallInput.allow (h : SmallInput X) : Allowed X (some S) := by
  intro S' e
  cases e
  exact h

lemma always (X : Inputs K S R J) : Allowed X none :=
  fun _ e ↦ nomatch e

def flags (h : Allowed X s) (i : ℤ) : Banner (stage S J r) R s where
  obj z := ((X.obj z.1).X i).res (placeInto r z.2)
  map f := across r ((X.map f.1).f i) f.2
  map_id z x := by exact congrArg (fun f ↦ (f.f i).hom x) (X.map_id z.1)
  map_comp f g x := by rw [show (f ≫ g).1 = f.1 ≫ g.1 from rfl, X.map_comp]; rfl
  good' S' e z := h S' e z.1 i


def diff (h : Allowed X s) (i k : ℤ) : flags r h i ⟶ flags r h k :=
  ⟨fun z ↦ ((X.obj z.1).d i k).res (placeInto r z.2),
    fun _ _ f x ↦ congrArg (fun u ↦ u.hom x) ((X.map f.1).comm i k)⟩

/-- Input complex promoted to banners. -/
def parade (h : Allowed X s) :
    CochainComplex (Banner (stage S J r) R s) ℤ where
  X := flags r h
  d := diff r h
  shape i k n := Banner.ext fun z ↦
    congrArg (fun f ↦ f.res (placeInto r z.2)) ((X.obj z.1).shape i k n)
  d_comp_d' i k l _ _ := Banner.ext fun z ↦
    congrArg (fun f ↦ f.res (placeInto r z.2)) ((X.obj z.1).d_comp_d i k l)

variable (X)

/-- The actual localization bicomplex: ordinary cochains, with global
to local restrictions. -/
def actual : Grid (J × Arms K S) (Modules R) :=
  Loc (parade r (always X))

/-- Strict pointwise bounds. -/
def Bound (a b : J → ℤ) : Prop :=
  ∀ j i, i < a j ∨ b j < i → Subsingleton ((X.obj j).X i)

variable {X} {u v : J → ℤ}

lemma Bound.band (b : Bound X u v) (h : Allowed X s) :
    Band (u ∘ Prod.fst) (v ∘ Prod.fst) (parade r h) :=
  fun z ↦ b z.1

lemma Bound.gate (b : Bound X u v) :
    Gate (u ∘ Prod.fst) (actual r X) :=
  (b.band r (always X)).loc


/-! Formulae on every column; characterize the bicomplex used for totals. -/

abbrev col {D : Type*} [Category* D] [Preadditive D] (Y : Grid J D) (i : ℤ) :
    ChDiagram J D := (Y.X i).asFunctor

variable (X)

/-- Diagram of coefficient terms. -/
abbrev term (i : ℤ) := X ⋙ eval _ _ i

lemma actual_diff (i k : ℤ) (j : J) (a : Arms K S) :
    ((send _ _).map ((actual r X).d i k)).app (j,a) =
      (((X.obj j).d i k).res (placeInto r a)).cochains := by
  rfl

lemma actual_horiz (i : ℤ) {j j' : J} (f : j ⟶ j') (a : Arms K S) :
    (col (actual r X) i).map (Prod.mkHom f (𝟙 a)) =
      (((X.map f).f i).res (placeInto r a)).cochains := by
  rfl

lemma actual_vert (i : ℤ) (j : J) (g : a ⟶ b) :
    (col (actual r X) i).map (Prod.mkHom (𝟙 j) g) =
      ((singleLoc S R r).obj ((X.obj j).X i)).map g := by
  exact map_congr rfl (fun x ↦ congrArg (fun f ↦ (f.f i).hom x) (X.map_id j))


lemma ext₂ {L D : Type*} [Category* L] [Category* D] {F G : J ⥤ L ⥤ D}
    (h : ∀ j a, (F.obj j).obj a = (G.obj j).obj a)
    (h₁ : ∀ j {a b} (g : a ⟶ b),
      (F.obj j).map g = eqToHom (h j a) ≫ (G.obj j).map g ≫ eqToHom (h j b).symm)
    (h₂ : ∀ {j k} (f : j ⟶ k) a,
      (F.map f).app a = eqToHom (h j a) ≫ (G.map f).app a ≫ eqToHom (h k a).symm) :
    F = G := by
  refine CategoryTheory.Functor.ext
    (fun j ↦ CategoryTheory.Functor.ext (h j) (fun _ _ g ↦ h₁ j g))
    (fun j k f ↦ NatTrans.ext (funext fun a ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact h₂ f a

/-- Curried form on one column. -/
lemma actual_col_curry (i : ℤ) :
    Functor.curry.obj (col (actual r X) i) = term X i ⋙ singleLoc S R r := by
  refine ext₂ (fun _ _ ↦ rfl) (fun j _ _ g ↦ ?_) (fun f a ↦ ?_)
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact actual_vert ..
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact actual_horiz ..


lemma Palette.amplify_of_curry {V : Type} {D : Type*} [Category* D] [Abelian D]
    (P : Palette V D) {A : ChDiagram (J × Leg V) D} {B : J ⥤ ChDiagram (Leg V) D}
    (e : Functor.curry.obj A = B) :
    (P.amplify J).obj A = Functor.uncurry.obj (B ⋙ P.inflate) := by
  subst B
  rfl

lemma actual_col_amplify (i : ℤ) :
    ((standard _ R).amplify J).obj (col (actual r X) i) =
      Functor.uncurry.obj ((term X i ⋙ singleLoc S R r) ⋙ (standard _ R).inflate) :=
  Palette.amplify_of_curry _ (actual_col_curry r X i)


/-! Specialize the column statements to a diagram of single coefficients. -/

variable (K S R) in
/-- Zero coefficient. -/
def blank : CRep R (GalS K S) :=
  CRep.ofDiscrete (W := Unit) 1 (by simp)

lemma blank_good : Good S (blank K S R) := by
  unfold blank
  exact ⟨inferInstance, show Admissible S Unit by
    simpa only [Admissible, Nat.card_unique] using SupportedOn.one⟩

variable (F : J ⥤ CRep R (GalS K S))

def point (i : ℤ) : J ⥤ CRep R (GalS K S) :=
  if i = 0 then F else (Functor.const J).obj (blank K S R)

/-- Input concentrated in horizontal degree zero. -/
def pin : Inputs K S R J :=
  (send _ _).obj {
    X := point F
    d _ _ := 0
    shape _ _ _ := rfl
    d_comp_d' _ _ _ _ _ := zero_comp
  }

lemma pin_term_zero : term (pin F) 0 = F := by
  rfl

lemma pin_prop {P : CRep R (GalS K S) → Prop} (z : P (blank K S R))
    (h : ∀ j, P (F.obj j)) (j : J) (i : ℤ) :
    P (((pin F).obj j).X i) := by
  change P ((point F i).obj j)
  unfold point
  split
  · exact h j
  · exact z


lemma pin_bound : Bound (pin F) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro j i hi
  change i < 0 ∨ 0 < i at hi
  change Subsingleton ((point F i).obj j)
  rw [point, _root_.ite_eq_right (by omega : i ≠ 0)]
  exact inferInstanceAs (Subsingleton Unit)

lemma pin_small (h : ∀ j, Good S (F.obj j)) : SmallInput (pin F) :=
  pin_prop F (P := Good S) blank_good h

lemma pin_col_curry :
    Functor.curry.obj (col (actual r (pin F)) 0) = F ⋙ singleLoc S R r := by
  rw [actual_col_curry, pin_term_zero]

lemma pin_col_amplify :
    ((standard _ R).amplify J).obj (col (actual r (pin F)) 0) =
      Functor.uncurry.obj ((F ⋙ singleLoc S R r) ⋙ (standard _ R).inflate) :=
  Palette.amplify_of_curry _ (pin_col_curry r F)


section

variable {D E : Type*} [Category* D] [Abelian D] [Category* E] [Abelian E]
    {t : J → ℤ} {Y Z : Grid J D}

/-- Which derived diagram to read from a grid?
Use `none` for the total, `some i` for one column. -/
def project (g : Gate t Y) : Option ℤ → ChDiagram J D
  | none => g.collapse
  | some i => col Y i

lemma VMatch.project_dq (h : VMatch t Y Z) (o : Option ℤ) :
    DQRel (project h.left o) (project h.right o) :=
  match o with
  | none => h.collapse
  | some i => h.col i

lemma VMatch.projectPost (g : Gate t Y) (W : D ⥤ E) [W.Additive]
    {Z : Grid J E} (h : VMatch t ((postGrid J W).obj Y) Z) (o : Option ℤ) :
    DQRel (project g o ⋙ Palette.star W) (project h.right o) :=
  match o with
  | none => h.collapsePost g W
  | some i => h.col i

end

variable {X}

/-- The ordinary localization diagram, total or column. -/
abbrev localizationDiagram (b : Bound X u v) : Option ℤ →
    ChDiagram (J × Arms K S) (Modules R) :=
  project (b.gate r)

/-- Including the localization triangle. -/
abbrev localizationTriangle (b : Bound X u v) (o : Option ℤ) :
    ChDiagram (J × Tri (SPlace K S)) (Modules R) :=
  ((standard _ R).amplify J).obj (localizationDiagram r b o)

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
