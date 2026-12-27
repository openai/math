module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Archive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES

/-!
# Families of localization diagrams

For fixed diagram shape I we have the actual localization-complex
diagram for any bounded input of shape I. Consider families
of these inputs indexed by T. The actual localization diagrams
then themselves form a diagram `family` over T.
The values are complexes of diagrams of shape I × Arms, or I × Tri
when we include also the localization triangle.

Thus we have the actual archive. Boundaries valid on all coefficient SESs
by the exactness lemmas here.

`Reads`, `ReadsPost`: a recovered complex includes recovery
of the triangle; from a shelf recovery we have simultaneous recovery.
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
  {I T : Type*} [Category* I] [Category* T]

variable {L D : Type*} [Category* L] [Category* D] [Abelian D]

section

variable {X : Inputs K S R J} {u v : J → ℤ} (r : Ref K)
    (b : Bound X u v) (o : Option ℤ) (p : I ⥤ J)

include b in
lemma Bound.reindex : Bound (p ⋙ X) (u ∘ p.obj) (v ∘ p.obj) :=
  fun i ↦ b (p.obj i)

lemma SmallInput.reindex (h : SmallInput X) : SmallInput (p ⋙ X) :=
  fun i ↦ h (p.obj i)


/-- Reindex coefficients: the localization diagram reindexes as well. -/
lemma loc_reindex :
    localizationDiagram r (b.reindex p) o =
      p.prod (𝟭 _) ⋙ localizationDiagram r b o := by
  cases o <;> rfl

omit [Abelian D] in
lemma curry_reindex (G : J × L ⥤ D) :
    Functor.curry.obj (p.prod (𝟭 _) ⋙ G) = p ⋙ Functor.curry.obj G := by
  refine ext₂ (fun _ _ ↦ rfl) ?_ ?_
  · intro i _ _ f
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    change G.map (Prod.mkHom (p.map (𝟙 i)) f) = G.map (Prod.mkHom (𝟙 _) f)
    rw [p.map_id]
  · intro _ _ f a
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

lemma Palette.amplify_reindex {V : Type} (H : Palette V D)
    (G : ChDiagram (J × Leg V) D) :
    (H.amplify I).obj (p.prod (𝟭 _) ⋙ G) =
      p.prod (𝟭 _) ⋙ (H.amplify J).obj G := by
  rw [H.amplify_of_curry (curry_reindex p G)]
  rfl


lemma tri_reindex :
    localizationTriangle r (b.reindex p) o =
      p.prod (𝟭 _) ⋙ localizationTriangle r b o := by
  rw [localizationTriangle, loc_reindex, Palette.amplify_reindex]

end


variable (T I L) in
def scan : T ⥤ I × L ⥤ ((T × I) × L) :=
  Functor.curry.obj {
    obj z := ((z.1,z.2.1),z.2.2)
    map f := Prod.mkHom (Prod.mkHom f.1 f.2.1) f.2.2
  }

/-- Reading a family indexed by T, with values complexes of
diagrams of shape I × L. -/
def family (A : ChDiagram ((T × I) × L) D) :
    ChDiagram T (I × L ⥤ D) :=
  (view (scan I T L) D).obj A

section

variable {X : Inputs K S R (T × I)} {u v : (T × I) → ℤ} (r : Ref K)
    (b : Bound X u v) (o : Option ℤ) (x : T)

lemma family_loc_obj :
    (family (localizationDiagram r b o)).obj x =
      (pack _ _).obj (localizationDiagram r (b.reindex (Prod.sectR x I)) o) := by
  rw [loc_reindex]
  rfl

lemma family_tri_obj :
    (family (localizationTriangle r b o)).obj x =
      (pack _ _).obj (localizationTriangle r (b.reindex (Prod.sectR x I)) o) := by
  rw [tri_reindex]
  rfl

end


def Tests : Option ℤ → ℤ → Prop
  | none => fun _ ↦ True
  | some i => (i = ·)

namespace Panel

attribute [local instance] Abelian.hasFiniteBiproducts

variable {x y : T}

/-- Check SES on every relevant column. -/
lemma project_ses {a : J → ℤ} {Y : Grid J D} (g : Gate a Y)
    (o : Option ℤ) (s : Panel T x y) (p : T ⥤ J)
    (h : ∀ n, Tests o n → s.SES (p ⋙ col Y n)) :
    s.SES (p ⋙ project g o) := by
  cases o with
  | some i => exact h i rfl
  | none =>
    let F := (sendGrid J D).obj Y
    have := g.lower
    constructor
    · let X := F.obj (p.obj s.Z)
      change IsZero X.tot
      have z : 𝟙 X = 0 := by
        refine hom_ext _ _ (fun i ↦ (h i trivial).1.eq_of_src ..)
      rw [IsZero.iff_id_eq_zero, ← Bichain.map_id, z, Bichain.map_zero]
    · exact Bichain.mapSES (f := F.map (p.map s.i)) (g := F.map (p.map s.p))
        (IsSES.of_f fun i ↦ (h i trivial).2)


def GoodFamily (s : Panel T x y) (A : ChDiagram ((T × I) × L) D) : Prop :=
  ∀ i, s.SES (glimpse (scan I T L) i ⋙ A)

variable {s : Panel T x y} {A : ChDiagram ((T × I) × L) D}

lemma GoodFamily.ses (h : s.GoodFamily A) : s.SES (family A) :=
  view_SES _ _ _ h

lemma GoodFamily.valid (h : s.GoodFamily A) :
    ((archive (family A)).boundary s).Valid :=
  archive_boundary_valid _ s h.ses


/-- Including after exact wire. -/
lemma GoodFamily.post (h : s.GoodFamily A) {E : Type*} [Category* E] [Abelian E]
    (W : D ⥤ E) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W] :
    s.GoodFamily (A ⋙ Palette.star W) :=
  fun i ↦ ⟨(Palette.star W).map_isZero (h i).1, IsSES.of_f fun n ↦ ((h i).2.f n).map W⟩

lemma GoodFamily.amplify {V : Type} {M : ChDiagram ((T × I) × Leg V) (Modules R)}
    (h : s.GoodFamily M) :
    s.GoodFamily (((Replay.standard V R).amplify (T × I)).obj M) :=
  fun (i,t) ↦ ⟨standard_amplify_zero M (x := (s.Z,i)) (fun v ↦ (h (i,v)).1) t,
    standard_amplify_ses M
      (Prod.mkHom s.i (𝟙 i)) (Prod.mkHom s.p (𝟙 i)) (fun v ↦ (h (i,v)).2) t⟩

variable {X : Inputs K S R (T × I)} {u v : (T × I) → ℤ} (r : Ref K)
    (b : Bound X u v) {o : Option ℤ}

/-- A coefficient SES. (The strictness conditions are automatic on
finite and lattice inputs.) For column mode, required only in that column. -/
def CoeffSES (s : Panel T x y) (X : Inputs K S R (T × I)) (o : Option ℤ) : Prop :=
  ∀ i n, Tests o n →
    Subsingleton ((X.obj (s.Z,i)).X n) ∧
    CRep.StrictSES ((X.map (Prod.mkHom s.i (𝟙 i))).f n)
      ((X.map (Prod.mkHom s.p (𝟙 i))).f n)


lemma CoeffSES.loc (h : s.CoeffSES X o) :
    s.GoodFamily (localizationDiagram r b o) := by
  rintro ⟨i,j⟩
  apply project_ses (b.gate r)
  intro n hn
  obtain ⟨z,m⟩ := h i n hn
  have hz : IsZero (((X.obj (s.Z,i)).X n).res (placeInto r j)) :=
    (IsZero.iff_id_eq_zero _).mpr (CRep.hom_ext fun _ ↦ z.elim ..)
  exact ⟨(CRep.cochainsFunctor _ _).map_isZero hz, (m.res (placeInto r j)).cochains⟩

lemma CoeffSES.tri (h : s.CoeffSES X o) :
    s.GoodFamily (localizationTriangle r b o) :=
  (h.loc r b).amplify

end Panel

section

variable {X : Inputs K S R J} {u v : J → ℤ} (r : Ref K)
    (b : Bound X u v) (o : Option ℤ) (W : Modules R ⥤ D) [W.Additive]

/-- A recovered ordinary localization diagram. -/
def Reads (Y : ChDiagram (J × Arms K S) (Modules R)) : Prop :=
  DQRel (localizationDiagram r b o) Y

/-- A recovered wired localization diagram. -/
def ReadsPost (Y : ChDiagram (J × Arms K S) D) : Prop :=
  DQRel (localizationDiagram r b o ⋙ Palette.star W) Y


lemma VMatch.reads {Y : Grid (J × Arms K S) (Modules R)}
    (h : VMatch (u ∘ Prod.fst) (actual r X) Y) :
    Reads r b o (project h.right o) :=
  h.project_dq o

lemma VMatch.readsPost {Y : Grid (J × Arms K S) D}
    (h : VMatch (u ∘ Prod.fst) ((postGrid _ W).obj (actual r X)) Y) :
    ReadsPost r b o W (project h.right o) :=
  h.projectPost (b.gate r) W o

variable {r b o W}

/-- Then we recover the whole triangle. -/
lemma Reads.triangle {Y : ChDiagram (J × Arms K S) (Modules R)}
    (h : Reads r b o Y) :
    DQRel (localizationTriangle r b o) (((standard _ R).amplify J).obj Y) :=
  Palette.amplify_dq _ h

lemma ReadsPost.triangle {Y : ChDiagram (J × Arms K S) D}
    (h : ReadsPost r b o W Y) (P : Palette (SPlace K S) D) :
    DQRel (localizationTriangle r b o ⋙ Palette.star W) ((P.amplify J).obj Y) :=
  Palette.realize _ P W h

end

/-! Shelf read-off. -/

abbrev slots (T I : Type*) [Category* T] [Category* I] :=
  (Shelf.proj T).prod (𝟭 I)

def Matches (A : ChDiagram ((T × I) × L) D) (Y : ChDiagram ((Shelf T × I) × L) D) :=
  Archive.Same (archive (family A)) (read (family Y))

lemma matches_of_dq {A : ChDiagram ((T × I) × L) D}
    {Y : ChDiagram ((Shelf T × I) × L) D}
    (h : DQRel ((slots T I).prod (𝟭 _) ⋙ A) Y) : Matches A Y :=
  simultaneous (view_dq (scan I (Shelf T) L) h)


variable {X : Inputs K S R (T × I)} {u v : (T × I) → ℤ}
    {r : Ref K} (b : Bound X u v) {o : Option ℤ}

section

variable {Y : ChDiagram ((Shelf T × I) × Arms K S) (Modules R)}

/-- Apply the recovery theorem at slots. Then we recover
the whole family *including morphisms and boundaries* simultaneously. -/
theorem Reads.all (h : Reads r (b.reindex (slots T I)) o Y) :
    Matches (localizationDiagram r b o) Y := by
  apply matches_of_dq
  rw [← loc_reindex]
  exact h

/-- Including after taking the whole localization triangle. -/
theorem Reads.allTri (h : Reads r (b.reindex (slots T I)) o Y) :
    Matches (localizationTriangle r b o)
      (((standard _ R).amplify (Shelf T × I)).obj Y) := by
  apply matches_of_dq
  rw [← tri_reindex]
  exact h.triangle

end


section

variable {Y : ChDiagram ((Shelf T × I) × Arms K S) D}
  {W : Modules R ⥤ D} [W.Additive]

theorem ReadsPost.all (h : ReadsPost r (b.reindex (slots T I)) o W Y) :
    Matches (localizationDiagram r b o ⋙ Palette.star W) Y := by
  apply matches_of_dq
  rw [← Functor.assoc, ← loc_reindex]
  exact h

theorem ReadsPost.allTri (h : ReadsPost r (b.reindex (slots T I)) o W Y)
    (P : Palette (SPlace K S) D) :
    Matches (localizationTriangle r b o ⋙ Palette.star W)
      ((P.amplify (Shelf T × I)).obj Y) := by
  apply matches_of_dq
  rw [← Functor.assoc, ← tri_reindex]
  exact h.triangle P

end

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
