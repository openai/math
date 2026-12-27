module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Receive

/-!
# Localization on the list

Instantiate the recovery theorem to retrieve the localization diagram
of a bounded input in the sense of Replay. This lets one consume a
single pinned answer in particular by:

* `Reads.triangle` to retrieve also the whole triangle,
* `Reads.all`, `Reads.allTri` (from a shelf retrieval) to
  simultaneously retrieve arrows and SES boundaries,
* wired analogues from the captured diagram itself (finite case).

We present this with the input interface of Replay. In the
`none` tag one of course retrieves the compact diagram (total
of compact cochains, directly by definition of `ground`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open BSD.Common BSD.SharedCat Replay Engine Cascade Layers BSDSpec.Laurent.Layers Unwire
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {J : Type*} [Category.{0} J] {R : Type} [CommRing R]

lemma feed_const {E D : Type*} [Category* E] [Preadditive E] [Category* D] [Abelian D]
    [HasFiniteBiproducts D]
    (A : Engine E D) (x : J ⥤ Bd E) :
    feed ((Functor.const J).obj A) x = x ⋙ A.run := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change (runStep (𝟙 A)).app (x.obj i) ≫ A.run.map (x.map f) =
    𝟙 _ ≫ A.run.map (x.map f) ≫ 𝟙 _
  rw [runStep_id, NatTrans.id_app, Category.comp_id]

lemma compact_feed (r : Ref K) (x : J ⥤ Bd (Domain K S R)) :
    feed (ground R r (S := S) none) x = x ⋙ (compact S R r).run :=
  feed_const ..

variable {X : Inputs K S R J} {u v : J → ℤ} (b : Bound X u v)

theorem coeff_zero (M : Domain K S R) (h : Subsingleton M) : IsZero M :=
  (IsZero.iff_id_eq_zero _).mpr (CRep.hom_ext fun _ => h.elim ..)

/-- Insert boundedness proofs. -/
def clip : J ⥤ Bd (Domain K S R) :=
  (strictlyBoundedProp _).lift X fun j =>
    ⟨u j, v j,
      (isStrictlyGE_iff _ _).mpr (fun i h => coeff_zero _ (b j i (.inl h))),
      (isStrictlyLE_iff _ _).mpr (fun i h => coeff_zero _ (b j i (.inr h)))⟩

section

variable (P : ObjectProperty (Domain K S R)) (h : ∀ j i, P ((X.obj j).X i))

theorem quiet (x : P.FullSubcategory) (hz : Subsingleton x.obj) : IsZero x :=
  (IsZero.iff_id_eq_zero _).mpr (ObjectProperty.hom_ext _
    ((IsZero.iff_id_eq_zero _).mp (coeff_zero x.obj hz)))

/-- Also mark coefficients. -/
def mold : J ⥤ Bd P.FullSubcategory where
  obj j := ⟨{
    X i := ⟨_, h j i⟩
    d i k := ⟨(X.obj j).d i k⟩
    shape i k hi := ObjectProperty.hom_ext _ ((X.obj j).shape i k hi)
    d_comp_d' _ _ _ _ _ := ObjectProperty.hom_ext _ ((X.obj j).d_comp_d ..)
  }, u j, v j,
      (isStrictlyGE_iff _ _).mpr (fun i hi => quiet _ _ (b j i (.inl hi))),
      (isStrictlyLE_iff _ _).mpr (fun i hi => quiet _ _ (b j i (.inr hi)))⟩
  map f := ⟨{
    f i := ⟨(X.map f).f i⟩
    comm' _ _ _ := ObjectProperty.hom_ext _ ((X.map f).comm ..)
  }⟩
  map_id j := ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
    ObjectProperty.hom_ext _ (congrArg (fun f => f.f i) (X.map_id j)))
  map_comp f g := ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
    ObjectProperty.hom_ext _ (congrArg (fun e => e.f i) (X.map_comp f g)))

lemma mold_clip : mold b P h ⋙ Bd.map P.ι = clip b := rfl

end

variable (r : Ref K)

private lemma across_step {i j : Arms K S} {M N : Domain K S R} (f : M ⟶ N) (g : i ⟶ j) :
    CRep.map (placeMap r g) (across r f g) =
      (((band S R r).map g).app M) ≫ (arm R r j).F.map f :=
  CRep.map_comp _ (across r (𝟙 M) g) (ContinuousMonoidHom.id _) (f.res (placeInto r j))

private lemma bi_arrow {i j : J × Arms K S} (f : i ⟶ j) :
    ((sendGrid _ _).obj (actual r X)).map f =
      (biMap ((band S R r).map f.2).nt).app (X.obj i.1) ≫ (arm R r j.2).bi.map (X.map f.1) :=
  HomologicalComplex.hom_ext _ _ fun n => across_step r ((X.map f.1).f n) f.2

def listenAll (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes) (J : Type*) [Category.{0} J] :
    Tag (J × Arms K S) K S := some (CategoryTheory.Prod.snd ..)

abbrev fan {C : Type*} [Category* C] (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes) (x : J ⥤ C) := CategoryTheory.Prod.fst J (Arms K S) ⋙ x

private lemma fan_arrow {i j : J × Arms K S} (f : i ⟶ j) :
    (localizationDiagram r b none).map f =
      (feed (ground R r (listenAll K S J)) (fan K S (clip b))).map f := by
  let U := (biMap ((band S R r).map f.2).nt).app (X.obj i.1)
  let V := (arm R r j.2).bi.map (X.map f.1)
  have : ∀ j, CochainLower (X.obj j) := fun j => inferInstanceAs
    (CochainLower ((clip b).obj j).obj)
  exact (congrArg Bichain.map (show U ≫ V = _ from (bi_arrow r f).symm)).symm.trans
    (Bichain.map_comp U V)

/-- Identity with the ordinary localization diagrams of Replay. -/
theorem loc_feed :
    localizationDiagram r b none = feed (ground R r (listenAll K S J)) (fan K S (clip b)) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  exact (fan_arrow b r f).trans
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

variable {D : Type 1} [LargeCategory D] [Abelian D]
  {W : Modules ℤ ⥤ D} [W.Additive]

lemma Pins.readsPost {T} (h : Pins W T (localizationDiagram r b none)) :
    ReadsPost r b none (forgetAb R ⋙ W) T.diag :=
  h.wired

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma Pins.reads [FinitePast J] {T} (h : Pins W T (localizationDiagram r b none))
    (counts : Detects W) {Y} (k : Pins W T Y) : Reads r b none Y :=
  h.dq counts k

variable {r} {t : Almanac S r} {d : ℤ}
  {pg : Side (eRes S r) D} {e : Route (art S r W) pg}
  (s : Stage t (eRack S r) e d)
  (supply : t.Supply) (w : Style)

abbrev finiteList (h : SmallInput X) :=
  fan K S (mold b (gproperty K S R) h)

include supply

/-- Recovery from the recipe: in particular apply
`Pins.readsPost`, `Pins.reads`. -/
theorem finite_loc (h : SmallInput X) (l : Queue (J × Arms K S) K S)
    (keeps : Keeps t d l (finiteList b h))
    (ok : Allowed t w (listenAll K S J) (finiteList b h)) :
    Pins W (capture s (listenAll K S J) l w (finiteList b h))
      (localizationDiagram r b none) := by
  rw [loc_feed]
  exact receive _ s supply w _ l keeps ok

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
