module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP.Nakayama

/-!
# Recovering all arrows simultaneously: tautological family

`Book` -- the category of bounded inputs (of fixed diagram shape),
`Book.taut` -- its tautological family.

To use:

* Take P = Good S (finite admissible) or P = latticeCoeff (lattice).
  We have `Range` with strictness on SESs in either case.
* Recover at the input `slots _ I ⋙ Book.taut I P`.
  (Use `taut_bound`, `taut_small` or `taut_integral`, and reindex.)
* Then `Reads.all` etc give recovery of arrows and boundaries over
  the **entire** Book. This file checks that at an object the
  recovered datum indeed corresponds to the localization diagram
  of that input. And any SES (ordinary short exactness on all terms)
  gives a panel satisfying CoeffSES -- thus `CoeffSES.loc` etc apply.
* Includes diagrams of single coefficients (`pinned`, use column 0).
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

variable {p : Nat.Primes}

/-- Lattice coefficients. -/
def IntegralInput (X : Inputs K S ℤ_[p] J) : Prop :=
  ∀ j i, latticeCoeff p _ ((X.obj j).X i)

lemma IntegralInput.reindex {X : Inputs K S ℤ_[p] J} (h : IntegralInput X)
    (u : I ⥤ J) : IntegralInput (u ⋙ X) :=
  fun i ↦ h (u.obj i)


abbrev Domain (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes)
    (R : Type) [CommRing R] := CRep R (GalS K S)

/-- Short exact on underlying modules. -/
def ShortSeq {X Y Z : Domain K S R} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g

/-- Admits zero and strict SESs. -/
structure Range (P : Domain K S R → Prop) : Prop where
  empty : P (blank K S R)
  strict {X Y Z} (x : P X) (y : P Y) (z : P Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ShortSeq f g) : CRep.StrictSES f g

lemma good_range : Range (fun M : Domain K S R ↦ Good S M) where
  empty := blank_good
  strict _ y z _ _ h :=
    have := y.1
    have := z.1
    .of_discrete h.1 h.2.1 h.2.2

lemma blank_lattice : latticeCoeff p _ (blank K S ℤ_[p]) := by
  unfold latticeCoeff blank
  exact ⟨inferInstance, inferInstance, inferInstance⟩

lemma lattice_range : Range (fun M : Domain K S ℤ_[p] ↦ latticeCoeff p _ M) where
  empty := blank_lattice
  strict {X Y Z} x y z f g h := by
    obtain ⟨_,_,_⟩ := x
    obtain ⟨_,_,_⟩ := y
    obtain ⟨_,_,_⟩ := z
    have := FGP.compact p X
    have := FGP.t2Space p Y
    obtain ⟨s,e⟩ := Module.projective_lifting_property g.hom LinearMap.id h.2.2
    exact ⟨h.1, h.2.1, (f.cont.isClosedEmbedding h.1).isEmbedding.isInducing,
      ⟨⟨s, IsModuleTopology.continuous_of_linearMap s⟩, DFunLike.congr_fun e⟩⟩

/-- All coefficient diagrams, with pointwise strict bounds. -/
structure Book (I : Type*) [Category* I] (P : Domain K S R → Prop) where
  diagram : Inputs K S R I
  low : I → ℤ
  high : I → ℤ
  bound : Bound diagram low high
  mem (i : I) (n : ℤ) : P ((diagram.obj i).X n)

namespace Book

variable {P : Domain K S R → Prop}

instance : Category (Book I P) where
  Hom x y := x.diagram ⟶ y.diagram
  id _ := 𝟙 _
  comp g f := g ≫ f

variable (I P)

def diagramFun : Book I P ⥤ Inputs K S R I where
  obj x := x.diagram
  map f := f

/-- Tautological coefficient family. -/
def taut : Inputs K S R (Book I P × I) :=
  Functor.uncurry.obj (diagramFun I P)

lemma taut_bound :
    Bound (taut I P) (fun z ↦ z.1.low z.2) (fun z ↦ z.1.high z.2) :=
  fun z ↦ z.1.bound z.2

variable (K S R) in
lemma taut_small : SmallInput (taut I (fun M : Domain K S R ↦ Good S M)) :=
  fun z ↦ z.1.mem z.2

variable (K S p) in
lemma taut_integral : IntegralInput (taut I (fun M : Domain K S ℤ_[p] ↦ latticeCoeff p _ M)) :=
  fun z ↦ z.1.mem z.2


variable {I P} {x y z : Book I P}

abbrev arrow (f : x ⟶ y) : x.diagram ⟶ y.diagram := f

lemma at_i (f : x ⟶ y) (i : I) :
    (taut I P).map (Prod.mkHom f (𝟙 i)) = (arrow f).app i := by
  change (arrow f).app i ≫ y.diagram.map (𝟙 i) = _
  rw [y.diagram.map_id, Category.comp_id]

lemma at_x (x : Book I P) :
    Prod.sectR x I ⋙ taut I P = x.diagram := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Category.id_comp _


section

variable (r : Ref K) (o : Option ℤ)

private lemma eq_diag {X Y : Inputs K S R I} {u v : I → ℤ}
    (b : Bound X u v) (c : Bound Y u v) (e : X = Y) :
    localizationDiagram r b o = localizationDiagram r c o := by
  subst Y; rfl

lemma obj_loc (x : Book I P) :
    (family (localizationDiagram r (taut_bound I P) o)).obj x =
      (pack _ _).obj (localizationDiagram r x.bound o) := by
  rw [family_loc_obj]

lemma obj_tri (x : Book I P) :
    (family (localizationTriangle r (taut_bound I P) o)).obj x =
      (pack _ _).obj (localizationTriangle r x.bound o) := by
  rw [family_tri_obj]

end

variable (q : Range P)
  {F G H : I ⥤ Domain K S R}

/-- Include diagrams of single coefficients by pinning. -/
def pinned (h : ∀ i, P (F.obj i)) : Book I P :=
  ⟨pin F, _, _, pin_bound F, pin_prop F q.empty h⟩

lemma quiet_other (h : ∀ i, P (F.obj i)) (i : I) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (((pinned q h).diagram.obj i).X n) :=
  pin_bound F i n (show n < 0 ∨ 0 < n by omega)

variable (I) in
def null : Book I P :=
  pinned (F := (Functor.const I).obj (blank K S R)) q (fun _ ↦ q.empty)

lemma null_quiet (i : I) (n : ℤ) :
    Subsingleton (((null I q).diagram.obj i).X n) := by
  by_cases hn : n = 0
  · subst n; exact inferInstanceAs (Subsingleton Unit)
  · exact quiet_other q _ i hn


variable (f : x ⟶ y) (g : y ⟶ z)

/-- A SES of diagrams of coefficient complexes. -/
def Short : Prop :=
  ∀ (i : I) (n : ℤ), ShortSeq (((arrow f).app i).f n) (((arrow g).app i).f n)

include q in
lemma strict (h : Short f g) (i : I) (n : ℤ) :
    CRep.StrictSES (((arrow f).app i).f n) (((arrow g).app i).f n) :=
  q.strict (x.mem i n) (y.mem i n) (z.mem i n) _ _ (h i n)


/-- Any coefficient SES gives a panel. -/
def panel (h : Short f g) : Panel (Book I P) x z where
  B := y
  Z := null I q
  i := f
  p := g
  l := (0 : x.diagram ⟶ _)
  b := (0 : _ ⟶ z.diagram)
  w := by
    change arrow f ≫ arrow g = 0 ≫ (0 : (null I q).diagram ⟶ z.diagram)
    rw [zero_comp]
    exact NatTrans.ext (funext fun i ↦ hom_ext _ _ fun n ↦ (strict q _ _ h i n).zero)

lemma panel_ses (h : Short f g) (o : Option ℤ) :
    (panel q f g h).CoeffSES (taut I P) o := by
  intro i n _
  rw [at_i, at_i]
  exact ⟨null_quiet q i n, strict q f g h i n⟩

variable (hf : ∀ i, P (F.obj i)) (hg : ∀ i, P (G.obj i)) (hh : ∀ i, P (H.obj i))

def pointMap (u : F ⟶ G) (n : ℤ) : point F n ⟶ point G n :=
  if h : n = 0 then h.symm ▸ u else 0

/-- Every arrow between diagrams of coefficients appears. -/
def pinnedMap (u : F ⟶ G) : pinned q hf ⟶ pinned q hg :=
  show pin F ⟶ pin G from {
    app i := {
      f n := (pointMap u n).app i
      comm' _ _ _ := by
        change _ ≫ 0 = 0 ≫ _
        erw [comp_zero, zero_comp]
    }
    naturality _ _ a := hom_ext _ _ (fun n ↦ (pointMap u n).naturality a)
  }

lemma pinnedMap_zero (u : F ⟶ G) (i : I) :
    ((arrow (pinnedMap q hf hg u)).app i).f 0 = u.app i :=
  rfl


/-- And every SES. -/
lemma pinnedShort {u : F ⟶ G} {v : G ⟶ H} (h : ∀ i, ShortSeq (u.app i) (v.app i)) :
    Short (pinnedMap q hf hg u) (pinnedMap q hg hh v) := by
  intro i n
  by_cases hn : n = 0
  · subst n; exact h i
  · have a := quiet_other q hf i hn
    have b := quiet_other q hg i hn
    have c := quiet_other q hh i hn
    exact ⟨fun _ _ _ ↦ a.elim ..,
      fun _ ↦ ⟨fun _ ↦ ⟨0,b.elim ..⟩, fun _ ↦ c.elim ..⟩, fun _ ↦ ⟨0,c.elim ..⟩⟩

end Book

lemma pin_integral (F : I ⥤ Domain K S ℤ_[p])
    (h : ∀ i, latticeCoeff p _ (F.obj i)) :
    IntegralInput (pin F) :=
  pin_prop F blank_lattice h

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
