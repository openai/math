import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import OAI.CategoryTheory.DG.BicategoryData.LaxFunctor

/-!
A system of restrictions produces adjoint graphs and cographs. Restriction acts by composition with
these arrows on either side.
-/

namespace OAI.CategoryTheory.DG.BicategoryData

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

variable {I J : Type*} {i j k l : I}

namespace LaxFunctor

variable {C : BicategoryStruct I} {D : BicategoryStruct J} {f : I → J} (F : LaxFunctor C D f)

/-- The lax functor has invertible comparisons at this middle index. -/
structure StrongAt (j : I) : Prop where
  unit : IsIso (F.unit j)
  cmp {i k : I} (x : C.hom i j) (y : C.hom j k) : IsIso (F.cmp x y)

lemma cmp_left_iso (x : C.hom i j) [IsIso (F.unit i)] :
    IsIso (F.cmp (C.unit i) x) := by
  have h := congrArg IsIso (F.left x)
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact h.mpr inferInstance

lemma cmp_iso_iff {x x' : C.hom i j} {y y' : C.hom j k}
    (a : x ≅ x') (b : y ≅ y') : IsIso (F.cmp x y) ↔ IsIso (F.cmp x' y') := by
  have h := congrArg IsIso (F.naturality a.hom b.hom)
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact h.symm.to_iff

lemma cmp_iso_reassoc (x : C.hom i j) (y : C.hom j k) (z : C.hom k l) (h : F.StrongAt j) :
    IsIso (F.cmp (C.compose x y) z) ↔ IsIso ((D.prepend (F.obj x)).map (F.cmp y z)) := by
  have := h.cmp x y
  have := h.cmp x (C.compose y z)
  have p := congrArg IsIso (F.assoc x y z)
  rw [isIso_comp_left_iff, isIso_comp_right_iff, isIso_comp_left_iff, isIso_comp_right_iff] at p
  exact p.to_iff

lemma strongAt_retract (h : F.StrongAt j)
    (x : C.hom i j) (y : C.hom j i) (r : C.compose x y ≅ C.unit i)
    (u : IsIso (F.unit i))
    (c : ∀ k, (D.prepend (k := k) (F.obj x)).ReflectsIsomorphisms) :
    F.StrongAt i := by
  refine ⟨u, ?_⟩
  intro m n a b
  have w : IsIso (F.cmp y b) := by
    have := c (f n)
    rw [← isIso_iff_of_reflects_iso _ (D.prepend (F.obj x)),
      ← F.cmp_iso_reassoc _ _ _ h, F.cmp_iso_iff r (Iso.refl b)]
    exact F.cmp_left_iso b
  let e : C.compose (C.compose a x) y ≅ a :=
    C.assoc a x y ≪≫ C.mapIso (Iso.refl a) r ≪≫ C.right a
  rw [← F.cmp_iso_iff e (Iso.refl b), F.cmp_iso_reassoc _ _ _ h]
  infer_instance

end LaxFunctor

namespace Adj

def identity (C : BicategoryData I) (i : I) : Adj C (C.unit i) (C.unit i) :=
  .ofAdj (Bicategory.Adjunction.id (C.node i))

variable {C : BicategoryData I} {x : C.hom i j} {y : C.hom j i} (a : Adj C x y)

def appendHomEquiv (p : C.hom k i) (q : C.hom k j) :
    (C.compose p x ⟶ q) ≃ (p ⟶ C.compose q y) :=
  a.toAdj.homEquiv₂ (g := C.edge p) (h := C.edge q)

@[reassoc]
lemma appendHomEquiv_apply (p : C.hom k i) (q : C.hom k j) (f : C.compose p x ⟶ q) :
    a.appendHomEquiv p q f =
      (C.right p).inv ≫ C.map (𝟙 p) a.unit ≫
        (C.assoc p x y).inv ≫ C.map f (𝟙 y) := rfl

@[reassoc]
lemma appendHomEquiv_symm (p : C.hom k i) (q : C.hom k j) (g : p ⟶ C.compose q y) :
    (a.appendHomEquiv p q).symm g =
      C.map g (𝟙 x) ≫ (C.assoc q y x).hom ≫ C.map (𝟙 q) a.counit ≫ (C.right q).hom := rfl

def appendAdj (k : I) : (C.append (i := k) x) ⊣ C.append y :=
  Adjunction.mkOfHomEquiv {
    homEquiv := a.appendHomEquiv
    homEquiv_naturality_left_symm f g := by
      erw [appendHomEquiv_symm, appendHomEquiv_symm, C.map_comp_left_assoc]
      rfl
    homEquiv_naturality_right f g := by
      erw [appendHomEquiv_apply, appendHomEquiv_apply_assoc, C.map_comp_left]
      rfl }

@[reassoc]
lemma appendAdj_unit (p : C.hom k i) :
    (a.appendAdj k).unit.app p =
      (C.right p).inv ≫ C.map (𝟙 p) a.unit ≫ (C.assoc p x y).inv := by
  change a.appendHomEquiv p _ (𝟙 _) = _
  rw [appendHomEquiv_apply, C.map_id, Category.comp_id]

def prependHomEquiv (p : C.hom i k) (q : C.hom j k) :
    (C.compose y p ⟶ q) ≃ (p ⟶ C.compose x q) :=
  (a.toAdj.homEquiv₁ (g := C.edge p) (h := C.edge q)).symm

@[reassoc]
lemma prependHomEquiv_apply (p : C.hom i k) (q : C.hom j k) (f : C.compose y p ⟶ q) :
    a.prependHomEquiv p q f =
      (C.left p).inv ≫ C.map a.unit (𝟙 p) ≫ (C.assoc x y p).hom ≫ C.map (𝟙 x) f := rfl

@[reassoc]
lemma prependHomEquiv_symm (p : C.hom i k) (q : C.hom j k) (g : p ⟶ C.compose x q) :
    (a.prependHomEquiv p q).symm g =
      C.map (𝟙 y) g ≫ (C.assoc y x q).inv ≫ C.map a.counit (𝟙 q) ≫ (C.left q).hom := rfl

def prependAdj (k : I) : C.prepend (k := k) y ⊣ C.prepend x :=
  Adjunction.mkOfHomEquiv {
    homEquiv := a.prependHomEquiv
    homEquiv_naturality_left_symm f g := by
      erw [prependHomEquiv_symm, prependHomEquiv_symm, C.map_comp_right_assoc]
      rfl
    homEquiv_naturality_right f g := by
      erw [prependHomEquiv_apply, prependHomEquiv_apply_assoc, C.map_comp_right]
      rfl }

@[reassoc]
lemma prependAdj_unit (p : C.hom i k) :
    (a.prependAdj k).unit.app p =
      (C.left p).inv ≫ C.map a.unit (𝟙 p) ≫ (C.assoc x y p).hom := by
  change a.prependHomEquiv p _ (𝟙 _) = _
  rw [prependHomEquiv_apply, C.map_id, Category.comp_id]

end Adj

/-- A slot, with source and target, for a family of restrictions. -/
structure VerticalArrow (V : I → I → Type*) where
  src : I
  tgt : I
  arrow : V src tgt

variable {V : I → I → Type*}

abbrev verticalArrow (f : V i j) : VerticalArrow V := ⟨i, j, f⟩

structure RestrictionSystem (C : BicategoryData I) (V : I → I → Type*) where
  id (i : I) : V i i
  lax : LaxFunctor (C.reindex (VerticalArrow.tgt (V := V))) C (VerticalArrow.src (V := V))
  strongAt (i : I) : lax.StrongAt (verticalArrow (id i))
  idResIso (i j : I) : 𝟭 _ ≅ lax.functor (verticalArrow (id i)) (verticalArrow (id j))

namespace RestrictionSystem

variable {C : BicategoryData I} (R : RestrictionSystem C V)
  {i' j' k' : I}

abbrev res (f : V i i') (g : V j j') : C.hom i' j' ⥤ C.hom i j :=
  R.lax.functor (verticalArrow f) (verticalArrow g)

abbrev unit (f : V i i') : C.unit i ⟶ (R.res f f).obj (C.unit i') :=
  R.lax.unit (verticalArrow f)

abbrev cmp (f : V i i') (g : V j j') (h : V k k')
    (x : C.hom i' j') (y : C.hom j' k') :
    C.compose ((R.res f g).obj x) ((R.res g h).obj y) ⟶
      (R.res f h).obj (C.compose x y) :=
  R.lax.cmp (i := verticalArrow f) (j := verticalArrow g) (k := verticalArrow h) x y

abbrev idResApp (x : C.hom i j) : x ≅ (R.res (R.id i) (R.id j)).obj x :=
  (R.idResIso i j).app x

@[reassoc]
lemma idResApp_nat {x y : C.hom i j} (a : x ⟶ y) :
    a ≫ (R.idResApp y).hom =
      (R.idResApp x).hom ≫ (R.res (R.id i) (R.id j)).map a :=
  (R.idResIso i j).hom.naturality a

@[reassoc]
lemma naturality (f : V i i') (g : V j j') (h : V k k')
    {x x' : C.hom i' j'} {y y' : C.hom j' k'} (a : x ⟶ x') (b : y ⟶ y') :
    C.map ((R.res f g).map a) ((R.res g h).map b) ≫ R.cmp f g h x' y' =
      R.cmp f g h x y ≫ (R.res f h).map (C.map a b) :=
  R.lax.naturality (i := verticalArrow f) (j := verticalArrow g) (k := verticalArrow h) a b

lemma unit_iso (i : I) : IsIso (R.unit (R.id i)) :=
  (R.strongAt i).unit

lemma cmp_iso (f : V i i') (g : V j j') (x : C.hom i' k) (y : C.hom k j') :
    IsIso (R.cmp f (R.id k) g x y) :=
  (R.strongAt k).cmp (i := verticalArrow f) (k := verticalArrow g) x y

attribute [local instance] unit_iso cmp_iso

abbrev graph (f : V i j) : C.hom i j :=
  (R.res f (R.id j)).obj (C.unit j)

abbrev cograph (f : V i j) : C.hom j i :=
  (R.res (R.id j) f).obj (C.unit j)

/-- Graph adjunction. In the deck on slots, map the identity adjunction between the two copies
of the target. -/
def adj (f : V i j) : Adj C (R.graph f) (R.cograph f) :=
  let a :
      Adj (C.reindex (VerticalArrow.tgt (V := V))) (i := verticalArrow f)
        (j := verticalArrow (R.id j))
      (C.unit j) (C.unit j) :=
    ⟨(Adj.identity C j).unit, (Adj.identity C j).counit,
      (Adj.identity C j).left, (Adj.identity C j).right⟩
  have :
      IsIso (R.lax.cmp (i := verticalArrow f) (j := verticalArrow (R.id j)) (k := verticalArrow f)
      (C.unit j) (C.unit j)) := R.cmp_iso f f _ _
  have := (R.strongAt j).unit
  R.lax.mapAdj a

@[reassoc]
lemma adj_unit (f : V i j) :
    (R.adj f).unit =
      R.unit f ≫ (R.res f f).map (C.right (C.unit j)).inv ≫
        inv (R.cmp f (R.id j) f (C.unit j) (C.unit j)) := rfl

variable (f : V i i') (g : V j j')

def absorbLeft (x : C.hom i' j') :
    C.compose (R.graph f) ((R.res (R.id i') g).obj x) ≅ (R.res f g).obj x :=
  asIso (R.cmp f (R.id i') g (C.unit i') x) ≪≫
    (R.res f g).mapIso (C.left x)

def absorbRight (x : C.hom i' j') :
    C.compose ((R.res f (R.id j')).obj x) (R.cograph g) ≅ (R.res f g).obj x :=
  asIso (R.cmp f (R.id j') g x (C.unit j')) ≪≫
    (R.res f g).mapIso (C.right x)

@[reassoc]
lemma absorbLeft_hom (x : C.hom i' j') :
    (R.absorbLeft f g x).hom = R.cmp f (R.id i') g (C.unit i') x ≫
      (R.res f g).map (C.left x).hom := rfl

@[reassoc]
lemma absorbRight_hom (x : C.hom i' j') :
    (R.absorbRight f g x).hom = R.cmp f (R.id j') g x (C.unit j') ≫
      (R.res f g).map (C.right x).hom := rfl

@[reassoc]
lemma absorbLeft_nat {x y : C.hom i' j'} (a : x ⟶ y) :
    C.map (𝟙 (R.graph f)) ((R.res (R.id i') g).map a) ≫ (R.absorbLeft f g y).hom =
      (R.absorbLeft f g x).hom ≫ (R.res f g).map a := by
  rw [absorbLeft_hom, absorbLeft_hom, ← (R.res f (R.id i')).map_id (C.unit i'),
    naturality_assoc, ← Functor.map_comp, C.left_naturality, Functor.map_comp,
    Category.assoc]

@[reassoc]
lemma absorbRight_nat {x y : C.hom i' j'} (a : x ⟶ y) :
    C.map ((R.res f (R.id j')).map a) (𝟙 (R.cograph g)) ≫ (R.absorbRight f g y).hom =
      (R.absorbRight f g x).hom ≫ (R.res f g).map a := by
  rw [absorbRight_hom, absorbRight_hom, ← (R.res (R.id j') g).map_id (C.unit j'),
    naturality_assoc, ← Functor.map_comp, C.right_naturality, Functor.map_comp,
    Category.assoc]

def graphIso (k : I) :
    C.prepend (R.graph f) ≅ R.res f (R.id k) :=
  NatIso.ofComponents
    (fun x => C.mapIso (Iso.refl _) (R.idResApp x) ≪≫ R.absorbLeft f (R.id k) x)
    (fun {x y} a => by
      change C.map _ _ ≫ C.map (𝟙 (R.graph f)) (R.idResApp y).hom ≫ _ =
        (C.map (𝟙 (R.graph f)) (R.idResApp x).hom ≫ _) ≫ _
      rw [← C.map_comp_right_assoc, idResApp_nat, C.map_comp_right_assoc,
        absorbLeft_nat, Category.assoc])

def cographIso (k : I) :
    C.append (R.cograph g) ≅ R.res (R.id k) g :=
  NatIso.ofComponents
    (fun x => C.mapIso (R.idResApp x) (Iso.refl _) ≪≫ R.absorbRight (R.id k) g x)
    (fun {x y} a => by
      change C.map _ _ ≫ C.map (R.idResApp y).hom (𝟙 (R.cograph g)) ≫ _ =
        (C.map (R.idResApp x).hom (𝟙 (R.cograph g)) ≫ _) ≫ _
      rw [← C.map_comp_left_assoc, idResApp_nat, C.map_comp_left_assoc,
        absorbRight_nat, Category.assoc])

def restrictViaGraph : C.append (R.cograph g) ⋙ C.prepend (R.graph f) ≅ R.res f g :=
  Functor.isoWhiskerRight (R.cographIso g i') (C.prepend (R.graph f)) ≪≫
    NatIso.ofComponents (fun x => R.absorbLeft f g x) (fun a => R.absorbLeft_nat f g a)

lemma restrictViaGraph_app (x : C.hom i' j') :
    (R.restrictViaGraph f g).hom.app x =
      C.map (𝟙 (R.graph f))
        (C.map (R.idResApp x).hom (𝟙 (R.cograph g)) ≫
          (R.absorbRight (R.id i') g x).hom) ≫
        (R.absorbLeft f g x).hom := rfl

abbrev extend : C.hom i j ⥤ C.hom i' j' :=
  C.prepend (R.cograph f) ⋙ C.append (R.graph g)

def extension : R.extend f g ⊣ R.res f g :=
  (((R.adj f).prependAdj j).comp ((R.adj g).appendAdj i')).ofNatIsoRight (R.restrictViaGraph f g)

lemma extension_unit (p : C.hom i j) :
    (R.extension f g).unit.app p =
      ((R.adj f).prependAdj j).unit.app p ≫
        C.map (𝟙 (R.graph f))
          (((R.adj g).appendAdj i').unit.app (C.compose (R.cograph f) p)) ≫
        (R.restrictViaGraph f g).hom.app ((R.extend f g).obj p) := by
  change (((R.adj f).prependAdj j).comp ((R.adj g).appendAdj i')).unit.app p ≫ _ = _
  rw [Adjunction.comp_unit_app, Category.assoc]
  rfl

/-- If the lax restriction along a vertical arrow has iso unit and simply restricting on the
first variable detects isos, it is good. -/
lemma strongAt_of_reflect (u : IsIso (R.unit f))
    (c : ∀ k, (R.res f (R.id k)).ReflectsIsomorphisms) :
    R.lax.StrongAt (verticalArrow f) := by
  refine R.lax.strongAt_retract (R.strongAt i') (C.unit i') (C.unit i') (C.left (C.unit i')) u ?_
  intro k
  change (C.prepend (k := k) (R.graph f)).ReflectsIsomorphisms
  exact (reflectsIsomorphisms_iso_iff (R.graphIso f k)).mpr (c k)

end RestrictionSystem

end

end OAI.CategoryTheory.DG.BicategoryData

/-! Points of arrows and marking calculations. -/

namespace OAI.CategoryTheory.DG.BicategoryData

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

variable {I J : Type*}

/-- A points system. For instance, component cohomology of kernels. -/
structure FiberPairings (C : BicategoryStruct I) (L : I → Type*) where
  Values {i j} (x : C.hom i j) (a : L i) (b : L j) : Type*
  map {i j} {x y : C.hom i j} {a b} : (x ⟶ y) → Values x a b → Values y a b
  id {i j} {x : C.hom i j} {a b} (p : Values x a b) : map (𝟙 x) p = p
  comp {i j} {x y z : C.hom i j} (u : x ⟶ y) (v : y ⟶ z)
    {a b} (p : Values x a b) :
    map (u ≫ v) p = map v (map u p)
  one {i} (a : L i) : Values (C.unit i) a a
  pair {i j k} {x : C.hom i j} {y : C.hom j k} {a b c} :
    Values x a b → Values y b c → Values (C.compose x y) a c
  naturality {i j k} {x x' : C.hom i j} {y y' : C.hom j k}
    (u : x ⟶ x') (v : y ⟶ y')
    {a b c} (p : Values x a b) (q : Values y b c) :
    map (C.map u v) (pair p q) = pair (map u p) (map v q)
  left {i j} {x : C.hom i j} {a b} (p : Values x a b) :
    map (C.left x).hom (pair (one a) p) = p
  right {i j} {x : C.hom i j} {a b} (p : Values x a b) :
    map (C.right x).hom (pair p (one b)) = p
  assoc {i j k l} {x : C.hom i j} {y : C.hom j k} {z : C.hom k l}
    {a b c d} (p : Values x a b) (q : Values y b c) (r : Values z c d) :
    map (C.assoc x y z).hom (pair (pair p q) r) = pair p (pair q r)

namespace FiberPairings
variable {i j k : I}

variable {C : BicategoryStruct I} {L : I → Type*} (P : FiberPairings C L)

variable {l : I} {x x' : C.hom i j} {y : C.hom j k} {z : C.hom k l}
  {a : L i} {b : L j} {c : L k} {d : L l}

def equiv (u : x ⟶ x') [IsIso u] : P.Values x a b ≃ P.Values x' a b where
  toFun := P.map u
  invFun := P.map (inv u)
  left_inv _ := by rw [← P.comp, IsIso.hom_inv_id, P.id]
  right_inv _ := by rw [← P.comp, IsIso.inv_hom_id, P.id]

lemma bijective (u : x ⟶ x') [IsIso u] : Function.Bijective (P.map (a := a) (b := b) u) :=
  (P.equiv u).bijective

lemma left_inv (p : P.Values x a b) :
    P.map (C.left x).inv p = P.pair (P.one a) p := by
  apply (P.bijective (C.left x).hom).injective
  rw [← P.comp, Iso.inv_hom_id, P.id, P.left]

lemma right_inv (p : P.Values x a b) :
    P.map (C.right x).inv p = P.pair p (P.one b) := by
  apply (P.bijective (C.right x).hom).injective
  rw [← P.comp, Iso.inv_hom_id, P.id, P.right]

lemma assoc_inv (p : P.Values x a b) (q : P.Values y b c) (r : P.Values z c d) :
    P.map (C.assoc x y z).inv (P.pair p (P.pair q r)) =
      P.pair (P.pair p q) r := by
  apply (P.bijective (C.assoc x y z).hom).injective
  rw [← P.comp, Iso.inv_hom_id, P.id, P.assoc]

/-- Pull back point calculus through a lax functor. -/
def pull {D : BicategoryStruct J} {f : J → I} (F : LaxFunctor D C f) :
    FiberPairings D (fun j => L (f j)) where
  Values x := P.Values (F.obj x)
  map u := P.map (F.map u)
  id _ := by rw [F.map_id, P.id]
  comp _ _ _ _ _ := by rw [F.map_comp, P.comp]
  one a := P.map (F.unit _) (P.one a)
  pair p q := P.map (F.cmp _ _) (P.pair p q)
  naturality _ _ _ _ _ _ _ := by rw [← P.comp, ← F.naturality, P.comp, P.naturality]
  left p := by
    have w := congrArg (P.map · (P.pair (P.one _) p)) (F.left _)
    rw [P.comp, P.comp, P.naturality, P.id, P.left] at w
    exact w
  right p := by
    have w := congrArg (P.map · (P.pair p (P.one _))) (F.right _)
    rw [P.comp, P.comp, P.naturality, P.id, P.right] at w
    exact w
  assoc p q r := by
    have w := congrArg (P.map · (P.pair (P.pair p q) r)) (F.assoc _ _ _)
    simpa only [P.comp, P.naturality, P.assoc, P.id] using w

end FiberPairings

namespace RestrictionSystem

variable {L : I → Type*} {C : BicategoryData I} {V : I → I → Type*}

structure RestrictionOnFibers (R : RestrictionSystem C V) (P : FiberPairings C L) where
  MapsLabel {i i'} : V i i' → L i → L i' → Prop
  refl {i} (a : L i) : MapsLabel (R.id i) a a
  restrictEquiv {i j i' j'} {f : V i i'} {g : V j j'} {a a' b b'} :
    MapsLabel f a a' → MapsLabel g b b' → (x : C.hom i' j') →
      P.Values ((R.res f g).obj x) a b ≃ P.Values x a' b'
  naturality {i j i' j'} {f : V i i'} {g : V j j'} {a a' b b'}
    (s : MapsLabel f a a') (t : MapsLabel g b b')
    {x y} (u : x ⟶ y) (p) :
    restrictEquiv s t y (P.map ((R.res f g).map u) p) = P.map u (restrictEquiv s t x p)
  restrictEquiv_unit {i i'} {f : V i i'} {a a'} (s : MapsLabel f a a') :
    restrictEquiv s s (C.unit i') (P.map (R.unit f) (P.one a)) = P.one a'
  restrictEquiv_idResApp {i j} {a : L i} {b : L j} {x} (p : P.Values x a b) :
    restrictEquiv (refl a) (refl b) x (P.map (R.idResApp x).hom p) = p
  restrictEquiv_cmp {i j k i' j' k'} {f : V i i'} {g : V j j'} {h : V k k'} {a a' b b' c c'}
    (s : MapsLabel f a a') (t : MapsLabel g b b') (u : MapsLabel h c c')
    {x y} (p q) :
    restrictEquiv s u (C.compose x y) (P.map (R.cmp f g h x y) (P.pair p q)) =
      P.pair (restrictEquiv s t x p) (restrictEquiv t u y q)

namespace RestrictionOnFibers

variable {R : RestrictionSystem C V} {P : FiberPairings C L} (M : R.RestrictionOnFibers P)
  {i j i' j' : I} {f : V i i'} {g : V j j'}
  {a : L i} {a' : L i'} {b : L j} {b' : L j'}
  (s : M.MapsLabel f a a') (t : M.MapsLabel g b b')

/-- Mark on graph. -/
def graphMark (s : M.MapsLabel f a a') : P.Values (R.graph f) a a' :=
  (M.restrictEquiv s (M.refl a') (C.unit i')).symm (P.one a')

def cographMark (s : M.MapsLabel f a a') : P.Values (R.cograph f) a' a :=
  (M.restrictEquiv (M.refl a') s (C.unit i')).symm (P.one a')

lemma restrictEquiv_graphMark : M.restrictEquiv s (M.refl a') _ (M.graphMark s) = P.one a' :=
  Equiv.apply_symm_apply _ _

lemma restrictEquiv_cographMark : M.restrictEquiv (M.refl a') s _ (M.cographMark s) = P.one a' :=
  Equiv.apply_symm_apply _ _

attribute [local instance] RestrictionSystem.unit_iso RestrictionSystem.cmp_iso

lemma adj_unit :
    P.map (R.adj f).unit (P.one a) = P.pair (M.graphMark s) (M.cographMark s) := by
  rw [RestrictionSystem.adj_unit]
  apply (P.bijective (R.cmp f (R.id i') f (C.unit i') (C.unit i'))).injective
  apply (M.restrictEquiv s s (C.compose (C.unit i') (C.unit i'))).injective
  rw [P.comp, P.comp, ← P.comp, IsIso.inv_hom_id, P.id,
    M.naturality, M.restrictEquiv_unit, P.right_inv,
    M.restrictEquiv_cmp s (M.refl a') s, restrictEquiv_graphMark, restrictEquiv_cographMark]

lemma restrictEquiv_absorbLeft {x : C.hom i' j'}
    (q : P.Values ((R.res (R.id i') g).obj x) a' b) :
    M.restrictEquiv s t x (P.map (R.absorbLeft f g x).hom (P.pair (M.graphMark s) q)) =
      M.restrictEquiv (M.refl a') t x q := by
  rw [absorbLeft_hom, P.comp, M.naturality, M.restrictEquiv_cmp s (M.refl a') t,
    restrictEquiv_graphMark, P.left]

lemma restrictEquiv_absorbRight {x : C.hom i' j'}
    (p : P.Values ((R.res f (R.id j')).obj x) a b') :
    M.restrictEquiv s t x (P.map (R.absorbRight f g x).hom (P.pair p (M.cographMark t))) =
      M.restrictEquiv s (M.refl b') x p := by
  rw [absorbRight_hom, P.comp, M.naturality, M.restrictEquiv_cmp s (M.refl b') t,
    restrictEquiv_cographMark, P.right]

lemma restrictEquiv_restrictViaGraph {x : C.hom i' j'} (p : P.Values x a' b') :
    M.restrictEquiv s t x (P.map ((R.restrictViaGraph f g).hom.app x)
      (P.pair (M.graphMark s) (P.pair p (M.cographMark t)))) = p := by
  erw [restrictViaGraph_app, P.comp, P.naturality, P.id, restrictEquiv_absorbLeft,
    P.comp, P.naturality, P.id, restrictEquiv_absorbRight, restrictEquiv_idResApp]

attribute [local irreducible] restrictViaGraph

lemma restrictEquiv_extension {x : C.hom i j} (p : P.Values x a b) :
    M.restrictEquiv s t ((R.extend f g).obj x)
      (P.map ((R.extension f g).unit.app x) p) =
      P.pair (P.pair (M.cographMark s) p) (M.graphMark t) := by
  erw [extension_unit, P.comp, P.comp, Adj.prependAdj_unit, P.comp, P.comp, P.left_inv,
    P.naturality, P.id, M.adj_unit s, P.assoc, P.naturality, P.id,
    Adj.appendAdj_unit, P.comp, P.comp, P.right_inv, P.naturality, P.id,
    M.adj_unit t, P.assoc_inv, restrictEquiv_restrictViaGraph]

end RestrictionOnFibers

variable {D : BicategoryData J} {W : J → J → Type*}
  {u : I → J}

/-- A comparison over a change of `RestrictionSystem`. -/
structure RestrictionComparison (R : RestrictionSystem C V) (S : RestrictionSystem D W)
    (F : LaxFunctor C D u) (v : ∀ {i j}, V i j → W (u i) (u j)) where
  app {i j i' j'} (f : V i i') (g : V j j') (x : C.hom i' j') :
    F.obj ((R.res f g).obj x) ⟶ (S.res (v f) (v g)).obj (F.obj x)
  iso {i j i' j'} (f : V i i') (g : V j j') (x : C.hom i' j') :
    IsIso (app f g x)
  naturality {i j i' j'} (f : V i i') (g : V j j')
    {x y : C.hom i' j'} (a : x ⟶ y) :
    F.map ((R.res f g).map a) ≫ app f g y =
      app f g x ≫ (S.res (v f) (v g)).map (F.map a)
  unit {i i'} (f : V i i') :
    F.unit i ≫ F.map (R.unit f) ≫ app f f (C.unit i') =
      S.unit (v f) ≫ (S.res (v f) (v f)).map (F.unit i')
  cmp {i j k i' j' k'} (f : V i i') (g : V j j') (h : V k k')
    (x : C.hom i' j') (y : C.hom j' k') :
    F.cmp _ _ ≫ F.map (R.cmp f g h x y) ≫ app f h (C.compose x y) =
      D.map (app f g x) (app g h y) ≫
        S.cmp (v f) (v g) (v h) _ _ ≫
        (S.res (v f) (v h)).map (F.cmp x y)

namespace RestrictionComparison

variable {R : RestrictionSystem C V} {S : RestrictionSystem D W} {F : LaxFunctor C D u}
  {v : ∀ {i j}, V i j → W (u i) (u j)}
  {L' : J → Type*} {P : FiberPairings D L'}
  (T : RestrictionComparison R S F v) (M : S.RestrictionOnFibers P)

attribute [local instance] iso

def restrictEquiv {i j i' j'} {f : V i i'} {g : V j j'} {a a' b b'}
    (s : M.MapsLabel (v f) a a') (t : M.MapsLabel (v g) b b') (x : C.hom i' j') :
    P.Values (F.obj ((R.res f g).obj x)) a b ≃ P.Values (F.obj x) a' b' :=
  (P.equiv (T.app f g x)).trans (M.restrictEquiv s t (F.obj x))

lemma restrictEquiv_apply {i j i' j'} {f : V i i'} {g : V j j'} {a a' b b'}
    (s : M.MapsLabel (v f) a a') (t : M.MapsLabel (v g) b b') (x : C.hom i' j') (p) :
    T.restrictEquiv M s t x p = M.restrictEquiv s t (F.obj x) (P.map (T.app f g x) p) := rfl

/-- Pull back the marks. -/
def pullbackOnFibers (e : ∀ {i} (a : L' (u i)), M.MapsLabel (v (R.id i)) a a)
    (rise : ∀ {i j} {a : L' (u i)} {b : L' (u j)} {x} (p : P.Values (F.obj x) a b),
      T.restrictEquiv M (e a) (e b) x (P.map (F.map (R.idResApp x).hom) p) = p) :
    R.RestrictionOnFibers (P.pull F) where
  MapsLabel f := M.MapsLabel (v f)
  refl := e
  restrictEquiv := T.restrictEquiv M
  naturality s t _ _ a p := by
    dsimp only [FiberPairings.pull]
    rw [restrictEquiv_apply, restrictEquiv_apply, ← P.comp, T.naturality, P.comp, M.naturality]
  restrictEquiv_unit s := by
    dsimp only [FiberPairings.pull]
    rw [restrictEquiv_apply, ← P.comp, ← P.comp, T.unit, P.comp, M.naturality, M.restrictEquiv_unit]
  restrictEquiv_idResApp := rise
  restrictEquiv_cmp s t u x y p q := by
    dsimp only [FiberPairings.pull]
    rw [restrictEquiv_apply, restrictEquiv_apply, restrictEquiv_apply, ← P.comp, ← P.comp, T.cmp,
      P.comp, P.comp, P.naturality, M.naturality, M.restrictEquiv_cmp s t u]

end RestrictionComparison
end RestrictionSystem

end

end OAI.CategoryTheory.DG.BicategoryData
