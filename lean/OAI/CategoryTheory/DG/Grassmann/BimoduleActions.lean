import OAI.CategoryTheory.BigradedDG.Morita.Transposition
import OAI.CategoryTheory.DG.Grassmann.Composition

/-!
An action of a tensor product category splits into commuting bimodule actions on the Grassmann
envelope.
-/

namespace OAI.CategoryTheory.DG.Grassmann

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory BigradedDG OAI.Algebra.BigradedComplex

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {i i' i'' : I} {j j' j'' : J}
  {P P' P'' : Morita.Bimodule A B}

abbrev BimoduleFiber (P : Morita.Bimodule A B) (i : I) (j : J) := Grassmann (P.c i j)

def leftAct (P : Morita.Bimodule A B) (a : GrassmannHom A.toCategory i i')
    (x : BimoduleFiber P i j) :
    BimoduleFiber P i' j :=
  bi (P.pairLeft ..) a x

def rightAct (P : Morita.Bimodule A B) (x : BimoduleFiber P i j)
    (b : GrassmannHom B.toCategory j' j) :
    BimoduleFiber P i j' :=
  bi (P.pairRight ..) x b

@[fun_prop] lemma evenLinear_leftAct_left (x : BimoduleFiber P i j) :
    EvenLinear (fun a : GrassmannHom A.toCategory i i' => leftAct P a x) := evenLinear_bi_left ..

@[fun_prop] lemma evenLinear_leftAct_right (P : Morita.Bimodule A B)
    (a : GrassmannHom A.toCategory i i') :
    EvenLinear (fun x : BimoduleFiber P i j => leftAct P a x) := evenLinear_bi_right ..

@[fun_prop] lemma evenLinear_rightAct_left (P : Morita.Bimodule A B)
    (b : GrassmannHom B.toCategory j' j) :
    EvenLinear (fun x : BimoduleFiber P i j => rightAct P x b) := evenLinear_bi_left ..

@[fun_prop] lemma evenLinear_rightAct_right (x : BimoduleFiber P i j) :
    EvenLinear (fun b : GrassmannHom B.toCategory j' j => rightAct P x b) := evenLinear_bi_right ..

@[simp] lemma transform_leftAct (t : Symmetry) (a : GrassmannHom A.toCategory i i')
    (x : BimoduleFiber P i j) :
    transform t (leftAct P a x) = leftAct P (transform t a) (transform t x) := transform_bi ..

@[simp] lemma transform_rightAct (t : Symmetry) (x : BimoduleFiber P i j)
    (b : GrassmannHom B.toCategory j' j) :
    transform t (rightAct P x b) = rightAct P (transform t x) (transform t b) := transform_bi ..

lemma leftAct_mul (a : GrassmannHom A.toCategory i' i'') (b : GrassmannHom A.toCategory i i')
    (x : BimoduleFiber P i j) :
    leftAct P (a ⋄ₛ b) x = leftAct P a (leftAct P b x) :=
  (assoc_iff ..).mpr (fun _ _ _ => (P.underlying.assocLeft ..).symm) a b x

lemma rightAct_mul (x : BimoduleFiber P i j) (a : GrassmannHom B.toCategory j' j)
    (b : GrassmannHom B.toCategory j'' j') :
    rightAct P x (a ⋄ₛ b) = rightAct P (rightAct P x a) b :=
  ((assoc_iff ..).mpr (fun _ _ _ => (P.underlying.assocRight ..).symm) x a b).symm

lemma rightAct_leftAct (a : GrassmannHom A.toCategory i i') (x : BimoduleFiber P i j)
    (b : GrassmannHom B.toCategory j' j) :
    rightAct P (leftAct P a x) b = leftAct P a (rightAct P x b) :=
  (assoc_iff ..).mpr (fun _ _ _ => P.underlying.assoc' ..) a x b

lemma leftAct_ident (x : BimoduleFiber P i j) : leftAct P (ident A.toCategory i) x = x :=
  (left_unit_iff _ A.toCategory.unit_deg).mpr (P.unital.b j i) x

lemma rightAct_ident (x : BimoduleFiber P i j) : rightAct P x (ident B.toCategory j) = x :=
  (right_unit_iff _ B.toCategory.unit_deg).mpr (P.unital.a i j) x

def mapFiber (f : P ⟶ P') (i j) (x : BimoduleFiber P i j) : BimoduleFiber P' i j :=
  map ((Morita.Bimodule.component i j).map f) x

@[fun_prop] lemma evenLinear_mapFiber (f : P ⟶ P') (i j) :
    EvenLinear (mapFiber f i j) := evenLinear_map _

@[simp] lemma transform_mapFiber (t : Symmetry) (f : P ⟶ P') (x : BimoduleFiber P i j) :
    transform t (mapFiber f i j x) = mapFiber f i j (transform t x) := transform_map ..

lemma mapFiber_ext {f g : P ⟶ P'} (h : ∀ i j x, mapFiber f i j x = mapFiber g i j x) :
    f = g := by
  apply Morita.Bimodule.app_ext
  intro i j x
  rw [show f.app i j = g.app i j from faithful (h i j)]

lemma mapFiber_id (x : BimoduleFiber P i j) : mapFiber (𝟙 P) i j x = x := map_id x

lemma mapFiber_comp (f : P ⟶ P') (g : P' ⟶ P'') (x : BimoduleFiber P i j) :
    mapFiber (f ≫ g) i j x = mapFiber g i j (mapFiber f i j x) :=
  map_comp ((Morita.Bimodule.component i j).map f) ((Morita.Bimodule.component i j).map g) x

section
variable {U V W X Y : Cochain}

lemma pair_naturality_iff_left (p : Pairing U V W) (q : Pairing X V Y) (f : U ⟶ X) (g : W ⟶ Y) :
    (∀ x y, map g (bi p x y) = bi q (map f x) y) ↔
      (∀ x y, chainHom g (p.e x y) = q.e (chainHom f x) y) := by
  simpa only [map_id] using! pair_naturality_iff p q f (𝟙 V) g

lemma pair_naturality_iff_right (p : Pairing U V W) (q : Pairing U X Y) (f : V ⟶ X) (g : W ⟶ Y) :
    (∀ x y, map g (bi p x y) = bi q x (map f y)) ↔
      (∀ x y, chainHom g (p.e x y) = q.e x (chainHom f y)) := by
  simpa only [map_id] using! pair_naturality_iff p q (𝟙 U) f g

end

lemma mapFiber_leftAct (f : P ⟶ P') (a : GrassmannHom A.toCategory i i') (x : BimoduleFiber P i j) :
    mapFiber f i' j (leftAct P a x) = leftAct P' a (mapFiber f i j x) :=
  (pair_naturality_iff_right ..).mpr (fun _ _ => f.underlying.left_natural ..) a x

lemma mapFiber_rightAct (f : P ⟶ P') (x : BimoduleFiber P i j)
    (b : GrassmannHom B.toCategory j' j) :
    mapFiber f i j' (rightAct P x b) = rightAct P' (mapFiber f i j x) b :=
  (pair_naturality_iff_left ..).mpr (fun _ _ => f.underlying.right_natural ..) x b

abbrev bimoduleHom (P P' : Morita.Bimodule A B)
    (f : ∀ i j, P.c i j ⟶ P'.c i j)
    (l : ∀ {i i' j} (a : GrassmannHom A.toCategory i i') x,
        map (f i' j) (leftAct P a x) = leftAct P' a (map (f i j) x))
    (r : ∀ {i j j'} x (b : GrassmannHom B.toCategory j' j),
        map (f i j') (rightAct P x b) = rightAct P' (map (f i j) x) b) :
    P ⟶ P' :=
  ⟨{ f := fun j i => f i j
     left_natural := fun _ _ _ => (pair_naturality_iff_right ..).mp l
     right_natural := fun _ _ _ => (pair_naturality_iff_left ..).mp r }⟩

abbrev bimoduleHomIso (P P' : Morita.Bimodule A B)
    (f : ∀ i j, P.c i j ≅ P'.c i j)
    (l : ∀ {i i' j} (a : GrassmannHom A.toCategory i i') x,
        map (f i' j).hom (leftAct P a x) = leftAct P' a (map (f i j).hom x))
    (r : ∀ {i j j'} x (b : GrassmannHom B.toCategory j' j),
        map (f i j').hom (rightAct P x b) = rightAct P' (map (f i j).hom x) b) :
    P ≅ P' where
  hom := bimoduleHom P P' _ l r
  inv := bimoduleHom P' P (fun i j => (f i j).inv)
    (fun a x => by rw [← map_inv_hom (f _ _) x, ← l, map_hom_inv, map_hom_inv])
    (fun x b => by rw [← map_inv_hom (f _ _) x, ← r, map_hom_inv, map_hom_inv])
  hom_inv_id := by
    apply mapFiber_ext
    intro i j x
    rw [mapFiber_comp, mapFiber_id]
    exact map_hom_inv (f i j) x
  inv_hom_id := by
    apply mapFiber_ext
    intro i j x
    rw [mapFiber_comp, mapFiber_id]
    exact map_inv_hom (f i j) x

structure EquivariantPairing (X Y Z : Cochain) where
  op : Grassmann X → Grassmann Y → Grassmann Z
  evenLinear_left (y) : EvenLinear (op · y)
  evenLinear_right (x) : EvenLinear (op x)
  stable (t : Symmetry) (x y) :
    transform t (op x y) = op (transform t x) (transform t y)

namespace EquivariantPairing
variable {X Y Z : Cochain} (p : EquivariantPairing X Y Z)

def pair : Pairing X Y Z :=
  asPair (pairingMap p.op p.evenLinear_left p.evenLinear_right p.stable)

lemma bi_pair (x y) : bi p.pair x y = p.op x y := by
  rw [EquivariantPairing.pair, bi_asPair, map_pairingMap]

end EquivariantPairing

structure BimoduleActions (A : Morita.IndexedCategory I) (B : Morita.IndexedCategory J)
    (X : I → J → Cochain) where
  left (i i' : I) (j : J) : EquivariantPairing (A.toCategory.homComplex i i') (X i j) (X i' j)
  right (i : I) (j j' : J) : EquivariantPairing (X i j) (B.toCategory.homComplex j' j) (X i j')
  left_mul {i i' i'' : I} {j : J} (a : GrassmannHom A.toCategory i' i'') (b : GrassmannHom A.toCategory i i') (x) :
    (left _ _ j).op (a ⋄ₛ b) x = (left i' i'' j).op a ((left i i' j).op b x)
  right_mul {i : I} {j j' j'' : J} (x) (a : GrassmannHom B.toCategory j' j) (b : GrassmannHom B.toCategory j'' j') :
    (right i _ _).op x (a ⋄ₛ b) = (right i j' j'').op ((right i j j').op x a) b
  left_right {i i' : I} {j j' : J} (a) (x) (b) :
    (right i' j j').op ((left i i' j).op a x) b =
      (left i i' j').op a ((right i j j').op x b)
  left_ident {i : I} {j : J} (x) : (left i i j).op (ident A.toCategory i) x = x
  right_ident {i : I} {j : J} (x) : (right i j j).op x (ident B.toCategory j) = x

namespace BimoduleActions
variable {X : I → J → Cochain} (d : BimoduleActions A B X)

abbrev bimodule : Morita.Bimodule A B where
  underlying := {
    C := fun j i => X i j
    leftAct := fun j i i' => (d.left i i' j).pair
    rightAct := fun j' j i => (d.right i j j').pair
    assocLeft := fun _ _ _ _ _ _ _ => by
      refine ((assoc_iff ..).mp ?_ _ _ _).symm
      intro x y z
      rw [EquivariantPairing.bi_pair, EquivariantPairing.bi_pair, EquivariantPairing.bi_pair]
      exact d.left_mul x y z
    assocRight := fun _ _ _ _ => by
      refine ((assoc_iff ..).mp ?_ _ _ _).symm
      intro x y z
      rw [EquivariantPairing.bi_pair, EquivariantPairing.bi_pair, EquivariantPairing.bi_pair]
      exact (d.right_mul x y z).symm
    assoc' := fun _ _ _ => (assoc_iff ..).mp (by
      intro x y z
      rw [EquivariantPairing.bi_pair, EquivariantPairing.bi_pair, EquivariantPairing.bi_pair,
          EquivariantPairing.bi_pair]
      exact d.left_right x y z) _ _ _ }
  unital := {
    a := fun i j => (right_unit_iff (d.right i j j).pair B.toCategory.unit_deg).mp (fun x => by
      rw [EquivariantPairing.bi_pair]
      exact d.right_ident x)
    b := fun j i => (left_unit_iff (d.left i i j).pair A.toCategory.unit_deg).mp (fun x => by
      rw [EquivariantPairing.bi_pair]
      exact d.left_ident x) }

lemma leftAct_bimodule (a : GrassmannHom A.toCategory i i') (x : Grassmann (X i j)) :
    leftAct d.bimodule a x = (d.left i i' j).op a x :=
  (d.left i i' j).bi_pair a x

lemma rightAct_bimodule (x : Grassmann (X i j)) (b : GrassmannHom B.toCategory j' j) :
    rightAct d.bimodule x b = (d.right i j j').op x b :=
  (d.right i j j').bi_pair x b

end BimoduleActions

variable {K : Type} {C : Morita.IndexedCategory K} {k : K}
  {Q Q' : Morita.Bimodule B C} {S S' : Morita.Bimodule A C}

def barPair (x : BimoduleFiber P i j) (y : BimoduleFiber Q j k) : BimoduleFiber (P ⊚ Q) i k :=
  bi (P.insertPair Q i j k) x y

lemma mapFiber_barMap (f : P ⟶ P') (g : Q ⟶ Q') (x : BimoduleFiber P i j)
    (y : BimoduleFiber Q j k) :
    mapFiber (Morita.Bimodule.barMap f g) i k (barPair x y) =
      barPair (mapFiber f i j x) (mapFiber g j k y) := by
  refine (pair_naturality_iff ..).mpr ?_ x y
  intro u v
  exact Morita.Bimodule.barMap_word f g (BarWord.nil _) u v

/-- Leading pair of a map out of a bar. -/
def headPair (f : P ⊚ Q ⟶ S) (i j k) :
    Pairing (P.c i j) (Q.c j k) (S.c i k) :=
  (P.insertPair Q i j k).post (f.app i k)

lemma bi_headPair (f : P ⊚ Q ⟶ S) (x : BimoduleFiber P i j) (y : BimoduleFiber Q j k) :
    bi (headPair f i j k) x y = mapFiber f i k (barPair x y) :=
  bi_post (P.insertPair Q i j k) ((Morita.Bimodule.component i k).map f) x y

lemma bi_compare {X Y Z : Cochain} (p q : Pairing X Y Z) :
    (∀ x y, bi p x y = bi q x y) ↔ (∀ x y, p.e x y = q.e x y) :=
  map_pair_eq_iff (tensorLiftOfPair p) (tensorLiftOfPair q)

lemma mapFiber_barAugmentation (d : Morita.BalancedPairing P Q S) (x : BimoduleFiber P i j)
    (y : BimoduleFiber Q j k) :
    mapFiber d.barMap.asHom i k (barPair x y) = bi (d.pairing i j k) x y := by
  rw [← bi_headPair]
  exact (bi_compare ..).mpr (fun _ _ => d.barMap_app ..) x y

lemma mapFiber_leftAug (a : BimoduleFiber A.diagonal i' i) (x : BimoduleFiber P i j) :
    mapFiber P.leftAug.asHom i' j (barPair a x) = leftAct P a x :=
  mapFiber_barAugmentation P.leftBalancedPairing a x

lemma mapFiber_rightAug (x : BimoduleFiber P i j) (a : BimoduleFiber B.diagonal j j') :
    mapFiber P.rightAug.asHom i j' (barPair x a) = rightAct P x a :=
  mapFiber_barAugmentation P.rightBalancedPairing x a

def VanishesOnPositiveBars (f : P ⊚ Q ⟶ S) : Prop :=
  ∀ ⦃i j j' k n⦄ (s : BarWord B.semicategory (n+1) j j') x y,
    f.app i k (P.word Q s x y) = 0

namespace VanishesOnPositiveBars

lemma barAugmentation (d : Morita.BalancedPairing P Q S) : VanishesOnPositiveBars d.barMap.asHom :=
  fun _ _ _ _ _ _ _ _ => d.barMap_vanishes_on_words ..

lemma leftAug (P : Morita.Bimodule A B) : VanishesOnPositiveBars P.leftAug.asHom :=
  barAugmentation P.leftBalancedPairing

lemma rightAug (P : Morita.Bimodule A B) : VanishesOnPositiveBars P.rightAug.asHom :=
  barAugmentation P.rightBalancedPairing

variable {f g : P ⊚ Q ⟶ S}

lemma comp (h : VanishesOnPositiveBars f) (k : S ⟶ S') : VanishesOnPositiveBars (f ≫ k) := by
  intro _ _ _ _ _ _ _ _
  rw [Morita.Bimodule.comp_app, h, CochainMap.map_zero]

lemma pre (h : VanishesOnPositiveBars f) (a : P' ⟶ P) (b : Q' ⟶ Q) :
    VanishesOnPositiveBars (Morita.Bimodule.barMap a b ≫ f) := by
  intro _ _ _ _ _ _ _ _
  rw [Morita.Bimodule.comp_app, Morita.Bimodule.barMap_word, h]

lemma ext (hf : VanishesOnPositiveBars f) (hg : VanishesOnPositiveBars g)
    (e : ∀ ⦃i j k⦄ (x : BimoduleFiber P i j) (y : BimoduleFiber Q j k),
      mapFiber f i k (barPair x y) = mapFiber g i k (barPair x y)) :
    f = g := by
  apply Morita.Bimodule.app_ext
  intro i k z
  induction z using Morita.Bimodule.wordInduction P Q with
  | zero => simp
  | add => simp [*]
  | @word n j j' t x y =>
    cases n with
    | succ => rw [hf,hg]
    | zero =>
      cases t
      exact (bi_compare (headPair f i _ k) (headPair g i _ k)).mp
        (fun _ _ => by rw [bi_headPair, bi_headPair, e]) x y

end VanishesOnPositiveBars

structure BalancedPairing (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)
    (S : Morita.Bimodule A C) where
  pairing (i : I) (j : J) (k : K) : EquivariantPairing (P.c i j) (Q.c j k) (S.c i k)
  balance {i : I} {j j' : J} {k : K}
    (x : BimoduleFiber P i j) (a : GrassmannHom B.toCategory j' j) (y : BimoduleFiber Q j' k) :
    (pairing i j' k).op (rightAct P x a) y = (pairing i j k).op x (leftAct Q a y)
  left {i i' : I} {j : J} {k : K}
    (a : GrassmannHom A.toCategory i i') (x : BimoduleFiber P i j) (y : BimoduleFiber Q j k) :
    (pairing i' j k).op (leftAct P a x) y = leftAct S a ((pairing i j k).op x y)
  right {i : I} {j : J} {k k' : K}
    (x : BimoduleFiber P i j) (y : BimoduleFiber Q j k) (a : GrassmannHom C.toCategory k' k) :
    (pairing i j k').op x (rightAct Q y a) = rightAct S ((pairing i j k).op x y) a

namespace BalancedPairing
variable (d : BalancedPairing P Q S)

def barAugmentation : Morita.BalancedPairing P Q S where
  pairing i j k := (d.pairing i j k).pair
  balance _ _ _ _ := (assoc_iff ..).mp fun x a y => by
    rw [EquivariantPairing.bi_pair, EquivariantPairing.bi_pair]
    exact d.balance x a y
  left _ _ _ _ := (assoc_iff ..).mp fun a x y => by
    rw [EquivariantPairing.bi_pair, EquivariantPairing.bi_pair]
    exact d.left a x y
  right _ _ _ _ x y a := by
    refine ((assoc_iff ..).mp ?_ x y a).symm
    intro x y a
    rw [EquivariantPairing.bi_pair, EquivariantPairing.bi_pair]
    exact (d.right x y a).symm

def arrow : P ⊚ Q ⟶ S := d.barAugmentation.barMap

lemma mapFiber_arrow (x : BimoduleFiber P i j) (y : BimoduleFiber Q j k) :
    mapFiber d.arrow i k (barPair x y) = (d.pairing i j k).op x y :=
  (mapFiber_barAugmentation d.barAugmentation x y).trans ((d.pairing i j k).bi_pair x y)

lemma vanishesOnPositiveBars : VanishesOnPositiveBars d.arrow :=
  VanishesOnPositiveBars.barAugmentation d.barAugmentation

end BalancedPairing

variable {L : Type} {D : Morita.IndexedCategory L} {R : Morita.Bimodule C D}
  {T : Morita.Bimodule B D} {V : Morita.Bimodule A D}

lemma VanishesOnPositiveBars.reassociate
    {f : P ⊚ Q ⟶ S} {g : S ⊚ R ⟶ V}
    {u : Q ⊚ R ⟶ T} {v : P ⊚ T ⟶ V}
    (hf : VanishesOnPositiveBars f) (hg : VanishesOnPositiveBars g) (hu : VanishesOnPositiveBars u)
      (hv : VanishesOnPositiveBars v)
    (e : ∀ ⦃i j k l⦄ (x : BimoduleFiber P i j) (y : BimoduleFiber Q j k) (z : BimoduleFiber R k l),
      mapFiber g i l (barPair (mapFiber f i k (barPair x y)) z) =
        mapFiber v i l (barPair x (mapFiber u j l (barPair y z)))) :
    (Morita.barAssociatorMap P Q R).asHom ≫ Morita.Bimodule.barMap f (𝟙 R) ≫ g =
      Morita.Bimodule.barMap (𝟙 P) u ≫ v := by
  apply Morita.Bimodule.app_ext
  intro i l x
  rw [Morita.Bimodule.comp_app, Morita.Bimodule.comp_app, Morita.Bimodule.comp_app,
      Morita.Bimodule.arr_app]
  induction x using Morita.Bimodule.wordInductionFirst P (Q ⊚ R) with
  | zero => simp
  | add => simp [*]
  | @word n j j' r s hs x d h y =>
    induction y using Morita.Bimodule.wordInduction Q R with
    | zero => simp
    | add => simp [*]
    | @word m k k' t y z =>
      rw [Morita.Bimodule.associate_word _ _ _ hs t h, CochainMap.map_smul, CochainMap.map_smul,
        Morita.Bimodule.barMap_word, Morita.Bimodule.barMap_word, Morita.Bimodule.id_app, Morita.Bimodule.id_app]
      cases n with
      | succ =>
        rw [hf, hv]
        simp
      | zero =>
        cases m with
        | succ =>
          rw [hg, hu]
          simp
        | zero =>
          cases s
          cases t
          rw [Bimodule.Map.assocSign, DoubleComplex.braid_zero, DoubleBar.Double.twist, zero_mul,
            pow_zero, mul_one, one_smul]
          exact (assoc_iff (headPair f ..) (headPair g ..)
            (headPair u ..) (headPair v ..)).mp
            (fun _ _ _ => by rw [bi_headPair, bi_headPair, bi_headPair, bi_headPair, e]) x y z

end

end OAI.CategoryTheory.DG.Grassmann

/-! ## Split actions -/

namespace OAI.CategoryTheory.DG.Grassmann

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
open scoped symmDiff

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}
  {i i' : I} {j j' : J}

lemma via_fst (B : Morita.IndexedCategory J) (j : J) (a : GrassmannHom A.toCategory i i') :
    via (B := (A ⊠ B).toCategory) (A.leftFactor B j) a = tensorHom a (ident B.toCategory j) := by
  induction a using induction with
  | gen s x hx =>
    rw [via_monomial]
    unfold tensorHom ident
    erw [pair_monomial hx (paritySign_invariant B.toCategory.unit_deg)]
    rw [wedgeSign_empty_right, one_smul, show s ∆ ∅ = s from symmDiff_bot _]
    rfl
  | add => rw [(evenLinear_via _).add, (evenLinear_tensorHom_left _).add]; congr 1

lemma via_snd (A : Morita.IndexedCategory I) (i : I) (b : GrassmannHom B.toCategory j j') :
    via (B := (A ⊠ B).toCategory) (A.rightFactor B i) b = tensorHom (ident A.toCategory i) b := by
  induction b using induction with
  | gen s x hx =>
    rw [via_monomial]
    unfold tensorHom ident
    erw [pair_monomial (paritySign_invariant A.toCategory.unit_deg) hx]
    rw [wedgeSign_empty, one_smul, show ∅ ∆ s = s from bot_symmDiff _]
    rfl
  | add => rw [(evenLinear_via _).add, (evenLinear_tensorHom_right _).add]; congr 1

lemma leftAct_restrict (P : Morita.Bimodule C D) (F : Morita.DGFunctor A C)
    (G : Morita.DGFunctor B D)
    (a : GrassmannHom A.toCategory i i') (x : BimoduleFiber (P.res F G) i j) :
    leftAct (P.res F G) a x = leftAct P (via (B := C.toCategory) F a) x :=
  (map_id _).symm.trans <| (pair_naturality_iff_left
    ((P.res F G).pairLeft i i' j)
    (P.pairLeft _ _ _)
    (viaHom F i i') _).mpr (fun _ _ => rfl) a x

lemma rightAct_restrict (P : Morita.Bimodule C D) (F : Morita.DGFunctor A C)
    (G : Morita.DGFunctor B D)
    (x : BimoduleFiber (P.res F G) i j) (b : GrassmannHom B.toCategory j' j) :
    rightAct (P.res F G) x b = rightAct P x (via (B := D.toCategory) G b) :=
  (map_id _).symm.trans <| (pair_naturality_iff_right
    ((P.res F G).pairRight i j j')
    (P.pairRight _ _ _)
    (viaHom G j' j) _).mpr (fun _ _ => rfl) x b

variable (P : Morita.Bimodule (A ⊠ B) C) (k : K)

lemma split_l (a : GrassmannHom A.toCategory i i') (x : BimoduleFiber (P.split k) i j) :
    leftAct (P.split k) a x = leftAct P (tensorHom a (ident B.toCategory j)) x := by
  rw [← via_fst]
  exact leftAct_restrict P (A.leftFactor B j) (.id _) a (j := k) x

lemma split_r (x : BimoduleFiber (P.split k) i j) (b : GrassmannHom B.toCategory j j') :
    rightAct (P.split k) x (op b) = leftAct P (tensorHom (ident A.toCategory i) b) x := by
  rw [← via_snd]
  exact (bi_transform ((P.resL (A.rightFactor B i)).pairLeft j j' k) b x).trans
    (leftAct_restrict P (A.rightFactor B i) (.id _) b (j := k) x)

lemma split_lr (a : GrassmannHom A.toCategory i i') (b : GrassmannHom B.toCategory j j')
    (x : BimoduleFiber (P.split k) i j) :
    leftAct (P.split k) a (rightAct (P.split k) x (op b)) = leftAct P (tensorHom a b) x := by
  erw [split_l, split_r, ← leftAct_mul, mul_tensorHom]
  rw [mul_ident, ident_mul]

lemma rightAct_naturality (P Q : Morita.LeftModule A) (f : P.c i () ⟶ Q.c i ())
    (x : BimoduleFiber P i ()) (b : GrassmannHom Morita.scalarAlgebra.toCategory () ()) :
    map f (rightAct P x b) = rightAct Q (map f x) b := by
  refine (pair_naturality_iff_left ..).mpr (fun y z => ?_) x b
  have e : z = (show ℂ from z) • Morita.scalarAlgebra.id () := (@mul_one ℂ _ z).symm
  rw [e, _root_.map_smul, CochainMap.map_smul, _root_.map_smul]
  erw [P.unital.a, Q.unital.a]

attribute [local irreducible] map leftAct tensorHom

abbrev moduleMapOnProduct (P Q : Morita.LeftModule (A ⊠ B))
    (f : ∀ i j, P.c (i, j) () ⟶ Q.c (i, j) ())
    (bi : ∀ {i i' j j'} (a : GrassmannHom A.toCategory i i') (b : GrassmannHom B.toCategory j j')
      (x : BimoduleFiber P (i, j) ()), map (f i' j') (leftAct P (tensorHom a b) x) =
        leftAct Q (tensorHom a b) (map (f i j) x)) :
    P ⟶ Q :=
  bimoduleHom P Q (fun z _ => f z.1 z.2) (by
    intro z z' _ a x
    exact tensorHom_ext (A := A.toCategory) (B := B.toCategory) (p := z) (q := z')
      ((evenLinear_map (f z'.1 z'.2)).comp (evenLinear_leftAct_left (P := P) (i' := z') x))
      (evenLinear_leftAct_left (P := Q) (i' := z') (map (f z.1 z.2) x))
      (fun _ _ => bi _ _ _) a) (fun x b => rightAct_naturality P Q _ x b)

abbrev splitMap (Q : Morita.Bimodule (A ⊠ B) C) (f : P ⟶ Q) :
    P.split k ⟶ Q.split k :=
  bimoduleHom _ _ (fun i j => f.app (i, j) k)
    (fun a x => by
      rw [split_l, split_l]
      exact mapFiber_leftAct _ _ _)
    (fun x b => by
      let g := unop (A := B.toCategory) b
      erw [split_r P k x g, split_r Q k _ g]
      exact mapFiber_leftAct _ _ _)

/-- Lift a matrix morphism through splitting. -/
abbrev unsplitMap {P Q : Morita.LeftModule (A ⊠ B)} (f : P.split () ⟶ Q.split ()) : P ⟶ Q :=
  moduleMapOnProduct P Q f.app
    (fun a b x => by
      erw [← split_lr, ← split_lr]
      change mapFiber f _ _ _ = _
      erw [mapFiber_leftAct, mapFiber_rightAct]; rfl)

end

end OAI.CategoryTheory.DG.Grassmann
