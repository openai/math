import OAI.CategoryTheory.TwistedComplex.MatrixDecomposition

/-!
Full embeddings give comparison isomorphisms between extensions of functors. These comparisons
respect composition, tensor products and transport on homology.
-/

/-! Lifts of operations to envelopes. -/

namespace OAI.CategoryTheory.TwistedComplex

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

variable {S T U V : Morita.BundledCategory} {x y : S} {a b : T}

abbrev compFunctor (G : T ⥤₀ U) (F : S ⥤₀ T) : S ⥤₀ U :=
  { comp G F with obj := fun i => G.obj (F.obj i) }

abbrev tensorMap (F : S ⥤₀ U) (G : T ⥤₀ V) : S.tensorProduct T ⥤₀ U.tensorProduct V :=
  { tensorFunctor F G with obj := fun i => (F.obj i.1, G.obj i.2) }

abbrev ident (S : Morita.BundledCategory) : S ⥤₀ S :=
  { DGFunctor.id S.underlying.toCategory with obj := fun x => x }

lemma map_compFunctor (G : T ⥤₀ U) (F : S ⥤₀ T) (f : S.homComplex x y) :
    map (compFunctor G F) f = map G (map F f) := rfl

lemma map_tensorMap (F : S ⥤₀ U) (G : T ⥤₀ V) (f : S.homComplex x y) (g : T.homComplex a b) :
    map (tensorMap F G) (f ⊗₀ g) = map F f ⊗₀ map G g :=
  map_tensorFunctor ..

lemma map_ident (f : S.homComplex x y) : map (ident S) f = f := rfl

/-- Induct into pure tensors. -/
@[elab_as_elim]
lemma split {i j : (S.tensorProduct T)} (w : (S.tensorProduct T).homComplex i j)
    {p : (S.tensorProduct T).homComplex i j → Prop}
    (pure : ∀ (f : S.homComplex i.1 j.1) (g : T.homComplex i.2 j.2), p (f ⊗₀ g))
    (add : ∀ w w', p w → p w' → p (w+w')) : p w :=
  Tensor.ind (X := S.homComplex i.1 j.1) (Y := T.homComplex i.2 j.2) _
    (fun f g _ _ _ _ => pure f g) add

/-- An envelope equipped with full dense inclusion. -/
structure FullEmbedding where
  S : Morita.BundledCategory
  T : Morita.BundledCategory
  i : S ⥤₀ T
  frameDense : FrameDense i.obj
  full : ∀ x y, Function.Surjective (map i (x := x) (y := y))

abbrev fullEmbedding (S : Morita.BundledCategory) : FullEmbedding :=
  ⟨S, twisted S, inclusion S, frameDense_singleton S, fun _ _ => inclusionMap_bij.2⟩

abbrev FullEmbedding.box (A B : FullEmbedding) : FullEmbedding where
  S := A.S.tensorProduct B.S
  T := A.T.tensorProduct B.T
  i := tensorMap A.i B.i
  frameDense := A.frameDense.box B.frameDense
  full x y := by
    intro w
    induction w using split with
    | pure f g =>
      obtain ⟨f, rfl⟩ := A.full _ _ f
      obtain ⟨g, rfl⟩ := B.full _ _ g
      exact ⟨f ⊗₀ g, map_tensorMap ..⟩
    | add w w' h h' =>
      obtain ⟨f, rfl⟩ := h
      obtain ⟨g, rfl⟩ := h'

      exact ⟨_, map_add _ f g⟩

/-- Operation lifted via basis comparison. -/
structure ExtensionSquare (A B : FullEmbedding) where
  sourceFunctor : A.S ⥤₀ B.S
  targetFunctor : A.T ⥤₀ B.T
  basis : ∀ x, ChainIso B.T (B.i.obj (sourceFunctor.obj x)) (targetFunctor.obj (A.i.obj x))
  natural : ∀ {x y} (f : A.S.homComplex x y),
    (basis y).val ⊚₀ map B.i (map sourceFunctor f) = map targetFunctor (map A.i f) ⊚₀ (basis x).val

variable {A B C D : FullEmbedding}

namespace ExtensionSquare
variable (F G : ExtensionSquare A B)

def compare {x : A.S} {y : A.T} :
    A.T.homComplex (A.i.obj x) y →ₗ[ℂ]
    B.T.homComplex (B.i.obj (F.sourceFunctor.obj x)) (F.targetFunctor.obj y) :=
  (mul.flip (F.basis x).val).comp (map F.targetFunctor)

lemma compare_eq {x : A.S} {y : A.T} (f : A.T.homComplex (A.i.obj x) y) :
    F.compare f = map F.targetFunctor f ⊚₀ (F.basis x).val := rfl

lemma inv_natural {x y} (f : A.S.homComplex x y) :
    (F.basis y).inv ⊚₀ map F.targetFunctor (map A.i f) =
      map B.i (map F.sourceFunctor f) ⊚₀ (F.basis x).inv := by
  rw [← right (map F.targetFunctor _), ← (F.basis x).val_inv,
    ← assoc (map F.targetFunctor _), ← F.natural, assoc, ChainIso.inv_val_assoc]

private def onBasis (α : NatIso F.sourceFunctor G.sourceFunctor) :
    natIsoOn A.i.obj F.targetFunctor G.targetFunctor where
  atObj x := ((F.basis x).symm.trans ((α.atObj x).map B.i)).trans (G.basis x)
  natural {x y} f := by
    obtain ⟨f, rfl⟩ := A.full _ _ f
    change ((G.basis y).val ⊚₀ map B.i (α.atObj y).val ⊚₀ (F.basis y).inv) ⊚₀ _ =
      _ ⊚₀ (G.basis x).val ⊚₀ map B.i (α.atObj x).val ⊚₀ (F.basis x).inv
    rw [assoc, assoc, F.inv_natural, ← assoc (map B.i _), ← map_mul, α.natural,
      map_mul, assoc, ← assoc, G.natural, assoc]

def lift (α : NatIso F.sourceFunctor G.sourceFunctor) : NatIso F.targetFunctor G.targetFunctor :=
  (F.onBasis G α).functorExtension A.frameDense

lemma lift_compare (α : NatIso F.sourceFunctor G.sourceFunctor)
    {x : A.S} {y : A.T} (f : A.T.homComplex (A.i.obj x) y) :
    ((F.lift G α).atObj y).val ⊚₀ F.compare f =
      G.compare f ⊚₀ map B.i (α.atObj x).val := by

  rw [compare_eq, compare_eq, ← assoc, NatIso.natural, assoc, lift, natIsoOn.functorExtension_atObj]
  change _ ⊚₀ (_ ⊚₀ _ ⊚₀ (F.basis x).inv) ⊚₀ _ = _
  simp_rw [assoc, ChainIso.inv_val, right]
  rfl

abbrev unary (F : S ⥤₀ T) : ExtensionSquare (fullEmbedding S) (fullEmbedding T) where
  sourceFunctor := F
  targetFunctor := extendFunctor F
  basis := componentIso F
  natural f := componentIso_map F f

abbrev binary (F : S.tensorProduct T ⥤₀ U) :
    ExtensionSquare ((fullEmbedding S).box (fullEmbedding T)) (fullEmbedding U) where
  sourceFunctor := F
  targetFunctor := extendFunctor₂ F
  basis x := componentIso₂ F x.1 x.2
  natural f := (natIso₂ F).natural f

abbrev identity (A : FullEmbedding) : ExtensionSquare A A where
  sourceFunctor := ident A.S
  targetFunctor := ident A.T
  basis _ := .refl _ _
  natural _ := (left _).trans (right _).symm

lemma compare_identity {x : A.S} {y : A.T} (f : A.T.homComplex (A.i.obj x) y) :
    (identity A).compare f = f := right _

abbrev comp (F : ExtensionSquare A B) (G : ExtensionSquare B C) : ExtensionSquare A C where
  sourceFunctor := compFunctor G.sourceFunctor F.sourceFunctor
  targetFunctor := compFunctor G.targetFunctor F.targetFunctor
  basis x := (G.basis (F.sourceFunctor.obj x)).trans ((F.basis x).map G.targetFunctor)
  natural {x y} f := by
    change (map G.targetFunctor (F.basis y).val ⊚₀ (G.basis (F.sourceFunctor.obj y)).val) ⊚₀ _ =
      _ ⊚₀ map G.targetFunctor (F.basis x).val ⊚₀ _
    rw [map_compFunctor, map_compFunctor, assoc, G.natural, ← assoc, ← map_mul, F.natural, map_mul,
        assoc]

lemma compare_then (F : ExtensionSquare A B) (G : ExtensionSquare B C)
    {x : A.S} {y : A.T} (f : A.T.homComplex (A.i.obj x) y) :
    (F.comp G).compare f = G.compare (F.compare f) := by
  rw [G.compare_eq, F.compare_eq, map_mul, assoc]
  rfl

end ExtensionSquare

section
variable {z : S} {c : T}

lemma mul_tensor_zero {h : S.homComplex x y}
    (hh : Homogeneous 0 h) (f : S.homComplex y z) (g : T.homComplex b c) (k : T.homComplex a b) :
    (f ⊗₀ g) ⊚₀ (h ⊗₀ k) = (f ⊚₀ h) ⊗₀ (g ⊚₀ k) := by
  induction g using (T.homComplex ..).cx.toGrading.induction with
  | A g g' h h' => simp only [map_add,LinearMap.add_apply,h,h']
  | H d g hg =>
    have hg : Homogeneous d g := hg
    rw [mul_tensor hg hh, koszulSign_comm, zero_koszulSign, one_smul]

lemma zero_tensor_mul {g : T.homComplex b c}
    (hg : Homogeneous 0 g) (f : S.homComplex y z) (h : S.homComplex x y) (k : T.homComplex a b) :
    (f ⊗₀ g) ⊚₀ (h ⊗₀ k) = (f ⊚₀ h) ⊗₀ (g ⊚₀ k) := by
  induction h using (S.homComplex ..).cx.toGrading.induction with
  | A g g' h h' => simp only [map_add,LinearMap.add_apply,h,h']
  | H d h hh =>
    have hh : Homogeneous d h := hh
    rw [mul_tensor hg hh, zero_koszulSign, one_smul]

end

namespace ExtensionSquare

abbrev box (F : ExtensionSquare A C) (G : ExtensionSquare B D) :
    ExtensionSquare (A.box B) (C.box D) where
  sourceFunctor := tensorMap F.sourceFunctor G.sourceFunctor
  targetFunctor := tensorMap F.targetFunctor G.targetFunctor
  basis x := (F.basis x.1).outer (G.basis x.2)
  natural {x y} f := by
    induction f using split with
    | add f g h h' => simp only [map_add,LinearMap.add_apply,h,h']

    | pure f g =>
      change ((F.basis y.1).val ⊗₀ (G.basis y.2).val) ⊚₀ _ =
        _ ⊚₀ ((F.basis x.1).val ⊗₀ (G.basis x.2).val)
      rw [map_tensorMap, map_tensorMap, map_tensorMap, map_tensorMap]
      rw [zero_tensor_mul (G.basis _).gr, mul_tensor_zero (F.basis _).gr,
        F.natural, G.natural]

lemma compare_box (F : ExtensionSquare A C) (G : ExtensionSquare B D)
    {x : A.S} {y : A.T} {z : B.S} {w : B.T}
    (f : A.T.homComplex (A.i.obj x) y) (g : B.T.homComplex (B.i.obj z) w) :
    (F.box G).compare (x := (x, z)) (f ⊗₀ g) = F.compare f ⊗₀ G.compare g := by
  change map (tensorMap F.targetFunctor G.targetFunctor) (f ⊗₀ g) ⊚₀
    ((F.basis x).val ⊗₀ (G.basis z).val) = _
  rw [map_tensorMap, mul_tensor_zero (F.basis _).gr]
  rfl

end ExtensionSquare

end

end OAI.CategoryTheory.TwistedComplex

namespace OAI.CategoryTheory.TwistedComplex

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

variable {S T U V : Morita.BundledCategory} {x y : S} {a b : T} {z w : U} {i j : V}

abbrev associator (S T U : Morita.BundledCategory) :
    (S.tensorProduct T).tensorProduct U ⥤₀ S.tensorProduct (T.tensorProduct U) :=
  { DGFunctor.associator S.underlying.toCategory T.underlying.toCategory
      U.underlying.toCategory with
    obj := fun p => (p.1.1, p.1.2, p.2) }

lemma map_associator (f : S.homComplex x y) (g : T.homComplex a b) (h : U.homComplex z w) :
    map (associator S T U) ((f ⊗₀ g) ⊗₀ h) = f ⊗₀ g ⊗₀ h :=
  Tensor.assocIso_prod _ _ f g h

abbrev invAssociator (S T U : Morita.BundledCategory) :
    S.tensorProduct (T.tensorProduct U) ⥤₀ (S.tensorProduct T).tensorProduct U :=
  { DGFunctor.associatorInv S.underlying.toCategory T.underlying.toCategory U.underlying.toCategory with obj := fun p => ((p.1, p.2.1), p.2.2) }

lemma map_invAssociator (f : S.homComplex x y) (g : T.homComplex a b) (h : U.homComplex z w) :
    map (invAssociator S T U) (f ⊗₀ g ⊗₀ h) = (f ⊗₀ g) ⊗₀ h :=
  Tensor.assocIso_symm_prod _ _ f g h

abbrev swap (S T : Morita.BundledCategory) : S.tensorProduct T ⥤₀ T.tensorProduct S :=
  { DGFunctor.braiding S.underlying.toCategory T.underlying.toCategory with obj := fun p => (p.2, p.1) }

lemma map_swap {f : S.homComplex x y} {g : T.homComplex a b} {d d'} (hf : Homogeneous d f)
    (hg : Homogeneous d' g) :
    map (swap S T) (f ⊗₀ g) = koszulSign d d' • (g ⊗₀ f) :=
  Tensor.symmH_eq _ _ hf hg

abbrev interchange (S T U V : Morita.BundledCategory) :
    (S.tensorProduct T).tensorProduct (U.tensorProduct V) ⥤₀ (S.tensorProduct U).tensorProduct
      (T.tensorProduct V) :=
  compFunctor (invAssociator S U (T.tensorProduct V)) <|
    compFunctor (tensorMap (ident S) <| compFunctor (associator U T V) <|
      compFunctor (tensorMap (swap T U) (ident V)) (invAssociator T U V)) (associator S T (U.tensorProduct V))

lemma map_interchange {d d'} {g : T.homComplex a b} {h : U.homComplex z w}
    (hg : Homogeneous d g) (hh : Homogeneous d' h) (f : S.homComplex x y) (k : V.homComplex i j) :
    map (interchange S T U V) ((f ⊗₀ g) ⊗₀ (h ⊗₀ k)) =
      koszulSign d d' • ((f ⊗₀ h) ⊗₀ (g ⊗₀ k)) := by
  unfold interchange
  rw [map_compFunctor, map_compFunctor, map_associator, map_tensorMap, map_compFunctor,
      map_compFunctor,
    map_invAssociator, map_tensorMap, map_swap hg hh, map_smul, LinearMap.smul_apply,
    map_smul, map_associator, map_smul, map_smul, map_invAssociator, map_ident, map_ident]

@[elab_as_elim]
lemma splitHomogeneous {i j : (S.tensorProduct T)} (w : (S.tensorProduct T).homComplex i j)
    {p : (S.tensorProduct T).homComplex i j → Prop}
    (pure : ∀ (f : S.homComplex i.1 j.1) (g : T.homComplex i.2 j.2) d d',
      Homogeneous d f → Homogeneous d' g → p (f ⊗₀ g))
    (add : ∀ w w', p w → p w' → p (w+w')) : p w :=
  Tensor.ind (X := S.homComplex i.1 j.1) (Y := T.homComplex i.2 j.2) _ pure add

section
open DGCat.HullFunctor.TensorInclusion

abbrev fixL (x : S) (T : Morita.BundledCategory) : T ⥤₀ S.tensorProduct T :=
  { FixedFactor.fixLeft T.underlying.toCategory (B := S.underlying.toCategory) x with obj := fun y => (x, y) }

abbrev fixR (S : Morita.BundledCategory) (y : T) : S ⥤₀ S.tensorProduct T :=
  { FixedFactor.fixRight S.underlying.toCategory (A := T.underlying.toCategory) y with obj := fun x => (x, y) }

lemma map_fixL (x : S) (g : T.homComplex a b) :
    map (fixL x T) g = unit S x ⊗₀ g :=
  FixedFactor.fixLeft_map (A := T.underlying.toCategory) (B := S.underlying.toCategory) (Q := x)
    (f := g)

lemma map_fixR (y : S) (g : T.homComplex a b) :
    map (fixR T y) g = g ⊗₀ unit S y :=
  FixedFactor.fixRight_map (A := S.underlying.toCategory) (B := T.underlying.toCategory) (z := y)
    (f := g)

end

namespace ExtensionSquare
variable (A B C D : FullEmbedding)

abbrev insertL (u : A.S) : ExtensionSquare B (A.box B) where
  sourceFunctor := fixL u B.S
  targetFunctor := fixL (A.i.obj u) B.T
  basis _ := .refl _ _
  natural f := by
    change unit _ _ ⊚₀ _ = _ ⊚₀ unit _ _
    rw [left, right, map_fixL, map_fixL, map_tensorMap, map_unit]

abbrev insertR (v : B.S) : ExtensionSquare A (A.box B) where
  sourceFunctor := fixR A.S v
  targetFunctor := fixR A.T (B.i.obj v)
  basis _ := .refl _ _
  natural f := by
    change unit _ _ ⊚₀ _ = _ ⊚₀ unit _ _
    rw [left, right, map_fixR, map_fixR, map_tensorMap, map_unit]

abbrev reassoc : ExtensionSquare ((A.box B).box C) (A.box (B.box C)) where
  sourceFunctor := associator A.S B.S C.S
  targetFunctor := associator A.T B.T C.T
  basis _ := .refl _ _
  natural f := by
    change unit _ _ ⊚₀ _ = _ ⊚₀ unit _ _
    rw [left, right]
    induction f using split with
    | add _ _ h h' => simp only [map_add,h,h']
    | pure f g =>
      induction f using split with
      | add _ _ h h' => simp only [map_add,LinearMap.add_apply,h,h']
      | pure =>
        rw [map_associator, map_tensorMap, map_tensorMap, map_tensorMap, map_tensorMap,
            map_associator]

abbrev exchange : ExtensionSquare ((A.box B).box (C.box D)) ((A.box C).box (B.box D)) where
  sourceFunctor := interchange A.S B.S C.S D.S
  targetFunctor := interchange A.T B.T C.T D.T
  basis _ := .refl _ _
  natural f := by
    change unit _ _ ⊚₀ _ = _ ⊚₀ unit _ _
    rw [left, right]
    induction f using split with
    | add _ _ h h' => simp only [map_add,h,h']
    | pure f g =>
      induction f using splitHomogeneous with
      | add _ _ h h' => simp only [map_add,LinearMap.add_apply,h,h']
      | pure _ _ _ _ _ hb =>
        induction g using splitHomogeneous with
        | add _ _ h h' => simp only [map_add,h,h']
        | pure _ _ _ _ hc _ =>
          rw [map_interchange hb hc, map_smul,
            map_tensorMap, map_tensorMap, map_tensorMap,
            map_tensorMap, map_tensorMap, map_tensorMap,
            map_interchange (homogeneous_map _ hb) (homogeneous_map _ hc)]

lemma compare_insertL (u : A.S) {x y} (f : B.T.homComplex (B.i.obj x) y) :
    (insertL A B u).compare f = unit A.T (A.i.obj u) ⊗₀ f :=
  (right _).trans (map_fixL (A.i.obj u) f)

lemma compare_insertR (v : B.S) {x y} (f : A.T.homComplex (A.i.obj x) y) :
    (insertR A B v).compare f = f ⊗₀ unit B.T (B.i.obj v) :=
  (right _).trans (map_fixR (B.i.obj v) f)

lemma compare_reassoc {x y}
    (f : ((A.box B).box C).T.homComplex (((A.box B).box C).i.obj x) y) :
    (reassoc A B C).compare f = map (associator A.T B.T C.T) f :=
  right (map (associator A.T B.T C.T) f)

lemma compare_exchange {x y}
    (f : ((A.box B).box (C.box D)).T.homComplex (((A.box B).box (C.box D)).i.obj x) y) :
    (exchange A B C D).compare f = map (interchange A.T B.T C.T D.T) f :=
  right (map (interchange A.T B.T C.T D.T) f)

end ExtensionSquare

end

end OAI.CategoryTheory.TwistedComplex

/-! Representatives and changes of layouts. -/

namespace OAI.CategoryTheory.TwistedComplex

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

variable {S T U : Morita.BundledCategory} {x y z : S}

/-- The chain arrow represents the given class. -/
def Represents {C : Cochain} (f : C) (a : Morita.Cohomology C) := ∃ d : ∂₀ f = 0, C.cl f d = a

lemma rep {C : Cochain} (a : Morita.Cohomology C) : ∃ f, Represents f a := C.surj a

lemma Represents.unique {C : Cochain} {f : C} {a b : Morita.Cohomology C}
    (h : Represents f a) (h' : Represents f b) : a = b := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

lemma Represents.unit (S : Morita.BundledCategory) (x : S) : Represents (unit S x) (S.one x) :=
  ⟨d_unit S x, rfl⟩

lemma Represents.mul {f : S.homComplex y z} {g : S.homComplex x y} {a b}
    (h : Represents f a) (k : Represents g b) : Represents (f ⊚₀ g) (a ⋄ b) := by
  obtain ⟨df, rfl⟩ := h
  obtain ⟨dg, rfl⟩ := k
  erw [Morita.IndexedCategory.mul, Pairing.H_cl]
  exact ⟨_, rfl⟩

lemma rep_homogeneous {C : Cochain} {d} {a : Morita.Cohomology C} (h : Morita.Homogeneous d a) :
    ∃ f, Homogeneous d f ∧ Represents f a :=
  ⟨h.representative.val, h.representative.degree, h.representative.closed,
      h.representative.class_eq⟩

lemma Represents.map (F : S ⥤₀ T) {f : S.homComplex x y} {a}
    (h : Represents f a) : Represents (map F f) (Morita.BundledCategory.StrictFunctor.mapCohomology
        F a) := by
  obtain ⟨df, rfl⟩ := h
  change Represents _ (mapH _ _)
  erw [mapH_cl]
  exact ⟨_, rfl⟩

variable {u v : T}

lemma Represents.outer {f : S.homComplex x y} {g : T.homComplex u v} {a b}
    (h : Represents f a) (k : Represents g b) :
    Represents (f ⊗₀ g) (Morita.crossProduct a b) := by
  obtain ⟨df, rfl⟩ := h
  obtain ⟨dg, rfl⟩ := k
  erw [Morita.crossProduct, Pairing.H_cl]
  exact ⟨_, rfl⟩

lemma Represents.binary (F : S.tensorProduct T ⥤₀ U)
    {f : S.homComplex x y} {g : T.homComplex u v} {a b}
    (h : Represents f a) (k : Represents g b) :
    Represents (TwistedComplex.map F (f ⊗₀ g)) (Morita.BundledCategory.StrictFunctor.mapCohomology₂ F a b) :=
  (h.outer k).map F

variable {x' y' x'' y'' : S}
    (p : ChainIso S x x') (q : ChainIso S y y')

lemma Represents.val : Represents p.val p.iso.val := ⟨p.closed, rfl⟩

lemma Represents.inv : Represents p.inv p.iso.inv := ⟨p.closedInv, rfl⟩

def transportH : S.cohomology x y →ₗ[ℂ] S.cohomology x' y' :=
  (S.underlying.mul q.iso.val).comp (S.underlying.mul.flip p.iso.inv)

lemma Represents.change {f : S.homComplex x y} {a} (h : Represents f a) :
    Represents (change p q f) (transportH p q a) :=
  (Represents.val q).mul (h.mul (.inv p))

lemma change_eq (f : S.homComplex x y) :
    change p q f = q.val ⊚₀ f ⊚₀ p.inv := rfl

lemma transportH_trans (p' : ChainIso S x' x'') (q' : ChainIso S y' y'')
    (a : S.cohomology x y) :
    transportH (p.trans p') (q.trans q') a =
      transportH p' q' (transportH p q a) := by
  obtain ⟨f, h⟩ := rep a
  apply (h.change _ _).unique
  have e : change (p.trans p') (q.trans q') f = change p' q' (change p q f) := by
    change (q'.val ⊚₀ q.val) ⊚₀ f ⊚₀ p.inv ⊚₀ p'.inv =
      q'.val ⊚₀ (q.val ⊚₀ f ⊚₀ p.inv) ⊚₀ p'.inv
    simp only [assoc]
  rw [e]
  exact (h.change _ _).change _ _

lemma transportH_map (F : S ⥤₀ U) (a : S.cohomology x y) :
    transportH (p.map F) (q.map F) (Morita.BundledCategory.StrictFunctor.mapCohomology F a) =
      Morita.BundledCategory.StrictFunctor.mapCohomology F (transportH p q a) := by
  obtain ⟨f, h⟩ := rep a
  symm
  apply ((h.change p q).map F).unique
  rw [change_eq, map_mul, map_mul]
  exact (h.map F).change (p.map F) (q.map F)

variable {u' v' : T}

lemma transportH_outer (g : ChainIso T u u') (k : ChainIso T v v')
    (a : S.cohomology x y) (b : T.cohomology u v) :
    transportH (p.outer g) (q.outer k) (Morita.crossProduct a b) =
    Morita.crossProduct (transportH p q a) (transportH g k b) := by
  obtain ⟨f, h⟩ := rep a
  obtain ⟨s, m⟩ := rep b
  apply ((h.outer m).change _ _).unique
  change Represents ((q.val ⊗₀ k.val) ⊚₀ (f ⊗₀ s) ⊚₀ (p.inv ⊗₀ g.inv)) _
  rw [mul_tensor_zero p.grInv, zero_tensor_mul k.gr]
  exact (h.change p q).outer (m.change g k)

lemma transportH_binary (F : S.tensorProduct T ⥤₀ U)
    (g : ChainIso T u u') (k : ChainIso T v v')
    (a : S.cohomology x y) (b : T.cohomology u v) :
    transportH ((p.outer g).map F) ((q.outer k).map F)
      (Morita.BundledCategory.StrictFunctor.mapCohomology₂ F a b) =
      Morita.BundledCategory.StrictFunctor.mapCohomology₂ F (transportH p q a)
        (transportH g k b) := by
  unfold Morita.BundledCategory.StrictFunctor.mapCohomology₂
  erw [transportH_map, transportH_outer]

lemma transportH_slide {f : S.homComplex x y} {g : S.homComplex x' y'} {a b}
    (h : Represents f a) (k : Represents g b)
    (s : q.val ⊚₀ f = g ⊚₀ p.val) : transportH p q a = b := by
  apply (h.change p q).unique
  rw [change_eq, ← assoc, s, assoc, p.val_inv, right]
  exact k

end

end OAI.CategoryTheory.TwistedComplex
