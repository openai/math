import OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule

/-!
Restriction along a strict functor, transposition and exterior products of differential bimodules.
Bundled categories carry the resulting quasi-functors and actions on cohomology.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Strict dg functors, reindexing, restriction -/

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

open DGCat

abbrev DGFunctor (A : IndexedCategory I) (B : IndexedCategory J) :=
  DGCat.DGFunctor A.toCategory B.toCategory

def IndexedCategory.inclusionFunctor (A : IndexedCategory I) (f : J → I) :
    Morita.DGFunctor (A.restrict f) A where
  obj := f
  map _ _ := Cochain.id _
  map_comp _ _ := rfl
  map_unit _ := rfl

def IndexedCategory.scalar (A : IndexedCategory I) (i : I) : Morita.DGFunctor scalarAlgebra A :=
  TensorUnit.point A.toCategory i

def Bimodule.res (P : Morita.Bimodule A B) (s : Morita.DGFunctor C A) (t : Morita.DGFunctor D B) :
    Morita.Bimodule C D where
  underlying := {
    C := fun l k => P.c (s.obj k) (t.obj l)
    rightAct := fun l l' _ => (P.pairRight _ _ _).arg₂ (t.map l l')
    leftAct := fun _ k k' => (P.pairLeft _ _ _).arg₁ (s.map k k')
    assocLeft := by
      intros
      simp only [Pairing.e_arg₁]

      rw [s.map_comp]
      exact P.underlying.assocLeft ..
    assocRight := by
      intros
      simp only [Pairing.e_arg₂]
      rw [t.map_comp]
      exact P.underlying.assocRight ..
    assoc' := by
      intros
      simp only [Pairing.e_arg₁, Pairing.e_arg₂]
      exact P.underlying.assoc' ..
  }
  unital := by
    constructor
    · intro k l x
      change (P.pairRight _ _ _).e x (t.map l l (D.toCategory.unit l)) = x
      rw [t.map_unit]
      exact P.unital.a ..
    · intro l k x
      change (P.pairLeft _ _ _).e (s.map k k (C.toCategory.unit k)) x = x
      rw [s.map_unit]
      exact P.unital.b ..

abbrev Bimodule.resL (P : Morita.Bimodule A B) (s : Morita.DGFunctor C A) : Morita.Bimodule C B :=
  P.res s (.id _)

abbrev Bimodule.resR (P : Morita.Bimodule A B) (t : Morita.DGFunctor D B) : Morita.Bimodule A D :=
  P.res (.id _) t

abbrev Bimodule.sub (P : Morita.Bimodule A B) (s : K → I) (t : L → J) :=
  P.res (A.inclusionFunctor s) (B.inclusionFunctor t)

def PointedBimodule.restrict (s : Morita.DGFunctor C A) (t : Morita.DGFunctor D B) (k l)
    (P : PointedBimodule A B (s.obj k) (t.obj l)) : PointedBimodule C D k l :=
  ⟨P.bimodule.res s t, P.point, P.point_degree⟩

def toQuasiFunctor (F : Morita.DGFunctor A B) : QuasiFunctor A B F.obj where
  bimodule := B.diagonal.resL F
  mark i := B.one (F.obj i)
  degree_mark i := B.one_degree (F.obj i)
  universal i j := B.identity.universal (F.obj i) j

def IndexedCategory.inclusion (A : IndexedCategory I) (s : J → I) :
    QuasiFunctor (A.restrict s) A s :=
  toQuasiFunctor (A.inclusionFunctor s)

def IndexedCategory.unit (A : IndexedCategory I) (i : I) :
    QuasiFunctor scalarAlgebra A (fun _ => i) :=
  toQuasiFunctor (A.scalar i)

lemma toQuasiFunctor_cohomology (F : Morita.DGFunctor A B) (i i') (x : A.cohomHom i i') :
    (toQuasiFunctor F).mapCohomology x = mapH (F.map i i') x := by
  apply ((toQuasiFunctor F).universal ..).injective
  dsimp only
  rw [QuasiFunctor.lift_mark]
  have e : x ▷ (toQuasiFunctor F).mark i = mapH (F.map i i') x ⋄ B.one (F.obj i) := by
    obtain ⟨_, _, rfl⟩ := (A.homComplex i i').surj x
    rfl
  rw [e, cohomComp_id]
  exact (id_cohomComp _).symm

variable {f : I → J}

def QuasiFunctor.res (F : QuasiFunctor A B f) (s : Morita.DGFunctor C A) :
    QuasiFunctor C B (f ∘ s.obj) :=
  ⟨F.bimodule.resL s, fun k => F.mark (s.obj k), fun _ => F.degree_mark _, fun _ => F.universal _⟩

private lemma target_cast (F : QuasiFunctor A B f) (i j) (e : f i = j) :
    let z := Eq.mp (congrArg (F.bimodule.cohomology i) e) (F.mark i)
    Homogeneous 0 z ∧ ∀ j', Function.Bijective fun x : B.cohomHom j' j => z ◁ x := by
  cases e
  exact ⟨F.degree_mark _, F.universal _⟩

def QuasiFunctor.sub (F : QuasiFunctor A B f) (s : K → I) (t : L → J)
    (g : K → L) (e : ∀ k, f (s k) = t (g k) := by intro; rfl) :
    QuasiFunctor (A.restrict s) (B.restrict t) g where
  bimodule := F.bimodule.sub s t
  mark k := Eq.mp (congrArg (F.bimodule.cohomology (s k)) (e k)) (F.mark (s k))
  degree_mark k := (target_cast F _ _ (e k)).1
  universal k l := (target_cast F _ _ (e k)).2 (t l)

def QuasiFunctor.endAt (F : QuasiFunctor A B f) (i : I) :
    AlgebraMorphism (A.endAlgebra i) (B.endAlgebra (f i)) :=
  F.sub _ _ id

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

/-- View the same bimodule from the opposite side. -/
def Bimodule.transpose (P : Morita.Bimodule A B) : Morita.Bimodule B.op A.op where
  underlying := {
    C := P.c
    leftAct := fun _ _ _ => (P.pairRight ..).braided
    rightAct := fun _ _ _ => (P.pairLeft ..).braided
    assocLeft := @fun a i j k q p x =>
      Pairing.braided_assoc (P.pairRight ..) (B.compPair ..) (P.pairRight ..) (P.pairRight ..)
        (fun _ _ _ => (P.underlying.assocRight ..).symm) x p q
    assocRight := @fun i j k b x q p =>
      Pairing.braided_assoc (A.compPair ..) (P.pairLeft ..) (P.pairLeft ..) (P.pairLeft ..)
        (fun _ _ _ => (P.underlying.assocLeft ..).symm) p q x
    assoc' := @fun _ _ _ _ q x p =>
      (Pairing.braided_assoc (P.pairLeft ..) (P.pairRight ..) (P.pairRight ..) (P.pairLeft ..)
        (fun _ _ _ => P.underlying.assoc' ..) p x q).symm
  }
  unital := {
    a := by
      intro j i x
      change (P.pairLeft ..).braided.e x (A.id _) = x
      induction x using (P.c ..).cx.toGrading.induction with
      | A => simp [*]
      | H _ _ h =>
        rw [Pairing.braided_apply _ (A.id_degree _) h, zero_koszulSign, one_smul]
        exact P.unital.b ..
    b := by
      intro i j x
      change (P.pairRight ..).braided.e (B.id _) x = x
      induction x using (P.c ..).cx.toGrading.induction with
      | A => simp [*]
      | H _ _ h =>
        rw [Pairing.braided_apply _ h (B.id_degree _), koszulSign_zero, one_smul]
        exact P.unital.a ..
  }

def PointedBimodule.op {i j} (P : PointedBimodule A B i j) : PointedBimodule B.op A.op j i :=
  ⟨P.bimodule.transpose, P.point, P.point_degree⟩

def oppositeModule (P : Morita.LeftModule A) : Morita.RightModule A.op :=
  P.transpose.resL (scalarAlgebra.op.scalar ())

def PointedBimodule.oppositeModule {i} (P : PointedLeftModule A i) : PointedRightModule A.op i :=
  ⟨Morita.oppositeModule P.bimodule, P.point, P.point_degree⟩

def oppositeClass (P : Morita.LeftModule A) {i} :
    CohomologyMap (P.c i ()) ((oppositeModule P).c () i) :=
  CohomologyMap.id _

def opposite (A : IndexedCategory I) {i j} :
    CohomologyMap (A.homComplex i j) (A.op.homComplex j i) :=
  CohomologyMap.id _

theorem oppositeClass_action {P : Morita.LeftModule A} {i j} {f : A.cohomHom i j}
    {x : P.cohomology i ()} {g h}
    (hf : Homogeneous g f) (hx : Homogeneous h x) :
    oppositeClass P x ◁ opposite A f = koszulSign g h • oppositeClass P (f ▷ x) := by
  change (P.pairLeft ..).braided.H.e x f = koszulSign g h • (P.pairLeft ..).H.e f x
  exact Pairing.braided_H _ hf hx

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! Opposite on morphisms of matrices. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
  {i i' : I} {j j' : J} {k k' : K} {l : L}
variable {p q : Degree}

lemma chainMap_preserves_degree {X Y : Cochain} (f : Hom X Y) {x} (h : x ∈ X.G p) :
    f x ∈ Y.G p :=
  f.preservesDegree h

namespace BimoduleMap
variable {P Q : Morita.Bimodule A B}

def ofComponents (f : ∀ i j, Hom (P.c i j) (Q.c i j))
    (left : ∀ i i' j x y, f i' j ((P.pairLeft i i' j).e x y) =
      (Q.pairLeft i i' j).e x (f i j y))
    (right : ∀ i j j' x y, f i j' ((P.pairRight i j j').e x y) =
      (Q.pairRight i j j').e (f i j x) y) :
    BimoduleMap P Q :=
  ⟨⟨fun j i => f i j, fun _ _ _ => right _ _ _, fun _ _ _ => left _ _ _⟩⟩

lemma extendsLeft (f : BimoduleMap P Q) (x : A.homComplex i i') (y : P.c i j) :
    f.app i' j ((P.pairLeft i i' j).e x y) =
      (Q.pairLeft i i' j).e x (f.app i j y) :=
  f.underlying.left_natural ..

lemma extendsRight (f : BimoduleMap P Q) (x : P.c i j) (y : B.homComplex j' j) :
    f.app i j' ((P.pairRight i j j').e x y) =
      (Q.pairRight i j j').e (f.app i j x) y :=
  f.underlying.right_natural ..

private lemma changeSides {X Y Z X' Y' Z' : Cochain}
    (s : Pairing X Y Z) (t : Pairing X' Y' Z')
    (f : Hom X X') (g : Hom Y Y') (h : Hom Z Z')
    (e : ∀ x y, h (s.e x y) = t.e (f x) (g y))
    (y : Y) (x : X) :
    h (s.braided.e y x) = t.braided.e (g y) (f x) := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hx =>
    induction y using Y.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ hy =>
      rw [Pairing.braided_apply s hx hy,
        Pairing.braided_apply t (chainMap_preserves_degree f hx) (chainMap_preserves_degree g hy), CochainMap.map_smul, e]

def transpose (f : BimoduleMap P Q) : BimoduleMap P.transpose Q.transpose :=
  ofComponents (fun j i => f.app i j)
    (fun j j' i =>
      changeSides (P.pairRight i j j') (Q.pairRight ..) (f.app ..)
        (CochainMap.id _) (f.app ..) f.extendsRight)
    (fun j i i' =>
      changeSides (P.pairLeft i i' j) (Q.pairLeft ..) (CochainMap.id _)
        (f.app ..) (f.app ..) f.extendsLeft)

lemma QuasiIso.transpose {f : BimoduleMap P Q} (h : f.QuasiIso) : f.transpose.QuasiIso :=
  fun j i => h i j

end BimoduleMap

def IndexedCategory.oppositeMap (A : IndexedCategory I) :
    Hom (A.homComplex i i') (A.op.homComplex i' i) :=
  CochainMap.id _

lemma IndexedCategory.oppositeMap_bijective (A : IndexedCategory I) :
    Function.Bijective (A.oppositeMap (i := i) (i' := i')) :=
  Function.bijective_id

namespace Bimodule
variable (P : Morita.Bimodule A B) {Q : Morita.Bimodule A B}

def transposeC : Hom (P.c i j) (P.transpose.c j i) :=
  CochainMap.id _

lemma transposeC_bijective :
    Function.Bijective (P.transposeC (i := i) (j := j)) :=
  Function.bijective_id

lemma transpose_pairLeft {x y}
    (hx : x ∈ (P.c i j).G p) (hy : y ∈ (B.homComplex j' j).G q) :
    (P.transpose.pairLeft j j' i).e (B.oppositeMap y) (P.transposeC x) =
      koszulSign p q • P.transposeC ((P.pairRight i j j').e x y) :=
  (P.pairRight ..).braided_apply hx hy

lemma transpose_pairRight {x y}
    (hx : x ∈ (A.homComplex i i').G p) (hy : y ∈ (P.c i j).G q) :
    (P.transpose.pairRight j i i').e (P.transposeC y) (A.oppositeMap x) =
      koszulSign p q • P.transposeC ((P.pairLeft i i' j).e x y) :=
  (P.pairLeft ..).braided_apply hx hy

def transposeH : CohomologyMap (P.c i j) (P.transpose.c j i) :=
  CohomologyMap.id _

lemma transposeH_bijective :
    Function.Bijective (P.transposeH (i := i) (j := j)) :=
  Function.bijective_id

lemma transposeH_cl {x : P.c i j} (hx : (P.c i j).d x = 0) :
    P.transposeH ((P.c i j).cl x hx) =
      (P.transpose.c j i).cl (P.transposeC x) (map_closed P.transposeC hx) := rfl

lemma transpose_leftAction {x : P.cohomology i j} {y : B.cohomHom j' j}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    opposite B y ▷ P.transposeH x = koszulSign p q • P.transposeH (x ◁ y) :=
  (P.pairRight ..).braided_H hx hy

lemma transpose_rightAction {x : A.cohomHom i i'} {y : P.cohomology i j}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    P.transposeH y ◁ opposite A x = koszulSign p q • P.transposeH (x ▷ y) :=
  (P.pairLeft ..).braided_H hx hy

end Bimodule

variable {P Q : Morita.Bimodule A B}

lemma BimoduleMap.transpose_h (f : BimoduleMap P Q) (x : P.cohomology i j) :
    f.transpose.mapCohomology (P.transposeH x) = Q.transposeH (f.mapCohomology x) := rfl

namespace Zigzag
variable {e : Bool}

def op {P Q : Morita.Bimodule A B} : Zigzag e P Q → Zigzag e P.transpose Q.transpose
  | .forward f h => .forward f.transpose (fun he => (h he).transpose)
  | .backward f h => .backward f.transpose h.transpose
  | .trans z w => .trans z.op w.op

lemma op_cohomMap (z : Zigzag e P Q) (x : P.cohomology i j) :
    z.op.cohomMap (P.transposeH x) = Q.transposeH (z.cohomMap x) := by
  induction z with
  | forward => simp only [op,forward_cohomMap,BimoduleMap.transpose_h]
  | backward f h =>
    apply (f.transpose.bij h.transpose j i).injective
    simp [op, BimoduleMap.transpose_h]
  | trans => simp [op, *]

end Zigzag

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## External tensor -/

variable {X Y : Cochain}

def crossProduct : Cohomology X →ₗ[ℂ] Cohomology Y →ₗ[ℂ] Cohomology (tensor X Y) :=
  (product X Y).H.e

lemma Homogeneous.crossProduct {r s} {x : Cohomology X} {y : Cohomology Y}
    (hx : Homogeneous r x) (hy : Homogeneous s y) : Homogeneous (r+s) (crossProduct x y) :=
  (product X Y).H.deg hx hy

lemma Homogeneous.crossProduct_zero {x : Cohomology X} {y : Cohomology Y}
    (hx : Homogeneous 0 x) (hy : Homogeneous 0 y) : Homogeneous 0 (Morita.crossProduct x y) :=
  zero_add (0 : Degree) ▸ hx.crossProduct hy

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

variable (P : Morita.Bimodule A C) (Q : Morita.Bimodule B D)

private lemma pair_left {X' Y' Z W : Cochain} (p : Pairing X Z X') (q : Pairing Y W Y')
    (x : X) {y} (gy : y ∈ Y.G 0) (z w) :
    (Tensor.pair p q).e ((product X Y).e x y) ((product Z W).e z w) =
      (product X' Y').e (p.e x z) (q.e y w) := by
  induction z using Z.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ h => rw [Tensor.pair_eq _ _ gy h, zero_koszulSign, one_smul]

private lemma pair_right {X' Y' Z W : Cochain} (p : Pairing X Z X') (q : Pairing Y W Y')
    (x y) {z} (gz : z ∈ Z.G 0) (w) :
    (Tensor.pair p q).e ((product X Y).e x y) ((product Z W).e z w) =
      (product X' Y').e (p.e x z) (q.e y w) := by
  induction y using Y.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ h => rw [Tensor.pair_eq _ _ h gz,koszulSign_zero,one_smul]

private def externalBimodule (P : Morita.Bimodule A C) (Q : Morita.Bimodule B D) :
    BigradedDG.Bimodule (C ⊠ D).semicategory (A ⊠ B).semicategory where
  C u v := tensor (P.c v.1 u.1) (Q.c v.2 u.2)
  leftAct u v v' :=
    Tensor.pair (P.pairLeft v.1 v'.1 u.1) (Q.pairLeft v.2 v'.2 u.2)
  rightAct u u' v :=
    Tensor.pair (P.pairRight v.1 u'.1 u.1) (Q.pairRight v.2 u'.2 u.2)
  assocLeft := by
    intro u v v' v'' x y z
    symm
    change (Tensor.pair _ _).e
      ((Tensor.pair (A.compPair ..) (B.compPair ..)).e x y) z = _
    apply Tensor.pair_square
    · exact fun _ _ _ => (P.underlying.assocLeft ..).symm
    · exact fun _ _ _ => (Q.underlying.assocLeft ..).symm
  assocRight := by
    intro u u' u'' v x y z
    symm
    change _ = (Tensor.pair _ _).e x
      ((Tensor.pair (C.compPair ..) (D.compPair ..)).e y z)
    apply Tensor.pair_square
    · exact fun _ _ _ => (P.underlying.assocRight ..).symm
    · exact fun _ _ _ => (Q.underlying.assocRight ..).symm
  assoc' := by
    intros
    apply Tensor.pair_square
    · exact fun _ _ _ => P.underlying.assoc' ..
    · exact fun _ _ _ => Q.underlying.assoc' ..

def Bimodule.tensor (P : Morita.Bimodule A C) (Q : Morita.Bimodule B D) :
    Morita.Bimodule (A ⊠ B) (C ⊠ D) where
  underlying := externalBimodule P Q
  unital := by
    constructor
    · intro v u x
      change (Tensor.pair (P.pairRight v.1 u.1 u.1) (Q.pairRight v.2 u.2 u.2)).e x
        ((product _ _).e (C.id u.1) (D.id u.2)) = x
      change (BigradedDG.tensor _ _).V at x
      induction x using Tensor.induction with
      | _zero => simp
      | _add => simp [*]
      | _prod x y =>
        rw [pair_right _ _ _ _ (C.id_degree u.1)]
        exact congrArg₂ (fun a b => (product _ _).e a b)
          (P.unital.a v.1 u.1 x) (Q.unital.a v.2 u.2 y)
    · intro u v x
      change (Tensor.pair (P.pairLeft v.1 v.1 u.1) (Q.pairLeft v.2 v.2 u.2)).e
        ((product _ _).e (A.id v.1) (B.id v.2)) x = x
      change (BigradedDG.tensor _ _).V at x
      induction x using Tensor.induction with
      | _zero => simp
      | _add => simp [*]
      | _prod x y =>
        rw [pair_left _ _ _ (B.id_degree v.2)]
        exact congrArg₂ (fun a b => (product _ _).e a b)
          (P.unital.b u.1 v.1 x) (Q.unital.b u.2 v.2 y)

private lemma tensorPair_bijective {X' Y' Z W : Cochain} (p : Pairing X Z X') (q : Pairing Y W Y')
    (x : X) (cx : X.d x = 0) (y : Y) (cy : Y.d y = 0) (gy : y ∈ Y.G 0)
    (f : Hom Z X') (g : Hom W Y') (hf : ∀ z, p.e x z = f z) (hg : ∀ w, q.e y w = g w)
    (qf : f.QuasiIso) (qg : g.QuasiIso) :
    Function.Bijective fun u =>
      (Tensor.pair p q).H.e (crossProduct (X.cl x cx) (Y.cl y cy)) u := by
  have e (u : Cohomology (tensor Z W)) :
      (Tensor.pair p q).H.e (crossProduct (X.cl x cx) (Y.cl y cy)) u =
        mapH (Tensor.map f g) u := by
    obtain ⟨z, hz, rfl⟩ := (tensor Z W).surj u
    rw [crossProduct, Pairing.H_cl, Pairing.H_cl, mapH_cl]
    apply Cochain.cl_congr
    clear hz
    induction z using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod => rw [pair_left _ _ _ gy,hf,hg,Tensor.map_prod]
  simp only [e]
  exact mapH_bijective _ (Tensor.quasi _ _ qf qg)

def PointedBimodule.externalTensor {i j k l} (U : PointedBimodule A C i k)
    (V : PointedBimodule B D j l) :
    PointedBimodule (A ⊠ B) (C ⊠ D) (i, j) (k, l) :=
  ⟨U.bimodule.tensor V.bimodule, crossProduct U.point V.point,
      U.point_degree.crossProduct_zero V.point_degree⟩

def QuasiFunctor.tensor {f : I → K} {g : J → L} (F : QuasiFunctor A C f) (G : QuasiFunctor B D g) :
    QuasiFunctor (A ⊠ B) (C ⊠ D) (Prod.map f g) where
  bimodule := F.bimodule.tensor G.bimodule
  mark v := crossProduct (F.mark v.1) (G.mark v.2)
  degree_mark v := (F.degree_mark v.1).crossProduct_zero (G.degree_mark v.2)
  universal := by
    rintro ⟨i, j⟩ ⟨k, l⟩
    change Function.Bijective fun x =>
      (Tensor.pair (F.bimodule.pairRight i (f i) k) (G.bimodule.pairRight j (g j) l)).H.e
        (crossProduct (F.mark i) (G.mark j)) x
    rw [← (F.degree_mark i).representative.class_eq, ← (G.degree_mark j).representative.class_eq]
    exact tensorPair_bijective _ _ _ _ _ _ (G.degree_mark j).representative.degree
      ((F.represent i).hom k) ((G.represent j).hom l)
      (fun _ => rfl) (fun _ => rfl)
      (F.represent_quasi i k) (G.represent_quasi j l)

def AlgebraMorphism.prod {S T U V : DGAlgebra} (F : AlgebraMorphism S U) (G : AlgebraMorphism T V) :
    AlgebraMorphism (S.tensor T) (U.tensor V) :=
  (F.tensor G).endAt ((), ())

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} (A : IndexedCategory I) (B : IndexedCategory J)

def IndexedCategory.leftFactor (j : J) : DGFunctor A (A ⊠ B) where
  obj i := (i, j)
  map i i' := let p := product (A.homComplex i i') (B.homComplex j j)
              {
    map := p.e.flip (B.id j)
    preservesDegree h _ m := add_zero h ▸ p.deg m (B.id_degree j)
    comm x := by
      change p.e _ _ = (BigradedDG.tensor _ _).d (p.e x _)
      rw [p.deriv, B.id_closed, map_zero, add_zero] }
  map_unit _ := rfl
  map_comp := by
    intro i i' i'' x y
    induction y using (A.homComplex i i').cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h =>
      change _ = (Tensor.pair (A.compPair ..) (B.compPair ..)).e ((product ..).e _ _)
        ((product ..).e _ _)
      rw [Tensor.pair_eq _ _ (B.id_degree j) h, zero_koszulSign, one_smul, B.id_comp]
      rfl

def IndexedCategory.rightFactor (i : I) : DGFunctor B (A ⊠ B) where
  obj j := (i, j)
  map j j' := let p := product (A.homComplex i i) (B.homComplex j j')
              {
    map := p.e (A.id i)
    preservesDegree h _ m := zero_add h ▸ p.deg (A.id_degree i) m
    comm x := by
      change p.e _ _ = (BigradedDG.tensor _ _).d (p.e _ x)
      rw [p.diff (A.id_degree i), A.id_closed, sign_zero, map_zero, one_smul, LinearMap.zero_apply, zero_add] }
  map_unit _ := rfl
  map_comp := by
    intro j j' j'' x y
    induction x using (B.homComplex j' j'').cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h =>
      change _ = (Tensor.pair (A.compPair ..) (B.compPair ..)).e ((product ..).e _ _)
        ((product ..).e _ _)
      rw [Tensor.pair_eq _ _ h (A.id_degree i), koszulSign_zero, one_smul, A.id_comp]
      rfl

variable {A B} {C : IndexedCategory K}

variable (P : Morita.Bimodule (A ⊠ B) C) (k : K)

namespace Bimodule
variable {i i' : I} {j j' : J}

private abbrev firstAction (j : J) (i i') :
    Pairing (A.homComplex i i') (P.c (i, j) k) (P.c (i', j) k) :=
  (P.resL (A.leftFactor B j)).pairLeft i i' k

private abbrev secondAction (i : I) (j j') :
    Pairing (B.homComplex j j') (P.c (i, j) k) (P.c (i, j') k) :=
  (P.resL (A.rightFactor B i)).pairLeft j j' k

private lemma interchange {s t} {x} (hx : x ∈ (A.homComplex i i').G s)
    {y} (hy : y ∈ (B.homComplex j j').G t) (z) :
    (secondAction P k i' _ _).e y ((firstAction P k j _ _).e x z) =
      koszulSign t s • (firstAction P k j' _ _).e x ((secondAction P k i _ _).e y z) := by

  change (P.underlying.leftAct k (i', j) (i', j')).e ((product ..).e (A.id i') y)
      ((P.underlying.leftAct k (i, j) (i', j)).e ((product ..).e x (B.id j)) z) =
    koszulSign t s • (P.underlying.leftAct k (i, j') (i', j')).e ((product ..).e x (B.id j'))
      ((P.underlying.leftAct k (i, j) (i, j')).e ((product ..).e (A.id i) y) z)
  erw [P.underlying.assocLeft, P.underlying.assocLeft]
  suffices e :
      (Tensor.pair (A.compPair i i' i') (B.compPair j j j')).e
          ((product ..).e (A.id i') y) ((product ..).e x (B.id j)) =
      koszulSign t s • (Tensor.pair (A.compPair i i i') (B.compPair j j' j')).e
          ((product ..).e x (B.id j')) ((product ..).e (A.id i) y) by
    erw [← LinearMap.smul_apply, ← map_smul]
    exact congrArg (fun a => (P.underlying.leftAct k (i, j) (i', j')).e a z) e
  rw [Tensor.pair_eq (A.compPair ..) (B.compPair ..) hy hx,
    Tensor.pair_eq (A.compPair ..) (B.compPair ..) (B.id_degree j') (A.id_degree i), zero_koszulSign, one_smul,
    A.comp_id, A.id_comp, B.comp_id, B.id_comp]

private lemma commute (x : A.homComplex i i') (y : B.homComplex j j') (z : P.c (i, j) k) :
    (secondAction P k i' _ _).braided.e ((firstAction P k j _ _).e x z) y =
    (firstAction P k j' _ _).e x ((secondAction P k i _ _).braided.e z y) := by
  induction x using (A.homComplex i i').cx.toGrading.induction with
  | A => simp [*]
  | H s x hx =>
   induction y using (B.homComplex j j').cx.toGrading.induction with
   | A => simp [*]
   | H t y hy =>
    induction z using (P.c ..).cx.toGrading.induction with
    | A => simp [*]
    | H u z hz =>
      rw [Pairing.braided_apply _ hy ((firstAction ..).deg hx hz), Pairing.braided_apply _ hy hz,
          interchange _ _ hx hy, map_smul, smul_smul, koszulSign_add, mul_right_comm, koszulSign_sq,
          one_mul]

private lemma assoc {j'' : J} (x : B.homComplex j j') (y : B.homComplex j' j'') (z : P.c (i, j) k) :
    (secondAction P k i _ _).braided.e z ((B.compPair ..).braided.e x y) =
    (secondAction P k i _ _).braided.e ((secondAction P k i _ _).braided.e z x) y := by
  induction x using (B.homComplex ..).cx.toGrading.induction with
  | A => simp [*]
  | H s x hx =>
   induction y using (B.homComplex ..).cx.toGrading.induction with
   | A => simp [*]
   | H t y hy =>
    induction z using (P.c ..).cx.toGrading.induction with
    | A => simp [*]
    | H u z hz =>
      rw [Pairing.braided_apply _ hy hx, map_smul, Pairing.braided_apply _
          ((B.compPair ..).deg hy hx) hz,
        Pairing.braided_apply _ hx hz, map_smul, LinearMap.smul_apply, Pairing.braided_apply _ hy ((secondAction ..).deg hx hz),
        add_koszulSign, koszulSign_add, smul_smul, smul_smul, ← mul_assoc, mul_comm]
      congr 1
      exact ((P.resL (A.rightFactor B i)).underlying.assocLeft ..).symm

private lemma secondAction_unit (z : P.c (i, j) k) :
    (secondAction P k i _ _).braided.e z (B.id j) = z := by
  induction z using (P.c ..).cx.toGrading.induction with
  | A => simp [*]
  | H _ _ h =>
    rw [Pairing.braided_apply _ (B.id_degree j) h, zero_koszulSign, one_smul]
    exact (P.resL (A.rightFactor B i)).unital.b ..

def split : Morita.Bimodule A B.op where
  underlying := {
    C := fun j i => P.c (i, j) k
    leftAct := firstAction P k
    rightAct := fun _ _ _ => (secondAction P k _ _ _).braided
    assocLeft := by
      intro j; intros
      exact (P.resL (A.leftFactor B j)).underlying.assocLeft ..
    assocRight := by intros; exact assoc ..
    assoc' := by intros; exact commute ..
  }
  unital := {
    a := by intro i j z; exact secondAction_unit ..
    b := by intro j i z; exact (P.resL (A.leftFactor B j)).unital.b ..
  }

end Bimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

structure BundledCategory where
  Obj : Type
  underlying : IndexedCategory Obj

instance : CoeSort BundledCategory Type := ⟨BundledCategory.Obj⟩

namespace BundledCategory
variable (S T U : BundledCategory)

abbrev cohomology := S.underlying.cohomHom

abbrev homComplex := S.underlying.homComplex

abbrev one := S.underlying.one

abbrev Iso := CohomologyIso S.underlying

abbrev op : BundledCategory := ⟨_, S.underlying.op⟩

abbrev tensorProduct : BundledCategory := ⟨_, S.underlying ⊠ T.underlying⟩

def Generates {I : Type*} (f : I → S) : Prop :=
  ∀ (M : Morita.RightModule S.underlying), (∀ i, Subsingleton (M.cohomology () (f i))) →
    ∀ j, Subsingleton (M.cohomology () j)

/-- A grade-changing isomorphism. -/
structure ShiftedIso (x y : S) (g : Degree) where
  val : S.cohomology x y
  inv : S.cohomology y x
  gr : Homogeneous g val
  grInv : Homogeneous (-g) inv
  cancel : AreInverses val inv

structure Shift where
  obj : Degree → S → S
  iso : ∀ g x, S.ShiftedIso x (obj g x) g

abbrev StrictFunctor := DGFunctor S.underlying T.underlying

structure QuasiFunctor where
  obj : S → T
  underlying : Morita.QuasiFunctor S.underlying T.underlying obj

end BundledCategory

scoped infixr:25 " ⥤₀ " => BundledCategory.StrictFunctor
scoped infixr:25 " ⥤ₕ " => BundledCategory.QuasiFunctor

namespace BundledCategory
variable {S T U : BundledCategory}

abbrev StrictFunctor.toQuasiFunctor (F : S ⥤₀ T) : S ⥤ₕ T := ⟨_, Morita.toQuasiFunctor F⟩

abbrev StrictFunctor.mapCohomology (F : S ⥤₀ T) {x y} :
    CohomologyMap (S.homComplex x y) (T.homComplex (F.obj x) (F.obj y)) :=
  CohomologyMap.ofMap (F.map x y)

abbrev StrictFunctor.mapCohomology₂ (F : S.tensorProduct T ⥤₀ U) {s s' t t'}
    (x : S.cohomology s s') (y : T.cohomology t t') : U.cohomology (F.obj (s, t))
      (F.obj (s', t')) :=
  StrictFunctor.mapCohomology F (x := (s, t)) (y := (s', t')) (crossProduct x y)

abbrev QuasiFunctor.mapCohomology (F : S ⥤ₕ T) {x y} :
    CohomologyMap (S.homComplex x y) (T.homComplex (F.obj x) (F.obj y)) :=
  F.underlying.mapCohomology

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita
