import OAI.CategoryTheory.BigradedDG.SquareZero.BaseDiagram
import OAI.CategoryTheory.GroupoidCoefficients.WeightFiltration
import OAI.RepresentationTheory.Graded.MatrixSystem

/-!
A natural comparison on coefficients controls the two actions and the evaluation on a singly marked
object.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct Classical

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

open OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {L : SlotSystem J}

section

variable {U V W X Y Z : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

private lemma factorization_product {A B : Type}
    [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]
    {z : Grading ℂ X} {w : Grading ℂ V}
    {b : U →ₗ[ℂ] V →ₗ[ℂ] W} {c : X →ₗ[ℂ] Y →ₗ[ℂ] Z}
    (a₀ : AlgebraGrading A) (b₀ : AlgebraGrading B)
    {f : U →ₗ[ℂ] A} {g : V →ₗ[ℂ] A} {h : W →ₗ[ℂ] A}
    {j : X →ₗ[ℂ] B} {k : Y →ₗ[ℂ] B} {l : Z →ₗ[ℂ] B}
    (dj : OAI.RepresentationTheory.Graded.PreservesDegree z b₀.toGrading j) (dg : OAI.RepresentationTheory.Graded.PreservesDegree w a₀.toGrading g)
    (eq : ∀ u v, h (b u v) = f u * g v)

    (eq' : ∀ x y, l (c x y) = j x * k y)
    (s t) :
    TensorProduct.map h l (tensorPair z w b c s t) =
      (show GradedTensor a₀ b₀ from TensorProduct.map f j s) *
      (show GradedTensor a₀ b₀ from TensorProduct.map g k t) := by
  rw [GradedTensor.mul_tensor]
  induction s using tensor_ind_right z with
  | _zero => simp
  | add => simp only [map_add, LinearMap.add_apply, *]
  | tmul i u x hx =>
    induction t with
    | add => simp only [map_add, *]
    | tmul =>
      rw [tensor_left _ _ hx]
      simp only [TensorProduct.map_tmul]
      rw [tensor_left _ _ (dj hx), eq, eq', dg.scale]
      rfl

end

variable {D E : TensorCoefficients J} {α : D.Action L O}
  {x y a b : J}

structure CoefficientComparison (φ : D.Hom E) (β : E.Action L O) (K : KernelSystem α) where
  coefficientMap (x : J) (d : Bool) : K.obj x d →ₗ[ℂ] E.A x
  map_action (x : J) (d : Bool) :
    ChainCompatible (K.obj x d).cx (E.dg x).toComplex (coefficientMap x d)
  along (x : J) (d : Bool) :
    IntertwinesAlong (groupDiagonal _) (K.act x d) (β.act x) (coefficientMap x d)
  null (x : J) (t) :
    coefficientMap x false t = φ.app x (chainMap (K.eval x) t)
  left (x : J) (d : Bool) (a t) :
    coefficientMap x d ((K.bimoduleActions x d).left a t) = φ.app x a * coefficientMap x d t
  right (x : J) (d : Bool) (t a) :
    coefficientMap x d ((K.bimoduleActions x d).right t a) = coefficientMap x d t * φ.app x a

variable {φ : D.Hom E} {β : E.Action L O} {K : KernelSystem α}

def CoefficientComparison.productMap (s : CoefficientComparison φ β K)
    {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (d : ChargeSplit i j k) :
    K.obj x i →ₗ[ℂ] GradedTensor (underlyingGrading (E.dg a)) (underlyingGrading (E.dg b)) :=
  TensorProduct.map (s.coefficientMap a j) (s.coefficientMap b k) ∘ₗ chainMap (K.split c d)

structure NaturalComparison (φ : D.Hom E) (β : E.Action L O)
    (K : KernelSystem α) extends CoefficientComparison φ β K where
  map {x y : J} {f : x ⟶ y} (hf : Active f) (d t) :
    E.map hf (coefficientMap x d t) = coefficientMap y d (chainMap (K.map hf d) t)
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (t) :
    E.split c (coefficientMap x true t) = toCoefficientComparison.productMap c .left t + toCoefficientComparison.productMap c .right t

namespace CoefficientComparison
variable (s : CoefficientComparison φ β K)

section
variable {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {i j k} (d : ChargeSplit i j k)

private lemma map_split (φ : D.Hom E) (u : D.A x) :
    E.split c (φ.app x u) =
      TensorProduct.map (φ.app a).toLinearMap (φ.app b).toLinearMap (D.split c u) :=
  (φ.split c u).trans ((φ.dmap a).tensor_apply (φ.dmap b) _).symm

private lemma commutes_left (u t) :
    s.productMap c d ((K.bimoduleActions x i).left u t) =
      E.split c (φ.app x u) * s.productMap c d t := by
  unfold productMap
  rw [map_split]
  erw [LinearMap.comp_apply, K.left_split]

  exact factorization_product (underlyingGrading (E.dg a)) (underlyingGrading (E.dg b))
    (φ.dmap b).graded (s.map_action a j).grade (s.left a j) (s.left b k) _ _

private lemma commutes_right (t u) :
    s.productMap c d ((K.bimoduleActions x i).right t u) =
      s.productMap c d t * E.split c (φ.app x u) := by
  unfold productMap
  rw [map_split]
  erw [LinearMap.comp_apply, K.right_split]
  exact factorization_product (underlyingGrading (E.dg a)) (underlyingGrading (E.dg b))
    (s.map_action b k).grade (φ.dmap a).graded (s.right a j) (s.right b k) _ _

end

def close
    (seeds : ∀ x, K.obj x true → Prop)
    (span : ∀ x (p : K.obj x true → Prop),
      p 0 →
      (∀ u v, p u → p v → p (u + v)) →
      (∀ a u, p u → p ((K.bimoduleActions x true).left a u)) →
      (∀ u a, p u → p ((K.bimoduleActions x true).right u a)) →
      (∀ u, seeds x u → p u) → ∀ u, p u)
    (go : ∀ {x y : J} {f : x ⟶ y} (hf : Active f) (t), seeds x t →
      E.map hf (s.coefficientMap x true t) = s.coefficientMap y true (chainMap (K.map hf true) t))
    (fork : ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (t), seeds x t →
      E.split c (s.coefficientMap x true t) = s.productMap c .left t + s.productMap c .right t) :
    NaturalComparison φ β K where
  toCoefficientComparison := s

  map {x y f} hf d := by
    cases d
    · intro t
      rw [s.null, s.null, ← φ.natural]
      apply congrArg (φ.app y)
      exact congrArg (fun h => chainMap h t) (K.natural_eval hf).symm
    · refine span x _ (by simp) ?_ ?_ ?_ (go hf)
      · intro u v hu hv; simp only [map_add, hu, hv]
      · intro a u h; rw [s.left, map_mul, h, (K.bimoduleActions_map hf _).left, s.left, φ.natural]
      · intro u a h; rw [s.right, map_mul, h, (K.bimoduleActions_map hf _).right, s.right, φ.natural]
  split {x a b p q} c := by
    refine span x _ (by simp) ?_ ?_ ?_ (fork c)
    · intro u v hu hv; simp only [map_add, hu, hv]; rw [add_add_add_comm]
    · intro z u h; rw [s.left, map_mul, h, mul_add, s.commutes_left, s.commutes_left]
    · intro u z h; rw [s.right, map_mul, h, add_mul, s.commutes_right, s.commutes_right]

end CoefficientComparison

def CoefficientComparison.ofCoefficientMap (h : φ.Equivariant L.id α β)
    (u : ∀ x, K.obj x true →ₗ[ℂ] E.A x)
    (link : ∀ x, ChainCompatible (K.obj x true).cx (E.dg x).toComplex (u x))
    (along : ∀ x, IntertwinesAlong (groupDiagonal _) (K.act x true) (β.act x) (u x))
    (left : ∀ x a t, u x ((K.bimoduleActions x true).left a t) = φ.app x a * u x t)
    (right : ∀ x t a, u x ((K.bimoduleActions x true).right t a) = u x t * φ.app x a) :
    CoefficientComparison φ β K where
  coefficientMap x d := match d with
    | true => u x
    | false => (φ.app x).toLinearMap ∘ₗ chainMap (K.eval x)
  map_action x d := by
    cases d
    · exact (φ.dmap x).chainCompatible.comp (chainCompatible_map (K.eval x))
    · exact link x
  along x d := by
    cases d
    · intro g t
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, K.intertwinesAlong_eval x g t]
      exact (h x g _).symm
    · exact along x
  null _ _ := rfl
  left x d := by
    cases d
    · intro a t
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      exact (congrArg (φ.app x) (K.left_eval x a t)).trans (map_mul (φ.app x) ..)
    · exact left x
  right x d := by
    cases d
    · intro t a
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      exact (congrArg (φ.app x) (K.right_eval x t a)).trans (map_mul (φ.app x) ..)
    · exact right x

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct Classical

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {O : CoordinateRing G}

open OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {L : SlotSystem J}

open OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG.SquareZero
open Category MonoidalCategory

variable {D E : TensorCoefficients J} {α : D.Action L O} {β : E.Action L O}
    {x y a b : J}
    (P : MatrixLabels L O)

variable {P} {K : KernelSystem α}

namespace NaturalComparison

variable {φ : D.Hom E} (d : NaturalComparison φ β K)

def imageOf (w : Bool) (i j : P.Label x) :
    (K.matrixSystem P).component w x i j →ₗ[ℂ] β.hom P i j :=
  (P.matrixModule i).identifiesRepCol.map (P.matrixModule j).identifiesRepRow (d.along x w)

lemma imageOf_link (w : Bool) (i j : P.Label x) :
    ChainCompatible ((K.matrixSystem P).component w x i j).cx (cell (β.matrixDiagram P) i j).cx
      (d.imageOf w i j) :=
  ((P.matrixModule i).identifiesRepCol.chainCompatible (P.matrixModule j).identifiesRepRow
      (K.equivariantComplex x w)
    (β.equivariantDGA x).equivariantComplex (d.along x w) (d.map_action x w))

def entryMap (w : Bool) (i j : P.Label x) :
    (K.matrixSystem P).component w x i j ⟶ cell (β.matrixDiagram P) i j :=
  (d.imageOf_link w i j).map

include d in
lemma entryMap_val (w : Bool) (i j : P.Label x) (t) :
    β.val P (d.entryMap w i j t) = Entry.map (d.coefficientMap x w) (K.val P t) :=
  rfl

variable (v : φ.Equivariant L.id α β)

private abbrev baseMap (i j : P.Label x) :
    cell (α.matrixDiagram P) i j ⟶ cell (β.matrixDiagram P) i j :=
  ((φ.matrixDiagram P.id v).app x).map i j

private lemma baseMap_val (i j : P.Label x) (z) :
    β.val P (NaturalComparison.baseMap v i j z) =
      Entry.map (φ.app x).toLinearMap (α.val P z) :=
  Matrix.ext fun a b => φ.matrixDiagram_entry P.id v z b a

lemma entryMap_face (i j : P.Label x) :
    d.entryMap false i j = (K.matrixSystem P).augmentation x i j ≫
      NaturalComparison.baseMap v i j := by
  apply CochainMap.eq_of_apply_eq
  intro t
  apply Subtype.ext
  change β.val P (d.entryMap false i j t) =
    β.val P (NaturalComparison.baseMap v i j ((K.matrixSystem P).augmentation x i j t))
  rw [entryMap_val, baseMap_val, K.matrixSystem_eval]
  ext
  exact d.null x _

private lemma product_val (i j k : P.Label x) (z t) :
    β.val P ((cell_pair (β.matrixDiagram P) i j k).e z t) =
      Entry.pair (LinearMap.mul ℂ (E.A x)) (β.val P z) (β.val P t) := rfl

lemma entryMap_left (w : Bool) (i j k : P.Label x) (z t) :
    d.entryMap w i k (((K.matrixSystem P).left w x i j k).e z t) =
      (cell_pair (β.matrixDiagram P) i j k).e (NaturalComparison.baseMap v j k z)
        (d.entryMap w i j t) := by
  apply Subtype.ext
  change β.val P (d.entryMap w i k _) =
    β.val P ((cell_pair (β.matrixDiagram P) i j k).e _ _)
  rw [entryMap_val, product_val, baseMap_val, entryMap_val, K.matrixSystem_left]
  ext a b
  rw [Entry.map_apply, Entry.pair_apply, map_sum, Entry.pair_apply]
  exact Finset.sum_congr rfl (fun _ _ => d.left x w _ _)

lemma entryMap_right (w : Bool) (i j k : P.Label x) (t z) :
    d.entryMap w i k (((K.matrixSystem P).right w x i j k).e t z) =
      (cell_pair (β.matrixDiagram P) i j k).e (d.entryMap w j k t)
        (NaturalComparison.baseMap v i j z) := by
  apply Subtype.ext
  change β.val P (d.entryMap w i k _) =
    β.val P ((cell_pair (β.matrixDiagram P) i j k).e _ _)
  rw [entryMap_val, product_val, baseMap_val, entryMap_val, K.matrixSystem_right]
  ext a b
  rw [Entry.map_apply, Entry.pair_apply, map_sum, Entry.pair_apply]
  exact Finset.sum_congr rfl (fun _ _ => d.right x w _ _)

lemma entryMap_map (w : Bool) {f : x ⟶ y} (hf : Active f) (i j : P.Label x) :
    d.entryMap w i j ≫ ((β.matrixDiagram P).map hf).map i j =
      (K.matrixSystem P).map w hf rfl rfl ≫ d.entryMap w (P.tag f i) (P.tag f j) := by
  apply CochainMap.eq_of_apply_eq
  intro t
  apply Subtype.ext
  refine Matrix.ext fun n m => ?_
  obtain ⟨i', rfl⟩ := (P.col_active hf i).2 m
  obtain ⟨j', rfl⟩ := (P.col_active hf j).2 n
  refine (β.map_entry P hf (d.entryMap w i j t) i' j').trans ?_
  change E.map hf (d.coefficientMap x w (K.val P t j' i')) =
    d.coefficientMap y w (K.val P ((K.matrixSystem P).map w hf rfl rfl t) (P.col f j') (P.col f i'))
  rw [d.map]
  exact congrArg (d.coefficientMap y w) (K.matrixSystem_map P hf t j' i').symm

private def coefficientMatrix (β : E.Action L O) (i j : P.Label x) :
    MatrixKernel.MatrixEmbedding (P.idx j) (P.idx i)
      (cell (β.matrixDiagram P) i j) (underlyingChain (E.dg x)) where
  entry n m := β.matrixSplit P m n
  ext_entry h := Subtype.ext (Matrix.ext h)

section

variable {p : x ⟶ a} {q : x ⟶ b}

private abbrev tensorMatrix (i j : P.Label x) (n : P.idx j) (m : P.idx i)
    (p : x ⟶ a) (q : x ⟶ b) :=
  ((coefficientMatrix β (P.tag p i) (P.tag p j)).tensor
    (coefficientMatrix β (P.tag q i) (P.tag q j))).entry (P.col p n, P.col q n) (P.col p m, P.col q m)

variable (c : Cuts p q)

private abbrev splitEntries {w l r} (k : ChargeSplit w l r) (i j : P.Label x) :=
  (K.matrixSystem P).split (MatrixKernel.toSquareZeroSplit k) c (i := i) (j := j) rfl rfl ≫
    (d.entryMap l (P.tag p i) (P.tag p j) ⊗ₘ d.entryMap r (P.tag q i) (P.tag q j))

private lemma splitEntries_entry {w l r} (k : ChargeSplit w l r)
    (i j : P.Label x) (n : P.idx j) (m : P.idx i) (t) :
    tensorMatrix i j n m p q (splitEntries d c k i j t) =
      d.toCoefficientComparison.productMap c k (K.val P t n m) := by
  unfold CoefficientComparison.productMap
  rw [LinearMap.comp_apply]
  erw [← K.matrixSystem_split P (MatrixKernel.toSquareZeroSplit k) c t n m]
  rw [splitEntries, app_comp]
  generalize (K.matrixSystem P).split (MatrixKernel.toSquareZeroSplit k) c (i := i) (j := j) rfl rfl t = z
  change TensorProduct ℂ _ _ at z
  induction z with
  | add => simp only [map_add, *]
  | tmul => rfl

private lemma entryMap_split (i j : P.Label x) :
    d.entryMap true i j ≫ ((β.matrixDiagram P).split c).map i j =
      splitEntries d c .left i j + splitEntries d c .right i j := by
  apply CochainMap.eq_of_apply_eq
  intro t
  apply ((coefficientMatrix β (P.tag p i) (P.tag p j)).tensor
    (coefficientMatrix β (P.tag q i) (P.tag q j))).ext_entry
  intro ns ms
  obtain ⟨n, rfl⟩ := (P.col_cuts c j).2 ns
  obtain ⟨m, rfl⟩ := (P.col_cuts c i).2 ms
  refine (β.split_entry P c (d.entryMap true i j t) m n).trans ?_
  change E.split c (d.coefficientMap x true (K.val P t n m)) =
    tensorMatrix i j n m p q
      (splitEntries d c .left i j t + splitEntries d c .right i j t)
  rw [d.split, map_add, splitEntries_entry d, splitEntries_entry d]

end

/-- Matrix output at total cells. -/
def entryComparison
    {ψ : β.matrixDiagram P ⟶ β.matrixDiagram P} {m : WeightedDiagram ψ}
    (k : m.IdentifiesBase (φ.matrixDiagram P.id v)) :
    Marking (SquareZero.baseMap k.toBase) (K.matrixSystem P) where
  realizeHom w _ := d.entryMap w
  onBase _ i j := d.entryMap_face v i j
  left w _ i j i' := d.entryMap_left v w i j i'
  right w _ i j i' := d.entryMap_right v w i j i'
  action := by
    intro w x y f hf i j i' j' I J'
    change P.tag f i = i' at I
    change P.tag f j = j' at J'
    subst i' j'
    exact d.entryMap_map w hf i j
  splitMap := by
    intro x a b p q c i j i' j' i'' j'' I J'
    change (P.tag p i, P.tag q i) = (_, _) at I
    change (P.tag p j, P.tag q j) = (_, _) at J'
    cases I
    cases J'
    exact d.entryMap_split c i j

end NaturalComparison
end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere
