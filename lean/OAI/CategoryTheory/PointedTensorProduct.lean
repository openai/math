import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.BigradedDG.Morita.DegreeSupport
import OAI.CategoryTheory.BigradedDG.Morita.TensorMorphismClasses
import OAI.CategoryTheory.DG.MarkedTensor

/-!
Exterior products of pointed kernels respect adjunctions, representation and the symmetry. The
pointed endomorphism algebra is functorial under these products.
-/

/-! ## External tensor product -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

lemma Kunneth.crossProduct_bij {X Y Z W : Cochain}
    (f : Cohomology X →ₗ[ℂ] Cohomology Y) (g : Cohomology Z →ₗ[ℂ] Cohomology W)
    (h : Cohomology (tensor X Z) →ₗ[ℂ] Cohomology (tensor Y W))
    (hf : Bijective f) (hg : Bijective g)
    (e : ∀ x z, h (crossProduct x z) = crossProduct (f x) (g z)) :
    Bijective h := by
  apply (Bijective.of_comp_iff _ tensorComparison_bijective).mp
  have sq : h ∘ tensorComparison X Z = tensorComparison Y W ∘ TensorProduct.map f g := by
    funext t
    dsimp only [Function.comp_apply]
    induction t using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod => exact e ..
  rw [sq]
  exact tensorComparison_bijective.comp (TensorProduct.map_bijective hf hg)

variable {I J I' J' : Type} {A : IndexedCategory I} {B : IndexedCategory J}
  {A' : IndexedCategory I'} {B' : IndexedCategory J'} {i : I} {j : J} {i' : I'} {j' : J'}
  {P : Morita.Bimodule A B} {Q : Morita.Bimodule A' B'} {s : P.cohomology i j}
    {t : Q.cohomology i' j'}

attribute [local irreducible] Cochain.coh tensor

lemma Bimodule.RepresentsRow.tensor (p : RepresentsRow s) (q : RepresentsRow t) :
    RepresentsRow (Bimodule.pairH s t) := by
  refine ⟨p.gr.crossProduct_zero q.gr, ?_⟩
  rintro ⟨k, k'⟩
  let f := P.pairRight i j k
  let g := Q.pairRight i' j' k'
  exact Kunneth.crossProduct_bij (f.H.e s) (g.H.e t) ((Tensor.pair f g).H.e (crossProduct s t))
    (p.bij k) (q.bij k')
    (fun _ _ => Kunneth.shuffle_zero f g _ _ _ _ (.inl q.gr))

lemma Bimodule.RepresentsColumn.tensor (p : RepresentsColumn s) (q : RepresentsColumn t) :
    RepresentsColumn (Bimodule.pairH s t) := by
  refine ⟨p.gr.crossProduct_zero q.gr, ?_⟩
  rintro ⟨k, k'⟩
  let f := P.pairLeft i k j
  let g := Q.pairLeft i' k' j'
  exact Kunneth.crossProduct_bij (f.H.e.flip s) (g.H.e.flip t) ((Tensor.pair f g).H.e.flip
      (crossProduct s t))
    (p.bij k) (q.bij k')
    (fun _ _ => Kunneth.shuffle_zero f g _ _ _ _ (.inr p.gr))

lemma BundledCategory.BuiltFrom.pair {S T : BundledCategory} {p : S → Prop} {q : T → Prop}
    {x : S} {y : T} (a : S.BuiltFrom p x) (b : T.BuiltFrom q y)
    {r : S.tensorProduct T → Prop}
    (h : ∀ i, p i → ∀ j, q j → (S.tensorProduct T).BuiltFrom r (i, j)) :
    (S.tensorProduct T).BuiltFrom r (x, y) := by
  refine a.map (T := S.tensorProduct T) (Q := r) ⟨fun i => (i, y),
      toQuasiFunctor (S.underlying.leftFactor T.underlying y)⟩ (fun i p' => ?_)
  exact b.map (T := S.tensorProduct T) (Q := r) ⟨fun j => (i, j), toQuasiFunctor
      (S.underlying.rightFactor T.underlying i)⟩ (h i p')

namespace Pointed

abbrev PointedCategory.tensor (X Y : PointedCategory) : PointedCategory :=
  atObject (X.A ⊠ Y.A) (X.basepoint, Y.basepoint)

variable {X Y Z X' Y' Z' : PointedCategory}

namespace KernelClass

def tensor (c : KernelClass X Y) (d : KernelClass X' Y') :
    KernelClass (X.tensor X') (Y.tensor Y') :=
  Quotient.lift₂ (fun P Q => (P.externalTensor Q).kernelClass)
    (by rintro _ _ _ _ ⟨p⟩ ⟨q⟩; exact eq_of (p.externalTensor q)) c d

lemma tensor_eq (U : PointedBimodule A B i j) (V : PointedBimodule A' B' i' j') :
    (U.externalTensor V).kernelClass = U.kernelClass.tensor V.kernelClass := rfl

lemma tensor_mk (g : Homogeneous 0 s) (g' : Homogeneous 0 t) :
    (PointedBimodule.mk (P.tensor Q) (Bimodule.pairH s t) (g.crossProduct_zero g')).kernelClass =
      (PointedBimodule.mk P s g).kernelClass.tensor (PointedBimodule.mk Q t g').kernelClass := rfl

lemma unit_tensor (X Y : PointedCategory) :
    unit (X.tensor Y) = (unit X).tensor (unit Y) := rfl

lemma compose_tensor (c : KernelClass X Y) (d : KernelClass Y Z) (c' : KernelClass X' Y')
    (d' : KernelClass Y' Z') :
    c.tensor c' ≫ᶜ d.tensor d' = (c ≫ᶜ d).tensor (c' ≫ᶜ d') := by
  induction c using ind; induction d using ind; induction c' using ind; induction d' using ind
  rw [← tensor_eq, ← tensor_eq, ← comp_eq, ← comp_eq, ← comp_eq, ← tensor_eq]
  exact eq_of (DG.DerivedBimodule.exchangePt ..)

variable {c : KernelClass X Y} {d : KernelClass X' Y'}

lemma Represents.tensor {x y x' y'} (p : c.Represents x y) (q : d.Represents x' y') :
    (c.tensor d).Represents (x, x') (y, y') := by
  induction c using ind; induction d using ind
  obtain ⟨_, p⟩ := represents_iff.mp p
  obtain ⟨_, q⟩ := represents_iff.mp q
  rw [← tensor_eq]
  exact represents_iff.mpr ⟨_, p.tensor q⟩

lemma RepresentsBasepoint.tensor (p : c.RepresentsBasepoint) (q : d.RepresentsBasepoint) :
    (c.tensor d).RepresentsBasepoint := by
  induction c using ind; induction d using ind
  rw [← tensor_eq, representsBasepoint_iff]
  exact (representsBasepoint_iff.mp p).tensor (representsBasepoint_iff.mp q)

end KernelClass

namespace PointedFunctor

def tensor (v : PointedFunctor X Y) (w : PointedFunctor X' Y') :
    PointedFunctor (X.tensor X') (Y.tensor Y') where
  kernel := v.kernel.tensor w.kernel
  representsBasepoint := v.representsBasepoint.tensor w.representsBasepoint
  representable x := by
    obtain ⟨y, p⟩ := v.representable x.1
    obtain ⟨y', q⟩ := w.representable x.2
    exact ⟨_, p.tensor q⟩

lemma kernel_tensor (v : PointedFunctor X Y) (w : PointedFunctor X' Y') :
    (v.tensor w).kernel = v.kernel.tensor w.kernel := rfl

lemma unit_tensor (X Y : PointedCategory) : unit (X.tensor Y) = (unit X).tensor (unit Y) :=
  ext (KernelClass.unit_tensor ..)

lemma compose_tensor (v : PointedFunctor X Y) (w : PointedFunctor Y Z) (v' : PointedFunctor X' Y')
    (w' : PointedFunctor Y' Z') :
    v.tensor v' ≫ᵥ w.tensor w' = (v ≫ᵥ w).tensor (v' ≫ᵥ w') :=
  ext (KernelClass.compose_tensor ..)

lemma represents_tensor {v : PointedFunctor X Y} {w : PointedFunctor X' Y'} {x y x' y'}
    (p : v.Represents x y) (q : w.Represents x' y') : (v.tensor w).Represents (x, x') (y, y') :=
  p.tensor q

variable {f : I → J} {f' : I' → J'}

lemma pointedFunctor_tensor (F : QuasiFunctor A B f) (G : QuasiFunctor A' B' f') (i i') :
    (F.tensor G).pointed (i, i') = (F.pointed i).tensor (G.pointed i') := rfl

lemma of_tensor {a : X → Y} {b : X' → Y'}
    (F : QuasiFunctor X.A Y.A a) (G : QuasiFunctor X'.A Y'.A b)
    (h : a X.basepoint = Y.basepoint) (k : b X'.basepoint = Y'.basepoint) :
    of (X.tensor X') (Y.tensor Y') (F.tensor G) (Prod.ext h k) =
      (of X Y F h).tensor (of X' Y' G k) := by
  induction h using inductionOnBasepoint
  induction k using inductionOnBasepoint
  exact pointedFunctor_tensor ..

open _root_.CategoryTheory MonoidalCategory DG

lemma marked_tensor (f : X.marked ⟶ Y.marked) (g : X'.marked ⟶ Y'.marked)
    (h : f.obj X.basepoint = Y.basepoint) (k : g.obj X'.basepoint = Y'.basepoint) :
    marked (X.tensor X') (Y.tensor Y') (f ⊗ₘ g) (Prod.ext h k) =
      (marked X Y f h).tensor (marked X' Y' g k) := by
  induction f using MarkedDG.induction with | named a F =>
  induction g using MarkedDG.induction with | named b G =>
  rw [marked_arrow, marked_arrow, ← of_tensor, ← marked_arrow]
  exact marked_congr (MarkedDG.marked_box ..).symm

lemma strict_tensor (f : X.dgc ⟶ Y.dgc) (g : X'.dgc ⟶ Y'.dgc)
    (h : f.obj X.basepoint = Y.basepoint) (k : g.obj X'.basepoint = Y'.basepoint) :
    strict (X.tensor X') (Y.tensor Y') (f ⊗ₘ g) (Prod.ext h k) =
      (strict X Y f h).tensor (strict X' Y' g k) := by
  rw [← marked_strict, ← marked_strict, ← marked_strict, ← marked_tensor]
  exact marked_congr (MarkedDG.strict_tensor f g)

lemma exists_marked (v : PointedFunctor X Y) :
    ∃ (f : X.marked ⟶ Y.marked) (h : f.obj X.basepoint = Y.basepoint), marked X Y f h = v := by
  obtain ⟨_, F, h, rfl⟩ := v.exists_present
  exact ⟨_, _, marked_arrow F h⟩

section
variable {v : PointedFunctor X Y} {w : PointedFunctor X' Y'}

lemma FullyFaithful.tensor (p : v.FullyFaithful) (q : w.FullyFaithful) :
    (v.tensor w).FullyFaithful := by
  obtain ⟨f, h, rfl⟩ := v.exists_marked
  obtain ⟨g, k, rfl⟩ := w.exists_marked
  rw [← marked_tensor, fullyFaithful_marked]
  rw [fullyFaithful_marked] at p q
  exact p.tensor q

lemma EssentiallySurjective.tensor (p : v.EssentiallySurjective) (q : w.EssentiallySurjective) :
    (v.tensor w).EssentiallySurjective := by
  rintro ⟨y, y'⟩
  obtain ⟨x, p⟩ := p y
  obtain ⟨x', q⟩ := q y'
  exact ⟨_, represents_tensor p q⟩

lemma IsEquivalence.tensor (p : v.IsEquivalence) (q : w.IsEquivalence) :
    (v.tensor w).IsEquivalence :=
  ⟨p.fullyFaithful.tensor q.fullyFaithful, p.essentiallySurjective.tensor q.essentiallySurjective⟩

lemma Generates.tensor (p : v.Generates) (q : w.Generates) : (v.tensor w).Generates := by
  rintro ⟨y, y'⟩
  refine (p y).pair (q y') ?_
  rintro z ⟨x, r⟩ z' ⟨x', r'⟩
  exact .of ⟨_, represents_tensor r r'⟩

lemma IsMoritaEquivalence.tensor (p : v.IsMoritaEquivalence) (q : w.IsMoritaEquivalence) :
    (v.tensor w).IsMoritaEquivalence :=
  ⟨p.fullyFaithful.tensor q.fullyFaithful, p.generates.tensor q.generates⟩

end

open Bimodule

private lemma tensor_pairH {P' : Morita.Bimodule A B} {Q' : Morita.Bimodule A' B'}
    (f : DerivedMap P P') (g : DerivedMap Q Q') (x : P.cohomology i j) (y : Q.cohomology i' j') :
    (f.tensor g).cohomMap (pairH x y) = pairH (f.cohomMap x) (g.cohomMap y) :=
  Zigzag.tensor_cohomMap f g x y

private lemma rightAdjoint_tensor_aux {F : QuasiFunctor A B f} {G : QuasiFunctor A' B' f'}
    (r : RightAdjoint F) (s : RightAdjoint G) (i i') :
    ((F.pointed i).tensor (G.pointed i')).rightAdjoint =
      (F.pointed i).rightAdjoint.tensor (G.pointed i').rightAdjoint := by
  let d :=
    (DerivedHom.shuffle r.bimodule s.bimodule F.bimodule G.bimodule).zigzag.trans
      (r.counit.tensor s.counit)
  have e (x x') :
      d.cohomMap (pairH (r.generator x) (s.generator x') ⋈ pairH (F.mark x) (G.mark x')) =
      pairH (B.diagonalUnit (f x)) (B'.diagonalUnit (f' x')) := by
    simp only [d, Zigzag.trans_cohomMap, DerivedHom.zigzag_h, DerivedHom.shuffle_barPair_outer _
        (s.generator_gr x'),
      tensor_pairH, r.generator_contract, s.generator_contract]
  rw [rightAdjoint_pointedFunctor r, rightAdjoint_pointedFunctor s]
  refine Eq.trans ?_ (KernelClass.tensor_mk (r.generator_gr i) (s.generator_gr i'))
  exact rightAdjoint_raw ((F.mark_rep i).tensor (G.mark_rep i')).gr _
    (KernelClass.tensor_mk (F.degree_mark i) (G.degree_mark i')).symm d
    (fun (x, x') => ⟨_, _, _, (F.mark_rep x).tensor (G.mark_rep x'),
      (r.generator_corepresentable x).tensor (s.generator_corepresentable x'), e x x'⟩)
    (e i i')

lemma rightAdjoint_tensor (v : PointedFunctor X Y) (w : PointedFunctor X' Y') :
    (v.tensor w).rightAdjoint = v.rightAdjoint.tensor w.rightAdjoint := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  induction w using ind with | ofPointedQuasiFunctor U b G =>
  exact rightAdjoint_tensor_aux F.rightAdjointData G.rightAdjointData X.basepoint X'.basepoint

end PointedFunctor
end Pointed

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] Cochain.coh tensor

namespace BigradedDG.Morita.Pointed.PointedFunctor

variable {X Y X' Y' : PointedCategory}

def fst (X Y : PointedCategory) : PointedFunctor X (X.tensor Y) :=
  strict X (X.tensor Y) (X.A.leftFactor Y.A Y.basepoint) rfl

def snd (X Y : PointedCategory) : PointedFunctor Y (X.tensor Y) :=
  strict Y (X.tensor Y) (X.A.rightFactor Y.A X.basepoint) rfl

section
open _root_.CategoryTheory MonoidalCategory DG

def runit (X : PointedCategory) : PointedFunctor X (X.tensor atObjectUnit) :=
  marked X (X.tensor atObjectUnit) (ρ_ X.marked).inv rfl

def lunit (X : PointedCategory) : PointedFunctor X (atObjectUnit.tensor X) :=
  marked X (atObjectUnit.tensor X) (λ_ X.marked).inv rfl

lemma runit_nat (v : PointedFunctor X Y) :
    runit X ≫ᵥ v.tensor (unit atObjectUnit) = v ≫ᵥ runit Y := by
  obtain ⟨f, h, rfl⟩ := v.exists_marked
  rw [runit, runit, ← marked_id, ← marked_tensor, ← marked_comp, ← marked_comp]
  exact marked_congr (rightUnitor_inv_naturality f).symm

lemma lunit_nat (v : PointedFunctor X Y) :
    lunit X ≫ᵥ (unit atObjectUnit).tensor v = v ≫ᵥ lunit Y := by
  obtain ⟨f, h, rfl⟩ := v.exists_marked
  rw [lunit, lunit, ← marked_id, ← marked_tensor, ← marked_comp, ← marked_comp]
  exact marked_congr (leftUnitor_inv_naturality f).symm

private lemma rr_inv (X : PointedCategory) :
    ((ρ_ X.marked).inv : X.marked ⟶ (X.tensor atObjectUnit).marked) =
      @MarkedDG.strict X.dgc (X.tensor atObjectUnit).dgc (ρ_ X.dgc).inv := rfl

private lemma ll_inv (X : PointedCategory) :
    ((λ_ X.marked).inv : X.marked ⟶ (atObjectUnit.tensor X).marked) =
      @MarkedDG.strict X.dgc (atObjectUnit.tensor X).dgc (λ_ X.dgc).inv := rfl

lemma runit_strict (X : PointedCategory) :
    runit X = strict X (X.tensor atObjectUnit) (ρ_ X.dgc).inv rfl := by
  rw [runit, ← marked_strict]
  exact marked_congr (rr_inv X)

lemma lunit_strict (X : PointedCategory) :
    lunit X = strict X (atObjectUnit.tensor X) (λ_ X.dgc).inv rfl := by
  rw [lunit, ← marked_strict]
  exact marked_congr (ll_inv X)

private def scal (X : PointedCategory) : atObjectUnit.dgc ⟶ X.dgc := X.A.scalar X.basepoint

private lemma scal_basepointFunctor (X : PointedCategory) :
    strict atObjectUnit X (scal X) rfl = X.basepointFunctor := eq_basepointFunctor _

private lemma scal_one (X : PointedCategory) :
    (scal X).map () () (scalarAlgebra.id ()) = X.A.id X.basepoint :=
  (scal X).map_unit ()

open DGCat DGCat.TensorUnit

private lemma route_fst (X Y : PointedCategory) :
    ((ρ_ X.dgc).inv ≫ (𝟙 X.dgc ⊗ₘ scal Y)) = X.A.leftFactor Y.A Y.basepoint := by
  refine DGFunctor.ext' rfl fun x x' => heq_of_eq (CochainMap.eq_of_apply_eq fun a => ?_)
  change Tensor.map ((X.A.homComplex x x').id) ((scal Y).map () ())
    ((rightUnitorIso (X.A.homComplex x x')).inv a) = _
  erw [rightUnitor_inv, Tensor.map_prod]
  exact congrArg (fun z => (product (X.A.homComplex x x')
        (Y.A.homComplex Y.basepoint Y.basepoint)).e a z) (scal_one Y)

private lemma route_snd (X Y : PointedCategory) :
    ((λ_ Y.dgc).inv ≫ (scal X ⊗ₘ 𝟙 Y.dgc)) = X.A.rightFactor Y.A X.basepoint := by
  refine DGFunctor.ext' rfl fun y y' => heq_of_eq (CochainMap.eq_of_apply_eq fun a => ?_)
  change Tensor.map ((scal X).map () ()) ((Y.A.homComplex y y').id)
    ((leftUnitorIso (Y.A.homComplex y y')).inv a) = _
  erw [leftUnitor_inv, Tensor.map_prod]
  exact congrArg (fun z => (product (X.A.homComplex X.basepoint X.basepoint)
        (Y.A.homComplex y y')).e z a) (scal_one X)

lemma fst_eq (X Y : PointedCategory) :
    fst X Y = runit X ≫ᵥ (unit X).tensor Y.basepointFunctor := by
  rw [runit_strict, ← strict_id, ← scal_basepointFunctor, ← strict_tensor, ← strict_comp]
  exact strict_congr (route_fst X Y).symm

lemma snd_eq (X Y : PointedCategory) :
    snd X Y = lunit Y ≫ᵥ X.basepointFunctor.tensor (unit Y) := by
  rw [lunit_strict, ← strict_id, ← scal_basepointFunctor, ← strict_tensor, ← strict_comp]
  exact strict_congr (route_snd X Y).symm

end

lemma fst_nat (v : PointedFunctor X Y) (w : PointedFunctor X' Y') :
    fst X X' ≫ᵥ v.tensor w = v ≫ᵥ fst Y Y' := by
  rw [fst_eq, fst_eq, assoc, compose_tensor, basepointFunctor_compose, unit_compose]
  rw [← assoc v, ← runit_nat, assoc, compose_tensor, compose_unit, unit_compose]

lemma snd_nat (v : PointedFunctor X Y) (w : PointedFunctor X' Y') :
    snd X X' ≫ᵥ v.tensor w = w ≫ᵥ snd Y Y' := by
  rw [snd_eq, snd_eq, assoc, compose_tensor, basepointFunctor_compose, unit_compose]
  rw [← assoc w, ← lunit_nat, assoc, compose_tensor, compose_unit, unit_compose]

lemma onBasepointEnd_tensor (v : PointedFunctor X Y) (w : PointedFunctor X' Y') :
    (v.tensor w).onBasepointEnd = v.onBasepointEnd.tensor w.onBasepointEnd := by
  induction v using ind with | ofPointedQuasiFunctor T f F =>
  induction w using ind with | ofPointedQuasiFunctor U g G =>
  rw [← pointedFunctor_tensor, onBasepointEnd_pointedFunctor, onBasepointEnd_pointedFunctor,
      onBasepointEnd_pointedFunctor]
  exact AlgebraMorphismClass.ofMorphism_tensor (F.endAt X.basepoint) (G.endAt X'.basepoint)

lemma onBasepointEnd_fst (X Y : PointedCategory) :
    (fst X Y).onBasepointEnd = (includeLeft X.basepointEnd Y.basepointEnd).algebraClass :=
  onBasepointEnd_pointedFunctor (toQuasiFunctor (X.A.leftFactor Y.A Y.basepoint)) X.basepoint

lemma onBasepointEnd_snd (X Y : PointedCategory) :
    (snd X Y).onBasepointEnd = (includeRight X.basepointEnd Y.basepointEnd).algebraClass :=
  onBasepointEnd_pointedFunctor (toQuasiFunctor (X.A.rightFactor Y.A X.basepoint)) Y.basepoint

end BigradedDG.Morita.Pointed.PointedFunctor

namespace BigradedDG.Morita.AlgebraMorphismClass
open Pointed Pointed.PointedFunctor

variable {A B C D : Morita.DGAlgebra}

lemma first_tensor (f : AlgebraMorphismClass A C) (g : AlgebraMorphismClass B D) :
    (includeLeft A B).algebraClass ≫ₜ f.tensor g = f ≫ₜ (includeLeft C D).algebraClass := by
  have h := congrArg PointedFunctor.onBasepointEnd (fst_nat f.asPointedFunctor g.asPointedFunctor)
  rw [onBasepointEnd_compose, onBasepointEnd_compose, onBasepointEnd_fst, onBasepointEnd_fst,
      onBasepointEnd_tensor, onBasepointEnd_asPointedFunctor, onBasepointEnd_asPointedFunctor] at h
  exact h

lemma last_tensor (f : AlgebraMorphismClass A C) (g : AlgebraMorphismClass B D) :
    (includeRight A B).algebraClass ≫ₜ f.tensor g = g ≫ₜ (includeRight C D).algebraClass := by
  have h := congrArg PointedFunctor.onBasepointEnd (snd_nat f.asPointedFunctor g.asPointedFunctor)
  rw [onBasepointEnd_compose, onBasepointEnd_compose, onBasepointEnd_snd, onBasepointEnd_snd,
      onBasepointEnd_tensor, onBasepointEnd_asPointedFunctor, onBasepointEnd_asPointedFunctor] at h
  exact h

attribute [local irreducible] includeLeft includeRight AlgebraMorphism.prod QuasiFunctor.compose

variable {I : Type} [Fintype I]

lemma tensorFamily_includeFactor {g k : I → Morita.DGAlgebra} (f : ∀ i, AlgebraMorphism (g i) (k i))
    (i) :
    (includeFactor g i).algebraClass ≫ₜ (tensorMapFamily f).algebraClass = (f i).algebraClass ≫ₜ
      (includeFactor k i).algebraClass := by
  suffices ∀ l (h : i ∈ l), (includeFactorList g i l h).algebraClass ≫ₜ
      (tensorMapList f l).algebraClass =
    (f i).algebraClass ≫ₜ (includeFactorList k i l h).algebraClass from this ..
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro h
    simp only [tensorMapList, includeFactorList]
    split
    · subst j
      change (includeLeft _ _).algebraClass ≫ₜ (AlgebraMorphism.prod (f i)
          (tensorMapList f l)).algebraClass =
        (f i).algebraClass ≫ₜ (includeLeft _ _).algebraClass
      rw [ofMorphism_tensor, first_tensor]
    · rename_i ne
      have hh := (List.mem_cons.mp h).resolve_left ne
      change ((includeFactorList g i l hh).compose (includeRight _ _)).algebraClass ≫ₜ
        (AlgebraMorphism.prod (f j) (tensorMapList f l)).algebraClass =
        (f i).algebraClass ≫ₜ ((includeFactorList k i l hh).compose (includeRight _ _)).algebraClass
      rw [ofMorphism_comp, ofMorphism_comp, ofMorphism_tensor, AlgebraMorphismClass.assoc,
          last_tensor, ← AlgebraMorphismClass.assoc,
        ih hh, AlgebraMorphismClass.assoc]

lemma tensorPower_var (F : AlgebraMorphism A B) (i : I) :
    (includePowerFactor A i).algebraClass ≫ₜ (tensorPowerMap I F).algebraClass =
      F.algebraClass ≫ₜ (includePowerFactor B i).algebraClass :=
  tensorFamily_includeFactor (g := fun _ => A) (k := fun _ => B) (fun _ => F) i

end BigradedDG.Morita.AlgebraMorphismClass

namespace BigradedDG.Morita.Pointed

variable {A B : Morita.DGAlgebra}

abbrev tensorComparison (A B : Morita.DGAlgebra) :
    PointedFunctor (alg (A ▪ B)) ((alg A).tensor (alg B)) :=
  ((alg A).tensor (alg B)).basepointInclusion

lemma iso_tensorComparison (A B : Morita.DGAlgebra) : (tensorComparison A B).IsEquivalence where
  fullyFaithful := PointedCategory.fullyFaithful_basepointInclusion _
  essentiallySurjective := by rintro ⟨⟨⟩,⟨⟩⟩; exact ⟨_, (tensorComparison A B).represents_basepoint⟩

end BigradedDG.Morita.Pointed

namespace DG.DerivedBimodule.MarkedClass
open BigradedDG.Morita.Pointed

variable {A B C D : Morita.DGAlgebra}

def asMarkedClass (x : MarkedClass A B) : KernelClass (alg A) (alg B) := x

lemma asMarkedClass_bij : Function.Bijective (asMarkedClass (A := A) (B := B)) :=
  Function.bijective_id

lemma asMarkedClass_markedClass (P : Morita.PointedBimodule A B () ()) :
    P.toPointedAlgebraHom.asMarkedClass = P.kernelClass := rfl

lemma asMarkedClass_compose (x : MarkedClass A B) (y : MarkedClass B C) :
    (x ⋈ₘ y).asMarkedClass = x.asMarkedClass ≫ᶜ y.asMarkedClass := rfl

lemma asMarkedClass_quasiFunctorClass (t : Morita.AlgebraMorphismClass A B) :
    t.pointedClass.asMarkedClass = t.asPointedFunctor.kernel := by
  induction t using Morita.AlgebraMorphismClass.ind
  rw [Morita.AlgebraMorphismClass.pointedClass_ofMorphism,
      Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism]
  rfl

lemma asMarkedClass_graphClass (f : DerivedHom A B) :
    (graphClass f).asMarkedClass = (quasiFunctorClass f).asPointedFunctor.kernel := rfl

lemma asMarkedClass_adjointClass (f : DerivedHom A B) :
    (adjointClass f).asMarkedClass = (quasiFunctorClass f).asPointedFunctor.rightAdjoint :=
  (PointedFunctor.rightAdjoint_pointedFunctor (representative f).rightAdjointData ()).symm

end DG.DerivedBimodule.MarkedClass

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory DG

variable {X Y Z X' Y' Z' : PointedCategory}

structure Presents (v : PointedFunctor X Y) (f : X.marked ⟶ Y.marked) : Prop where
  preservesBasepoint : f.obj X.basepoint = Y.basepoint
  induces : marked X Y f preservesBasepoint = v

namespace Presents

lemma exists_presents (v : PointedFunctor X Y) : ∃ f, v.Presents f :=
  let ⟨f, h, e⟩ := v.exists_marked
  ⟨f, h, e⟩

lemma id (X : PointedCategory) : Presents (unit X) (𝟙 _) := ⟨rfl, marked_id _⟩

variable {v : PointedFunctor X Y} {f : X.marked ⟶ Y.marked}

lemma eq {v' : PointedFunctor X Y} {f' : X.marked ⟶ Y.marked}
    (p : v.Presents f) (q : v'.Presents f') (e : f = f') : v = v' :=
  p.induces.symm.trans ((marked_congr e).trans q.induces)

lemma compose {w : PointedFunctor Y Z} {g : Y.marked ⟶ Z.marked}
    (p : v.Presents f) (q : w.Presents g) : Presents (v ≫ᵥ w) (f ≫ g) :=
  ⟨(congrArg g.obj p.preservesBasepoint).trans q.preservesBasepoint,
      (marked_comp f g p.preservesBasepoint q.preservesBasepoint).trans
    (by rw [p.induces, q.induces])⟩

lemma tensor {w : PointedFunctor X' Y'} {g : X'.marked ⟶ Y'.marked}
    (p : v.Presents f) (q : w.Presents g) : Presents (v.tensor w) (f ⊗ₘ g) :=
  ⟨Prod.ext p.preservesBasepoint q.preservesBasepoint,
      (marked_tensor f g p.preservesBasepoint q.preservesBasepoint).trans
    (by rw [p.induces, q.induces])⟩

lemma iso (p : v.Presents f) (k : MarkedDG.DKEquivalence f) : v.IsEquivalence := by
  rw [← p.induces]
  refine ⟨(fullyFaithful_marked f p.preservesBasepoint).mpr k.qff,
      (essentiallySurjective_of_represents _ _ (represents_marked f p.preservesBasepoint)).mpr ?_⟩
  intro y
  obtain ⟨x, _, i, _⟩ := k.cover y
  exact ⟨x, ⟨i.symm⟩⟩

end Presents

def rassociate (X Y Z : PointedCategory) :
    PointedFunctor ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) :=
  marked _ _ (α_ X.marked Y.marked Z.marked).hom rfl

def braid (X Y : PointedCategory) : PointedFunctor (X.tensor Y) (Y.tensor X) :=
  marked _ _ (β_ X.marked Y.marked).hom rfl

lemma presents_rassociate (X Y Z : PointedCategory) :
    (rassociate X Y Z).Presents (α_ X.marked Y.marked Z.marked).hom := ⟨rfl, rfl⟩

lemma presents_braid (X Y : PointedCategory) :
    (braid X Y).Presents (β_ X.marked Y.marked).hom := ⟨rfl, rfl⟩

lemma presents_runit (X : PointedCategory) : (runit X).Presents (ρ_ X.marked).inv := ⟨rfl, rfl⟩

lemma presents_lunit (X : PointedCategory) : (lunit X).Presents (λ_ X.marked).inv := ⟨rfl, rfl⟩

lemma rassociate_nat (i : PointedFunctor X X') (j : PointedFunctor Y Y') (k : PointedFunctor Z Z') :
    (i.tensor j).tensor k ≫ᵥ rassociate X' Y' Z' =
      rassociate X Y Z ≫ᵥ i.tensor (j.tensor k) := by
  obtain ⟨f, p⟩ := Presents.exists_presents i
  obtain ⟨g, q⟩ := Presents.exists_presents j
  obtain ⟨h, r⟩ := Presents.exists_presents k
  exact (((p.tensor q).tensor r).compose (presents_rassociate ..)).eq
    ((presents_rassociate ..).compose (p.tensor (q.tensor r))) (associator_naturality f g h)

lemma braid_nat (i : PointedFunctor X X') (j : PointedFunctor Y Y') :
    i.tensor j ≫ᵥ braid X' Y' = braid X Y ≫ᵥ j.tensor i := by
  obtain ⟨f, p⟩ := Presents.exists_presents i
  obtain ⟨g, q⟩ := Presents.exists_presents j
  exact ((p.tensor q).compose (presents_braid ..)).eq
    ((presents_braid ..).compose (q.tensor p)) (BraidedCategory.braiding_naturality f g)

lemma braid_braid (X Y : PointedCategory) : braid X Y ≫ᵥ braid Y X = unit _ :=
  ((presents_braid ..).compose (presents_braid ..)).eq (Presents.id _)
    (SymmetricCategory.symmetry ..)

lemma rassociate_strict (X Y Z : PointedCategory) :
    rassociate X Y Z = strict _ _ (α_ X.dgc Y.dgc Z.dgc).hom rfl :=
  marked_strict ..

lemma braid_strict (X Y : PointedCategory) :
    braid X Y = strict _ _ (β_ X.dgc Y.dgc).hom rfl :=
  marked_strict ..

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor

/-! Pointed adjustment lemma. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Pointed

namespace Pointed

variable {X Y Z : PointedCategory}

theorem KernelClass.factor
    (u : PointedBimodule X.A Y.A X.basepoint Y.basepoint) (hu : u.kernelClass.RepresentsBasepoint)
    {a : Y → Z} (act : QuasiFunctor Y.A Z.A a)
    (w : PointedBimodule X.A Z.A X.basepoint Z.basepoint) (hw : w.kernelClass.RepresentsBasepoint)
    (p : DerivedEquivalence (u.bimodule ⊚ act.bimodule) w.bimodule) :
    ∃ r : PointedFunctor Y Z, u.kernelClass ≫ᶜ r.kernel = w.kernelClass ∧ ∀ y,
      r.Represents y (a y) := by
  let g :=
    CohomologyMap.atLeft (u.bimodule.insertPair act.bimodule X.basepoint Y.basepoint Z.basepoint)
      u.point_degree
  have bg : Function.Bijective g :=
    (representsBasepoint_iff.mp hu).barPairing_bij _ _
  let s := p.symm.cohomMap w.point
  have gs : Homogeneous 0 s := p.symm.cohomMap.map_degree w.point_degree
  let v : PointedBimodule Y.A Z.A Y.basepoint Z.basepoint :=
    ⟨act.bimodule, g.inv bg s, (g.inv bg).map_degree gs⟩
  have e : w.kernelClass = u.kernelClass ≫ᶜ v.kernelClass := by
    rw [← comp_eq]
    refine eq_of ⟨p.symm, ?_⟩
    exact (g.apply_inv bg s).symm

  have h : v.kernelClass.RepresentsBasepoint := by
    rw [← hu.compose_iff, ← e]
    exact hw
  have t (y) : v.kernelClass.Represents y (a y) :=
    represents_iff.mpr ⟨_, act.mark_rep y⟩
  exact ⟨⟨v.kernelClass, h, fun y => ⟨_, t y⟩⟩, e.symm, t⟩

theorem PointedFunctor.factor
    {i : X → Y} {j : X → Z} {a : Y → Z}
    (inc : QuasiFunctor X.A Y.A i) (hi : i X.basepoint = Y.basepoint)
    (act : QuasiFunctor Y.A Z.A a)
    (full : QuasiFunctor X.A Z.A j) (hj : j X.basepoint = Z.basepoint)
    (p : DerivedEquivalence (inc.compose act).bimodule full.bimodule) :
    ∃ r : PointedFunctor Y Z, of X Y inc hi ≫ᵥ r = of X Z full hj ∧
      ∀ y, r.Represents y (a y) := by
  have ei := kernel_of inc hi
  have ej := kernel_of full hj
  obtain ⟨r, e, t⟩ := KernelClass.factor (pointedGraph X Y inc hi)
    (by rw [← ei]; exact (of X Y inc hi).representsBasepoint) act
    (pointedGraph X Z full hj) (by rw [← ej]; exact (of X Z full hj).representsBasepoint) p
  exact ⟨r, ext (by rw [kernel_compose, ei, ej]; exact e), t⟩

end Pointed

namespace PolynomialLocalization

variable {L L' : Type} {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
variable {D : Set (PolynomialRing L)} {D' : Set (PolynomialRing L')}

abbrev pointedEnd (t : PolynomialLocalization A D) (i : I) := atObject t.target i

abbrev perfectPointedEnd (t : PolynomialLocalization A D) (H : PerfectHulls) (i : I) :=
  Completion.hull (t.pointedEnd i) (t.perfectHull H)

theorem perfectPointedEnd_maps_obj (t : PolynomialLocalization A D) (H i) (x) :
    (t.perfectPointedEnd H i).embed.Represents x ((t.perfectHull H).includeObj x) :=
  PointedFunctor.represents_pointedFunctor ..

variable {t : PolynomialLocalization A D} {u : PolynomialLocalization B D'}
variable {H : PerfectHulls}

private lemma perfectPointedEnd_inclusion (t : PolynomialLocalization A D) (H i) :
    (t.perfectPointedEnd H i).embed = PointedFunctor.of _ _ (t.perfectHull H).inclusion rfl := rfl

attribute [local irreducible] QuasiFunctor.compose QuasiFunctor.tensor PointedFunctor.of
  PointedFunctor.compose

theorem UnaryLift.onEnd
    {g : I → I} {G : QuasiFunctor A A g} (e : UnaryLift H t G) (i) (h : g i = i) :
    ∃ r : PointedFunctor (t.perfectPointedEnd H i).tgt (t.perfectPointedEnd H i).tgt,
      ((t.perfectPointedEnd H i).embed ≫ᵥ r =
        PointedFunctor.of (t.pointedEnd i) (t.pointedEnd i) e.liftedMap h ≫ᵥ (t.perfectPointedEnd H i).embed) ∧
      ∀ x, r.Represents x (e.act.obj x) := by
  obtain ⟨r, eq, s⟩ := PointedFunctor.factor
    (X := t.pointedEnd i) (Y := (t.perfectPointedEnd H i).tgt) (Z := (t.perfectPointedEnd H i).tgt)
    (t.perfectHull H).inclusion rfl e.act.underlying (e.liftedMap.compose (t.perfectHull H).inclusion)
    (congrArg (t.perfectHull H).includeObj h) e.extendsAct.some
  refine ⟨r, ?_, s⟩
  simp only [perfectPointedEnd_inclusion]
  rw [eq]
  exact PointedFunctor.of_then (X := t.pointedEnd i) (Y := t.pointedEnd i)
    (Z := (t.perfectPointedEnd H i).tgt) e.liftedMap (t.perfectHull H).inclusion h rfl

theorem BinaryLift.onEnd
    {f : I × J → I} {F : QuasiFunctor (A ⊠ B) A f} (e : BinaryLift H t u F) (i j)
      (h : f (i, j) = i) :
    ∃ r : PointedFunctor ((t.perfectPointedEnd H i).tgt.tensor (u.perfectPointedEnd H j).tgt)
      (t.perfectPointedEnd H i).tgt,
      ((t.perfectPointedEnd H i).embed.tensor (u.perfectPointedEnd H j).embed ≫ᵥ r =
        PointedFunctor.of ((t.pointedEnd i).tensor (u.pointedEnd j)) (t.pointedEnd i) e.liftedMap h ≫ᵥ (t.perfectPointedEnd H i).embed) ∧
      ∀ x, r.Represents x (e.act.obj x) := by
  obtain ⟨r, eq, s⟩ := PointedFunctor.factor
    (X := (t.pointedEnd i).tensor (u.pointedEnd j)) (Y := (t.perfectPointedEnd H i).tgt.tensor (u.perfectPointedEnd H j).tgt)
    (Z := (t.perfectPointedEnd H i).tgt)
    ((t.perfectHull H).inclusion.tensor (u.perfectHull H).inclusion) rfl e.act.underlying
    (e.liftedMap.compose (t.perfectHull H).inclusion) (congrArg (t.perfectHull H).includeObj h) e.extendsAct.some
  rw [PointedFunctor.of_tensor (X := t.pointedEnd i) (X' := u.pointedEnd j)
    (Y := (t.perfectPointedEnd H i).tgt) (Y' := (u.perfectPointedEnd H j).tgt)
    (t.perfectHull H).inclusion (u.perfectHull H).inclusion rfl rfl] at eq
  refine ⟨r, ?_, s⟩
  simp only [perfectPointedEnd_inclusion]
  rw [eq]
  exact PointedFunctor.of_then (X := (t.pointedEnd i).tensor (u.pointedEnd j)) (Y := t.pointedEnd i)
    (Z := (t.perfectPointedEnd H i).tgt) e.liftedMap (t.perfectHull H).inclusion h rfl

end PolynomialLocalization

end

end OAI.CategoryTheory.BigradedDG.Morita
