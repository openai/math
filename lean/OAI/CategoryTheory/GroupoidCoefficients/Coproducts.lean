import Mathlib.Algebra.RingQuot
import OAI.CategoryTheory.GroupoidCoefficients.SuperAlgebras

/-!
A presentation by generators and relations constructs arbitrary coproducts of supercommutative
algebras.
-/

/-! Arbitrary coproducts (the signed tensor over any index set). -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open _root_.CategoryTheory Function

open OAI.RepresentationTheory.Graded OAI.Algebra.BigradedComplex

namespace SuperAlgebra

variable {I J K : Type} {X : I → SuperAlgebra} {A B C : SuperAlgebra}

/-- A coproduct presentation. `generates` gives uniqueness. -/
structure CoproductData (X : I → SuperAlgebra) (A : SuperAlgebra) (s : ∀ i, X i ⟶ A) : Prop where
  regular (i) : (s i).Regular
  generates : Algebra.adjoin ℂ (⋃ i, Set.range (s i)) = ⊤
  desc (B : SuperAlgebra) (f : ∀ i, X i ⟶ B) : ∃ t : A ⟶ B, ∀ i, s i ≫ t = f i

namespace CoproductData

variable {s : ∀ i, X i ⟶ A} (h : CoproductData X A s)
include h

theorem induction (a : A) {motive : A → Prop}
    (gen : ∀ i x, motive (s i x))
    (algebraMap : ∀ c, motive (algebraMap ℂ A c))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (mul : ∀ x y, motive x → motive y → motive (x*y)) :
    motive a := by
  have m : a ∈ Algebra.adjoin ℂ (⋃ i, Set.range (s i)) := by
    rw [h.generates]; trivial
  induction m using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact gen i y
  | algebraMap c => exact algebraMap c
  | add => exact add _ _ ‹_› ‹_›
  | mul => exact mul _ _ ‹_› ‹_›

theorem ext {f g : A ⟶ B} (e : ∀ i, s i ≫ f = s i ≫ g) : f = g :=
  Hom.ext fun x => by
    induction x using h.induction with
    | gen i x => exact DFunLike.congr_fun (e i) x
    | algebraMap => rw [AlgHomClass.commutes, AlgHomClass.commutes]
    | add => simp [*]
    | mul => simp [*]

theorem ext_apply {f g : A ⟶ B} (e : ∀ i x, f (s i x) = g (s i x)) : f = g :=
  h.ext fun i => Hom.ext (e i)

/-- Induced map on a presentation. -/
def lift (h : CoproductData X A s) (f : ∀ i, X i ⟶ B) : A ⟶ B :=
  (h.desc B f).choose

theorem gen_lift (f : ∀ i, X i ⟶ B) (i) :
    s i ≫ h.lift f = f i :=
  (h.desc B f).choose_spec i

theorem lift_gen (f : ∀ i, X i ⟶ B) (i) (x : X i) :
    h.lift f (s i x) = f i x :=
  DFunLike.congr_fun (h.gen_lift f i) x

variable {t : ∀ i, X i ⟶ B}

def iso (h : CoproductData X A s) (k : CoproductData X B t) : A ≅ B where
  hom := h.lift t
  inv := k.lift s
  hom_inv_id := h.ext fun i => by
    rw [← Category.assoc, gen_lift, gen_lift, Category.comp_id]
  inv_hom_id := k.ext fun i => by
    rw [← Category.assoc, gen_lift, gen_lift, Category.comp_id]

theorem bijective (k : CoproductData X B t) (f : A ⟶ B) (e : ∀ i, s i ≫ f = t i) :
    Bijective f := by
  rw [show f = h.lift t from h.ext fun i => by rw [e, gen_lift]]
  exact bijective_iso (h.iso k)

end CoproductData

attribute [scoped simp] CoproductData.gen_lift CoproductData.lift_gen

namespace Presentation

variable (X)

private abbrev Free := FreeAlgebra ℂ (Σ i, (X i).carrier)

private def eval (f : ∀ i, X i ⟶ B) : Free X →ₐ[ℂ] B :=
  FreeAlgebra.lift ℂ (fun x => f x.1 x.2)

private theorem eval_gen (f : ∀ i, X i ⟶ B) (i) (x : X i) :
    eval X f (FreeAlgebra.ι ℂ ⟨i, x⟩) = f i x :=
  FreeAlgebra.lift_ι_apply ..

private def Rel (a b : Free X) : Prop :=
  ∀ B (f : ∀ i, X i ⟶ B), eval X f a = eval X f b

private abbrev Raw := RingQuot (Rel X)

private def q : Free X →ₐ[ℂ] Raw X := RingQuot.mkAlgHom _ _

private theorem q_surj : Surjective (q X) := RingQuot.mkAlgHom_surjective _ _

private def evaluate (f : ∀ i, X i ⟶ B) : Raw X →ₐ[ℂ] B :=
  RingQuot.liftAlgHom _ ⟨eval X f, fun _ _ h => h B f⟩

private theorem evaluate_q (f : ∀ i, X i ⟶ B) (a) :
    evaluate X f (q X a) = eval X f a := by
  unfold evaluate q; rw [RingQuot.liftAlgHom_mkAlgHom_apply]

private theorem detect {a b : Raw X} (h : ∀ B (f : ∀ i, X i ⟶ B),
    evaluate X f a = evaluate X f b) : a = b := by
  obtain ⟨a, rfl⟩ := q_surj X a
  obtain ⟨b, rfl⟩ := q_surj X b
  apply RingQuot.mkAlgHom_rel
  intro B f
  rw [← evaluate_q, ← evaluate_q]
  exact h _ _

private def gen (i : I) (x : X i) : Raw X :=
  q X (FreeAlgebra.ι ℂ ⟨i, x⟩)

private theorem evaluate_gen (f : ∀ i, X i ⟶ B) (i) (x : X i) :
    evaluate X f (gen X i x) = f i x := by
  rw [gen, evaluate_q, eval_gen]

private def leg (i : I) : X i →ₐ[ℂ] Raw X where
  toFun := gen X i
  map_zero' := detect _ fun _ _ => by simp [evaluate_gen]
  map_add' _ _ := detect _ fun _ _ => by simp [evaluate_gen]
  map_one' := detect _ fun _ _ => by simp [evaluate_gen]
  map_mul' _ _ := detect _ fun _ _ => by simp [evaluate_gen]
  commutes' _ := detect _ fun _ _ => by
    rw [evaluate_gen, AlgHomClass.commutes, AlgHom.commutes]

private theorem evaluate_leg (f : ∀ i, X i ⟶ B) (i) (x : X i) :
    evaluate X f (leg X i x) = f i x :=
  evaluate_gen X f i x

private theorem induction (a : Raw X) {motive : Raw X → Prop}
    (leg : ∀ i x, motive (leg X i x))
    (scalar : ∀ c, motive (algebraMap ℂ _ c))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (mul : ∀ a b, motive a → motive b → motive (a*b)) : motive a := by
  obtain ⟨a, rfl⟩ := q_surj X a
  induction a using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes]; exact scalar _
  | grade1 p => exact leg p.1 p.2
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›
  | mul => rw [map_mul]; exact mul _ _ ‹_› ‹_›

private def scalePre (z : GradingTorus) : Free X →ₐ[ℂ] Raw X :=
  FreeAlgebra.lift ℂ (fun x => leg X x.1 ((X x.1).auto z x.2))

private theorem evaluate_scalePre (f : ∀ i, X i ⟶ B) (z) (a) :
    evaluate X f (scalePre X z a) = eval X (fun i => (X i).auto z ≫ f i) a := by
  induction a using FreeAlgebra.induction with
  | grade0 => simp
  | grade1 p =>
    rcases p with ⟨i, x⟩
    rw [scalePre, FreeAlgebra.lift_ι_apply, evaluate_leg, eval_gen]
    rfl
  | add => simp [*]
  | mul => simp [*]

private def scale (z : GradingTorus) : Raw X →ₐ[ℂ] Raw X :=
  RingQuot.liftAlgHom _ ⟨scalePre X z, fun _ _ h => detect X fun _ _ => by
    rw [evaluate_scalePre, evaluate_scalePre]; exact h _ _⟩

private theorem scale_leg (z i x) :
    Presentation.scale X z (leg X i x) = leg X i ((X i).auto z x) := by
  change Presentation.scale X z (q X (FreeAlgebra.ι ℂ ⟨i, x⟩)) = _
  rw [Presentation.scale, q, RingQuot.liftAlgHom_mkAlgHom_apply, scalePre, FreeAlgebra.lift_ι_apply]

private def rotation : RepresentationTheory.Algebraic.RationalRep torusCoords (Raw X) where
  act z := (Presentation.scale X z).toLinearMap
  one a := by
    change Presentation.scale X 1 a = _
    induction a using induction X with
    | leg => rw [scale_leg, auto_one, id_apply]
    | scalar => simp
    | add => simp [*]
    | mul => simp [*]
  mul z w a := by
    change Presentation.scale X _ a = Presentation.scale X z (Presentation.scale X w a)
    induction a using induction X with
    | leg => rw [scale_leg, scale_leg, scale_leg, auto_mul, comp_apply]
    | scalar => simp
    | add => simp [*]
    | mul => simp [*]
  poly a := by
    change RepresentationTheory.Algebraic.IsPolynomial torusCoords
      (fun z => Presentation.scale X z a)
    induction a using induction X with
    | leg i x =>
      simp only [scale_leg]
      exact ((RepresentationTheory.Graded.scale (X i).L).poly x).map (leg X i).toLinearMap
    | scalar => simp only [AlgHom.commutes]; exact RepresentationTheory.Algebraic.IsPolynomial.const _
    | add _ _ h k => simp only [map_add]; exact h.add k
    | mul _ _ h k => simp only [map_mul]; exact h.mul k

private def gra : AlgebraGrading (Raw X) :=
  .ofAct (rotation X) ⟨fun z => map_one (Presentation.scale X z), fun z => map_mul
      (Presentation.scale X z)⟩

private theorem scale_eq (z a) :
    RepresentationTheory.Graded.scale (gra X).toGrading z a = Presentation.scale X z a := by
  change RepresentationTheory.Graded.scale (install (rotation X)) z a = _
  rw [scale_install]; rfl

private theorem grade_leg (i) : (X i).gra.PreservesGrading (gra X) (leg X i) := by
  refine graded_iff.mpr fun z x => ?_
  rw [scale_eq]
  exact (scale_leg X z i x).symm

private theorem even_evaluate (f : ∀ i, X i ⟶ B) :
    PreservesParity (gra X).toGrading B.L (evaluate X f).toLinearMap := by
  intro a
  rw [flipSign, scale_eq]
  change evaluate X f (Presentation.scale X _ a) = B.auto minus (evaluate X f a)
  induction a using induction X with
  | leg i x =>
    rw [scale_leg, evaluate_leg, evaluate_leg]
    exact (f i).flip x
  | scalar => simp [AlgHomClass.commutes]
  | add => simp [*]
  | mul => simp [*]

private theorem super : (gra X).Supercommutative := by
  intro i j a b ha hb
  refine detect X fun B f => ?_
  rw [map_mul, map_smul, map_mul]
  exact (even_evaluate X f).cross (even_evaluate X f) B.super ha hb

private def object : SuperAlgebra where
  carrier := Raw X
  gra := gra X
  super := super X

private def add (i : I) : X i ⟶ object X :=
  ofMaps _ (grade_leg X i)

private theorem exists_coproductData :
    ∃ A s, CoproductData X A s := by
  refine ⟨object X, add X, grade_leg X, ?_, fun B f =>
    ⟨⟨evaluate X f, even_evaluate X f⟩, fun i => Hom.ext (evaluate_leg X f i)⟩⟩
  refine top_unique ?_
  change (⊤ : Subalgebra ℂ (Raw X)) ≤ Algebra.adjoin ℂ (⋃ i, Set.range (leg X i))
  intro a h
  clear h
  induction a using induction X with
  | leg i x => exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i,x,rfl⟩)
  | scalar => exact Subalgebra.algebraMap_mem ..
  | add _ _ h k => exact Subalgebra.add_mem _ h k
  | mul _ _ h k => exact Subalgebra.mul_mem _ h k

end Presentation

/-- The signed tensor product over any index type. -/
def coproduct (X : I → SuperAlgebra) : SuperAlgebra :=
  (Presentation.exists_coproductData X).choose

def inj (X : I → SuperAlgebra) : ∀ i, X i ⟶ coproduct X :=
  (Presentation.exists_coproductData X).choose_spec.choose

theorem coproductData (X : I → SuperAlgebra) : CoproductData X (coproduct X) (inj X) :=
  (Presentation.exists_coproductData X).choose_spec.choose_spec

def lift (f : ∀ i, X i ⟶ A) : coproduct X ⟶ A :=
  (coproductData X).lift f

theorem inclusion_lift (f : ∀ i, X i ⟶ A) (i) :
    inj X i ≫ lift f = f i :=
  (coproductData X).gen_lift f i

theorem lift_inclusion (f : ∀ i, X i ⟶ A) (i) (x : X i) :
    lift f (inj X i x) = f i x :=
  (coproductData X).lift_gen f i x

attribute [scoped simp] inclusion_lift lift_inclusion

namespace CoproductData

variable {s : ∀ i, X i ⟶ A}

/-- Presentation by the ordinary (even-map) coproduct property and regular legs. -/
theorem of_up (r : ∀ i, (s i).Regular)
    (desc : ∀ B (f : ∀ i, X i ⟶ B), ∃ t : A ⟶ B, ∀ i, s i ≫ t = f i)
    (ext : ∀ B (f g : A ⟶ B), (∀ i, s i ≫ f = s i ≫ g) → f = g) :
    CoproductData X A s := by
  refine ⟨r, ?_, desc⟩
  obtain ⟨g, hg⟩ := desc _ (inj X)
  have e : g ≫ SuperAlgebra.lift s = 𝟙 _ := ext _ _ _ fun i => by
    rw [← Category.assoc, hg, inclusion_lift, Category.comp_id]
  refine top_unique fun a _ => ?_
  have h : SuperAlgebra.lift s (g a) = a := DFunLike.congr_fun e a
  rw [← h]
  clear h
  generalize g a = x
  induction x using (coproductData X).induction with
  | gen i y =>
    rw [lift_inclusion]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i, y, rfl⟩)
  | algebraMap => rw [AlgHomClass.commutes]; exact Subalgebra.algebraMap_mem ..
  | add _ _ p q => rw [map_add]; exact Subalgebra.add_mem _ p q
  | mul _ _ p q => rw [map_mul]; exact Subalgebra.mul_mem _ p q

theorem empty (X : I → SuperAlgebra) [IsEmpty I] (s : ∀ i, X i ⟶ base) :
    CoproductData X base s :=
  of_up (fun i => isEmptyElim i) (fun B _ => ⟨B.scalar, fun i => isEmptyElim i⟩)
    (fun _ _ _ _ => Subsingleton.elim _ _)

theorem scalar_bijective (h : CoproductData X A s) [IsEmpty I] :
    Bijective A.scalar :=
  (empty X (fun i => isEmptyElim i)).bijective h _ (fun i => isEmptyElim i)

theorem of_singleton [Subsingleton I] (i : I)
    (reg : (s i).Regular) (bij : Bijective (s i)) : CoproductData X A s := by
  have : IsIso (s i) := (isIso_iff_bijective _).mpr bij
  apply of_up
  · intro j
    rw [Subsingleton.elim j i]; exact reg
  · intro B f
    refine ⟨inv (s i) ≫ f i, fun j => ?_⟩
    rw [Subsingleton.elim j i, IsIso.hom_inv_id_assoc]
  · exact fun _ _ _ e => (cancel_epi (s i)).mp (e i)

theorem singleton_bijective (h : CoproductData X A s) [Subsingleton I] (i : I) :
    Bijective (s i) := by
  let f : ∀ j, X j ⟶ X i := fun j =>
    Eq.rec (motive := fun j _ => X j ⟶ X i) (𝟙 _) (Subsingleton.elim i j)
  have e : f i = 𝟙 _ := rfl
  have hf := of_singleton (s := f) i
    (by rw [e]; exact .id _) (by rw [e]; exact Function.bijective_id)
  exact hf.bijective h _ (fun j => by rw [Subsingleton.elim j i, e, Category.id_comp])

end CoproductData

end SuperAlgebra

end

end OAI.CategoryTheory.GroupoidCoefficients
