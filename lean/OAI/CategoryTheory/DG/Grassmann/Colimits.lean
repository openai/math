import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
import OAI.CategoryTheory.DG.Chains.GradedPieces
import OAI.CategoryTheory.DG.Grassmann.Tensor
import OAI.CategoryTheory.DG.PointRewrite

/-!
Even-linear maps out of an envelope descend along colimit presentations of the complex.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
open _root_.CategoryTheory.Limits Chains

def envelopeFunctor : Cochain ⥤ Vect where
  obj X := ModuleCat.of ℂ (Grassmann X)
  map f := ModuleCat.ofHom (evenLinear_map f).linear
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (map_id))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (map_comp f g))

namespace Colimit

set_option backward.isDefEq.respectTransparency false

def includeGrade (s : Support) (i : Degree) : graded i ⟶ envelopeFunctor where
  app X := ModuleCat.ofHom ((monomial s).comp (X.G i).subtype)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (map_monomial f s x.val).symm)

variable {J : Type} [SmallCategory J] {F : J ⥤ Cochain} {c : Cocone F}
  (h : IsColimit c) (q : Cocone (F ⋙ envelopeFunctor))

def projected (s : Support) (i : Degree) : Cocone (F ⋙ graded i) where
  pt := q.pt
  ι := Functor.whiskerLeft F (includeGrade s i) ≫ q.ι

include h

def descMap : envelopeFunctor.obj c.pt ⟶ q.pt :=
  ModuleCat.ofHom (extend (fun s => sumPieces fun i =>
    ((isColimitOfPreserves (graded i) h).desc (projected q s i)).hom))

lemma descMap_includeGrade (s : Support) (i : Degree) (e : sign ℂ i = paritySign s) :
    (includeGrade s i).app c.pt ≫ descMap h q =
      (isColimitOfPreserves (graded i) h).desc (projected q s i) := by
  refine ModuleCat.hom_ext (LinearMap.ext ?_)
  intro x
  unfold descMap
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  change extend _ (monomial s x.val) = _
  rw [extend_monomial (matchesParity x.property e), sumPieces_apply _ x.property]
  rfl

omit h in
lemma includeGrade_ext {X : Cochain} {Y : Vect} {f g : envelopeFunctor.obj X ⟶ Y}
    (m : ∀ s i, sign ℂ i = paritySign s → (includeGrade s i).app X ≫ f = (includeGrade s i).app X ≫
        g) :
    f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext ?_)
  intro x
  change Grassmann X at x
  induction x using induction_graded with
  | add => simp [*]
  | gen s i x x' e =>
    exact ConcreteCategory.congr_hom (m s i e) (⟨x, x'⟩ : X.G i)

def preserved : IsColimit (envelopeFunctor.mapCocone c) where
  desc := descMap h
  fac q j := by
    change envelopeFunctor.map (c.ι.app j) ≫ descMap h q = _
    apply includeGrade_ext
    intro s i e
    erw [← (includeGrade s i).naturality_assoc, descMap_includeGrade h q s i e]
    exact (isColimitOfPreserves (graded i) h).fac _ j
  uniq q m hm := by
    apply includeGrade_ext
    intro s i e
    rw [descMap_includeGrade h q s i e]
    refine (isColimitOfPreserves (graded i) h).uniq (projected q s i) _ ?_
    intro j
    change (graded i).map (c.ι.app j) ≫ _ = _
    erw [(includeGrade s i).naturality_assoc, hm j]
    rfl

end Colimit

instance : PreservesColimits envelopeFunctor :=
  ⟨@fun _ _ => ⟨@fun _ => ⟨fun h => ⟨Colimit.preserved h⟩⟩⟩⟩

namespace Multicofork

variable {J : MultispanShape.{0, 0}} {I : MultispanIndex J Cochain}
  {c : _root_.CategoryTheory.Limits.Multicofork I} (h : IsColimit c) {X : Cochain}

include h

lemma linear_ext {f g : Grassmann c.pt →ₗ[ℂ] Grassmann X}
    (e : ∀ a x, f (map (c.π a) x) = g (map (c.π a) x)) (x) :
    f x = g x := by
  let u : (c.map envelopeFunctor).pt ⟶ envelopeFunctor.obj X := ModuleCat.ofHom f
  let v : (c.map envelopeFunctor).pt ⟶ envelopeFunctor.obj X := ModuleCat.ofHom g
  have eqn : u = v :=
    Multicofork.IsColimit.hom_ext (c.isColimitMapOfPreserves envelopeFunctor h)
      (fun a => ModuleCat.hom_ext (LinearMap.ext (e a)))
  exact ConcreteCategory.congr_hom eqn x

lemma determining :
    Determining (fun p : Σ a, Grassmann (I.right a) => map (c.π p.1) p.2) := by
  intro X f g hf hg e x
  exact linear_ext h (f := hf.linear) (g := hg.linear) (fun a x => e ⟨a, x⟩) x

variable (f : ∀ a, Grassmann (I.right a) → Grassmann X)
  (s : ∀ a, EvenLinear (f a))
  (d : ∀ a y, f _ (map (I.fst a) y) = f _ (map (I.snd a) y))

include s d

lemma exists_desc :
    ∃ g : Grassmann c.pt → Grassmann X, EvenLinear g ∧ ∀ a x, g (map (c.π a) x) = f a x := by
  let k (a) : (I.map envelopeFunctor).right a ⟶ envelopeFunctor.obj X :=
    ModuleCat.ofHom (s a).linear
  have hk (a) : (I.map envelopeFunctor).fst a ≫ k _ = (I.map envelopeFunctor).snd a ≫ k _ :=
    ModuleCat.hom_ext (LinearMap.ext (d a))
  let e := c.isColimitMapOfPreserves envelopeFunctor h
  let g : Grassmann c.pt →ₗ[ℂ] Grassmann X := (Multicofork.IsColimit.desc e k hk).hom
  have spec (a) (x) : g (map (c.π a) x) = f a x :=
    ConcreteCategory.congr_hom (Multicofork.IsColimit.fac e k hk a) x
  refine ⟨g, EvenLinear.mkLinear g ?_, spec⟩
  intro t ht
  refine linear_ext h (f := g.comp (wedgeMul t)) (g := (wedgeMul t).comp g) ?_
  intro a x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (evenLinear_map _).wedgeMul ht,
    spec, spec, (s a).wedgeMul ht]

end Multicofork

end Grassmann

end

end OAI.CategoryTheory.DG
