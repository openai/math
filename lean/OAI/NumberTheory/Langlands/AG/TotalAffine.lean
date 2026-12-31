module

public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QC.QSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The total space of a bundle is relatively affine

Over each affine base the total space is a retract of finite affine space, hence affine.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}

lemma IsAffine.of_retract (h : IsAffine Y) (i : X ⟶ Y) (r : Y ⟶ X) (e : i ≫ r = 𝟙 X) :
    IsAffine X := by
  have er {A} (x : X A) : r.app (i.app x) = x := congrArg (·.app x) e
  have sq : IsPullback i i (prod.lift (𝟙 _) (𝟙 _)) (prod.lift (𝟙 _) (r ≫ i)) := by
    apply isPullback_of_app
    · apply prod.hom_ext
      · rfl
      · change i = (i ≫ r) ≫ i
        rw [e, Category.id_comp]
    · intro A a b hab _
      rw [← er a, ← er b, hab]
    · intro A a b E
      have : a = b := congrArg Prod.fst E
      subst b
      have E' : i.app (r.app a) = a := congrArg Prod.snd E.symm
      exact ⟨_, E', E'⟩
  exact .of_pullback sq h h (.of_pullback (prod.isPullback ..) h h .pt)

namespace QC

variable {A : CommAlgCat.{0} k}

private lemma total_affine_free (ι : Type) [Finite ι] :
    IsAffine (qsum (fun _ : ι => unit (Spec A))).total := by
  let M := qsum (fun _ : ι => unit (Spec A))
  let R := CommAlgCat.of k (MvPolynomial ι k)
  let ev : Spec A ×ₛ Spec R ⟶ M.total :=
    ⟨fun {B} p => ⟨p.1, fun j => (show R ⟶ B from p.2).hom (MvPolynomial.X j)⟩, fun _ _ => rfl⟩
  let lift : M.total ⟶ Spec R :=
    ⟨fun {B} p => CommAlgCat.ofHom
        (MvPolynomial.aeval (show ι → B from p.2)),
      by
        intro B C f p
        apply CommAlgCat.hom_ext
        apply MvPolynomial.algHom_ext
        intro j
        change MvPolynomial.aeval (fun j => f.hom ((show ι → B from p.2) j)) (MvPolynomial.X j) =
          f.hom (MvPolynomial.aeval (show ι → B from p.2) (MvPolynomial.X j))
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]⟩
  refine (.of_retract (.of_pullback (prod.isPullback ..) (.spec A) (.spec R) .pt)
    (prod.lift M.totalProj lift) ev ?_)
  ext B p
  exact total_ext rfl (funext fun j => MvPolynomial.aeval_X (show ι → B from p.2) j)

private lemma total_affine_spec {M : QC (Spec A)}
    (hm : FiniteProjective A (M.obj (𝟙 A))) : IsAffine M.total := by
  have := hm.finite
  have := hm.projective
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A (M.obj (𝟙 A))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  let N := qsum (fun _ : Fin n => unit (Spec A))
  let i : M ⟶ N := specHom g
  let r : N ⟶ M := specHom f
  have e : i ≫ r = 𝟙 M := spec_hom_ext (by
    intro m
    change (specHom (M := N) f).app _ ((specHom (N := N) g).app _ m) = m
    rw [specHom_app, specHom_app]
    exact DFunLike.congr_fun hg m)
  refine (total_affine_free (Fin n)).of_retract (totalMap i) (totalMap r) ?_
  change totalMap (i ≫ r) = _
  rw [e]
  rfl

lemma IsBundle.affine {M : QC X} (h : M.IsBundle) : Affine M.totalProj := by
  intro A S i g j sq
  have ha := total_affine_spec (M := (QC.pull j).obj M) (h _)
  exact ha.of_iso ((isPullback_total j M).isoIsPullback _ _ sq)

end QC

end OAI.NumberTheory.Langlands.AG
