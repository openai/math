module

public import OAI.NumberTheory.Langlands.AG.FrobeniusAbsolute
public import OAI.NumberTheory.Langlands.AG.FrobeniusGeometry
public import OAI.NumberTheory.Langlands.AG.QC.Tensor
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.QC.Unit
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Cartesian
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Absolute Frobenius push

Exactness, preservation of bundles in smooth case, projection formula,
and evaluation on étale charts or stalks.
-/

public section
open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.AG.QC
open Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

private lemma res_bundle {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} (hf : φ.Finite) (hfp : φ.FinitePresentation) (hflat : φ.Flat)
    (h : FiniteProjective S N) {g : M →ₛₗ[φ] N} (hg : Function.Bijective g) :
    FiniteProjective R M := by
  let := φ.toAlgebra
  have : Module.Finite R S := hf
  have : Module.Flat R S := hflat
  have : Algebra.FinitePresentation R S := hfp
  have := Module.FinitePresentation.of_finite_of_finitePresentation R S
  have := h.finite
  have := h.projective
  have := Module.finitePresentation_of_projective S N
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := ⟨fun r s n => smul_assoc (φ r) s n⟩
  have := Module.FinitePresentation.trans R N S
  have := Module.Flat.trans R S N
  have : Module.Projective R N := Module.Flat.projective_of_finitePresentation
  let l : M →ₗ[R] N := ⟨g.toAddHom, g.map_smul'⟩
  let e := LinearEquiv.ofBijective l hg
  exact ⟨.equiv e.symm, .of_equiv e.symm⟩

lemma IsBundle.push_finite_flat {M : QC X} (h : M.IsBundle) {f : X ⟶ Y}
    (hf : FiniteMap f) (hfp : LocallyFinitePresentation f) (hflat : Flat f) :
    ((push f).obj M).IsBundle := by
  intro A y
  have := hf.affine.hasPush
  obtain ⟨B, φ, i, sq⟩ := hf.affine.exists_sq (ofPoint y)
  exact res_bundle (φ := φ.hom.toRingHom) (hf.ring sq)
    ((hfp.base sq).spec) ((hflat.base sq).spec)
    (h _) (bijective_pushMapAt sq hf.affine M)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma IsBundle.frobPush [TargetLocal (k := k) FiniteMap]
    {M : QC X} (h : M.IsBundle) (hs : Smooth (toPt X)) :
    ((frobPush p X).obj M).IsBundle := by
  have hf := hs.locallyFinitePresentation
  have : ((baseChange (rootTwist p)).obj M).IsBundle := fun _ x => h x
  exact this.push_finite_flat (finiteMap_rootProjHom p hf.locallyFiniteType)
    (locallyFinitePresentation_rootProjHom p hf) (flat_rootProjHom p hs)

lemma frobPush_unit_isBundle [TargetLocal (k := k) FiniteMap]
    (hs : Smooth (toPt X)) :
    ((frobPush p X).obj (unit X)).IsBundle :=
  IsBundle.frobPush p
    (fun A _ => show FiniteProjective A A from ⟨inferInstance, inferInstance⟩) hs

lemma IsFinite.frobPush [TargetLocal (k := k) FiniteMap]
    {M : QC X} (h : M.IsFinite) (hf : LocallyFiniteType (toPt X)) :
    ((frobPush p X).obj M).IsFinite := by
  have h' : ((baseChange (rootTwist p)).obj M).IsFinite := fun _ x => h x
  have hm := finiteMap_rootProjHom p hf
  have := hm.affine.hasPush
  exact h'.push hm

lemma frobPush_preservesFiniteLimits (ha : Affine (X.rootProjHom p)) :
    PreservesFiniteLimits (frobPush p X) := by
  have := ha.hasPush
  unfold frobPush
  infer_instance

lemma frobPush_preservesFiniteColimits (ha : Affine (X.rootProjHom p)) :
    PreservesFiniteColimits (frobPush p X) := by
  have := ha.hasPush
  have := ha.preservesFiniteColimits_push
  unfold frobPush
  exact comp_preservesFiniteColimits _ _

lemma frobPush_projection (ha : Affine (X.rootProjHom p)) (M N : QC X) :
    Nonempty (((frobPush p X).obj M).tensor N ≅
      (frobPush p X).obj (M.tensor ((frobPull p X).obj N))) := by
  have := ha.hasPush
  let M' := (baseChange (rootTwist p)).obj M
  change Nonempty (_ ≅ (push (X.rootProjHom p)).obj
    (M'.tensor ((frobPull p X ⋙ baseChange (rootTwist p)).obj N)))
  rw [frobPull_baseChange]
  have := ha.isIso_projectionMap M' N
  let e := asIso (projectionMap (X.rootProjHom p) M' N)
  exact ⟨e⟩

private lemma bij_map (M : QC X) (i : A ⟶ B) [IsIso i]
    {x : X A} {y : X B} (e : X.map i x = y) :
    Function.Bijective (M.mapL i e) := by
  change Function.Bijective (M.map i e)
  refine Function.bijective_iff_has_inverse.mpr ⟨M.map (inv i)
    (by rw [← e, ← X.map_comp, IsIso.hom_inv_id, X.map_id]), fun a => ?_, fun b => ?_⟩
  · simp
  · simp

private lemma transport_map (M : QC X) (x : X A) (i : A ⟶ B)
    (hi : Function.Bijective i) (L : ModuleCat.{0} A)
    (σ : A →+* A)
    (g : L →ₛₗ[i.hom.toRingHom.comp σ] M.obj (X.map i x)) (hg : Function.Bijective g) :
    ∃ e : L →ₛₗ[σ] M.obj x, Function.Bijective e := by
  have : IsIso i := (ConcreteCategory.isIso_iff_bijective _).mpr hi
  let f : _ →ₛₗ[(inv i).hom.toRingHom] _ := M.mapL (x := X.map i x) (y := x) (inv i)
    (by rw [← X.map_comp, IsIso.hom_inv_id, X.map_id])
  have : RingHomCompTriple (i.hom.toRingHom.comp σ) (inv i).hom.toRingHom σ :=
    ⟨RingHom.ext fun a => ConcreteCategory.congr_hom (IsIso.hom_inv_id i) (σ a)⟩
  exact ⟨f.comp g, (bij_map M _ _).comp hg⟩

lemma exists_frobPush (ha : Affine (X.rootProjHom p)) (x : X A)
    (sq : IsPullback ((ofPoint x).baseChange (rootTwist p)) ((Spec A).rootProjHom p)
      (X.rootProjHom p) (ofPoint x)) (M : QC X) :
    ∃ e : ((frobPush p X).obj M).obj x →ₛₗ[pfrob A p] M.obj x, Function.Bijective e := by
  let B := restrictAlg (pfrob k p) A
  have sq' : IsPullback (rootSpec p A).inv (Spec.map (relFrobAlg p A)) ((Spec A).rootProjHom p)
      (𝟙 _) := by
    refine .of_horiz_isIso ⟨Space.hom_ext (fun C f => CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))⟩
    exact (map_pow f.hom a p).symm
  have sq'' := sq'.paste_horiz sq
  rw [Category.id_comp] at sq''
  have := ha.hasPush
  exact transport_map M x ((rootSpec p A).inv.app (𝟙 B)) Function.bijective_id _ _
    (pushMapAt sq'' ((baseChange (rootTwist p)).obj M))
    (bijective_pushMapAt sq'' ha _)

lemma exists_frobPush_etale (ha : Affine (X.rootProjHom p)) {x : X A}
    (hx : Etale (ofPoint x)) (M : QC X) :
    ∃ e : ((frobPush p X).obj M).obj x →ₛₗ[pfrob A p] M.obj x, Function.Bijective e :=
  exists_frobPush p ha x (hx.rootProj p) M

lemma exists_frobPush_stalk [IsScheme X] (ha : Affine (X.rootProjHom p))
    (x : X.Pt) (M : QC X) :
    ∃ e : ((frobPush p X).obj M).obj (stalkPoint x) →ₛₗ[pfrob (stalk x) p] M.obj (stalkPoint x),
      Function.Bijective e := by
  apply exists_frobPush p ha
  refine isPullback_of_app (rootProjHom_nat p _) (fun _ _ _ h _ => app_injective (ofStalk x) h)
    (fun A y z e => ?_)
  change X (rootAlg p A) at y
  change X.map (rootProj p A) y = X.map z (stalkPoint x) at e
  have h (q) : point y q ≤ x := by
    erw [← primeMap_rootProj p A q, ← point_map, e, point_map]
    exact (isStalk x).le _
  obtain ⟨a, rfl⟩ := (isStalk x).lift y h
  exact ⟨a, rfl, stalk_ext ((X.map_comp ..).trans e)⟩

end OAI.NumberTheory.Langlands.AG.QC
