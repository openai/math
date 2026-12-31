module

public import OAI.NumberTheory.Langlands.AG.Kernel
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.IsBC.Res
import OAI.NumberTheory.Langlands.IsBCExact
import Mathlib.RingTheory.Flat.Equalizer

/-! # Pulling the ideal sheaf of a relatively flat closed subscheme -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

open Algebra.Langlands NumberTheory.Langlands

open AG _root_.CategoryTheory Space QC

open Function

private lemma injective_of_last_flat {A B : Type} [CommRing A] [CommRing B]
    {M N P M' N' : Type}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] [Module.Flat A P]
    [AddCommGroup M'] [Module B M'] [AddCommGroup N'] [Module B N']
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (f' : M' →ₗ[B] N')
    {σ : A →+* B} {u : M →ₛₗ[σ] M'} {v : N →ₛₗ[σ] N'}
    (hu : IsBC u) (hv : IsBC v) (p : ∀ x, v (f x) = f' (u x))
    (hi : Injective f) (hs : Surjective g) (he : Exact f g) :
    Injective f' := by
  obtain ⟨alg, rfl⟩ : ∃ _ : Algebra A B, algebraMap A B = σ := ⟨σ.toAlgebra, rfl⟩
  intro x y h
  obtain ⟨x, rfl⟩ := hu.fromTensor.surjective x
  obtain ⟨y, rfl⟩ := hu.fromTensor.surjective y
  rw [← hu.fromTensor_natural hv p, ← hu.fromTensor_natural hv p] at h
  exact congrArg _ (LinearMap.lTensor_injective_of_exact_of_flat g hs f hi he B
    (hv.fromTensor.injective h))

variable {k : Type} [CommRing k] {Z X Y : Space k} {R S A B : CommAlgCat.{0} k}
  {d : Z ⟶ X} {p : X ⟶ Spec R}
  {M : QC X} {c : M ⟶ unit X}

-- Injection of ideal into structure sheaf on affine “rectangles”,
-- i.e., base changes of affine charts (or flat test affines). Since
-- quotient is flat over the original base ring, use pure injectivity.
private lemma injective_rectangle
    (hc : (imageIdeal c).IsSheaf c) (hd : (imageIdeal c).Defines d)
    (hp : Flat (d ≫ p))
    {a : R ⟶ A} {s : R ⟶ S} {f : A ⟶ B} {b : S ⟶ B}
    (sq : IsPushout a s f b) (x : X A)
    (h : ofPoint x ≫ p = Spec.map a) (hx : Flat (ofPoint x)) :
    Injective (c.app (X.map f x)) := by
  obtain ⟨C, g, hs, hg⟩ := exists_quotient ((imageIdeal c).val x)
  obtain ⟨z, hz⟩ := hd.exists_sq x g hs hg
  have hF : Flat (Spec.map (a ≫ g)) := by
    rw [Spec.map_comp, ← h, ← hz.w_assoc]
    exact (hx.base hz.flip).comp hp
  let ar := a.hom.toRingHom
  let br := b.hom.toRingHom
  let cr := (a ≫ g).hom.toRingHom
  have hF' : cr.Flat := locally_spec.mp hF
  have : Module.Flat R (Res cr C) := hF'
  let i : Res ar (M.obj x) →ₗ[R] Res ar A := Res.map rfl (c.appL x)
  let j : Res ar A →ₗ[R] Res cr C := Res.map rfl g.hom.toRingHom.toSemilinearMap
  let i' : Res br (M.obj (X.map f x)) →ₗ[S] Res br B := Res.map rfl (c.appL _)
  refine injective_of_last_flat i j i'
    ((M.isBC f (x := x) rfl).res sq.cr)
    (((unit X).isBC f (x := x) rfl).res sq.cr)
    (fun m => (c.naturality f rfl m).symm) (hc.injective _ hx) hs ?_
  exact fun t => SetLike.ext_iff.mp hg t

lemma injective_pull [IsScheme X]
    (hc : (imageIdeal c).IsSheaf c) (hd : (imageIdeal c).Defines d)
    (hp : Flat (d ≫ p))
    {s : R ⟶ S} {g : Y ⟶ X} {q : Y ⟶ Spec S}
    (sq : IsPullback g q p (Spec.map s))
    {C : CommAlgCat.{0} k} (z : Y C) (hz : Flat (ofPoint z)) :
    Injective (((pull g).map c).app z) := by
  refine injective_of_flat_cover (fun t => ?_) hz
  obtain ⟨A, x, hx, ht⟩ := IsScheme.exists_chart (ptMap g t)
  obtain ⟨a, ha⟩ := Spec.map_surjective (ofPoint x ≫ p)
  let f := Limits.pushout.inl a s
  let b := Limits.pushout.inr a s
  have rect : IsPushout a s f b := .of_hasPushout _ _
  obtain ⟨j, hj, he⟩ := sq.exists_lift (Spec.map f ≫ ofPoint x) (Spec.map b)
    (by rw [Category.assoc, ← ha, rect.spec.w])
  have sq' : IsPullback j (Spec.map f) g (ofPoint x) := by
    refine .of_right ?_ hj sq.flip
    rw [he, ← ha]
    exact rect.flip.spec
  refine ⟨_, j.app (𝟙 _), ?_, ?_, ?_⟩
  · rw [ofPoint_app_id]
    exact hx.flat.base sq'.flip
  · rw [← range_ptMap_ofPoint, ofPoint_app_id, sq'.range_ptMap, range_ptMap_ofPoint]
    exact ht
  · change Injective (c.app ((j ≫ g).app (𝟙 _)))
    rw [hj, ← ofPoint_map, ofPoint_app _ (𝟙 _), Space.map_id]
    exact injective_rectangle hc hd hp rect x ha.symm hx.flat

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
