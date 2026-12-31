module

public import OAI.AlgebraicGeometry.Langlands.CompletedResidueFields
public import OAI.AlgebraicGeometry.Langlands.BerkMap
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Functoriality of completed residue fields
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Berk

open Langlands

section

variable {K : Type*} [NontriviallyNormedField K]
  {A : Type*} [SeminormedCommRing A] [NormedAlgebra K A]
  {B : Type*} [SeminormedCommRing B] [NormedAlgebra K B]
  (f : A →ₐ[K] B)

lemma _root_.OAI.AlgebraicGeometry.Langlands.AlgHom.bound_of_continuous (hf : Continuous f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖x‖ := by
  let g : A →L[K] B := ⟨f.toLinearMap, hf⟩
  exact ⟨‖g‖, g.le_opNorm⟩

def mapCont (hf : Continuous f) : Berk B → Berk A :=
  pull f (f.bound_of_continuous hf)

@[simp] lemma mapCont_apply (hf : Continuous f) (y : Berk B) (a : A) :
    mapCont f hf y a = y (f a) := rfl

@[fun_prop] lemma continuous_mapCont (hf : Continuous f) : Continuous (mapCont f hf) :=
  continuous_pull ..

@[simp] lemma mapCont_val (x : Berk A) (z : Berk (x.H K)) :
    mapCont (x.val K) (x.continuous_val K) z = x := by
  ext a
  rw [mapCont_apply, eq_norm, norm_val]

end

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type*} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable (f : A →ₐ[K] B) {x : Berk A} {y : Berk B} (h : map f y = x)

def mapH : x.H K →ₐ[K] y.H K :=
  x.lift ((y.val K).comp f) (by rw [← h]; simp)

@[simp] lemma mapH_val (a : A) : mapH f h (x.val K a) = y.val K (f a) :=
  lift_val ..

@[simp] lemma norm_mapH (z : x.H K) : ‖mapH f h z‖ = ‖z‖ := norm_lift ..

lemma isometry_mapH : Isometry (mapH f h) := isometry_lift _ _ _

@[fun_prop] lemma continuous_mapH : Continuous (mapH f h) := (isometry_mapH f h).continuous

@[simp] lemma mapH_id (x : Berk A) :
    mapH (AlgHom.id K A) (map_id x) = AlgHom.id K _ :=
  H_ext x _ _ (by fun_prop) continuous_id (fun _ => mapH_val ..)

lemma mapH_comp (g : B →ₐ[K] C) {z : Berk C} (k : map g z = y) :
    mapH (g.comp f) (show map _ z = x by rw [map_comp, k, h]) = (mapH g k).comp (mapH f h) :=
  H_ext x _ _ (by fun_prop) ((continuous_mapH ..).comp (continuous_mapH ..)) (by simp)


lemma mapH_surjective (hv : ∀ b, y.val K b ∈ Set.range (mapH f h)) :
    Function.Surjective (mapH f h) := by
  intro z
  refine closure_minimal ?_ (isometry_mapH f h).isClosedEmbedding.isClosed_range (y.dense_frac K z)
  rintro _ ⟨a,b,-,rfl⟩
  obtain ⟨a',ha⟩ := hv a
  obtain ⟨b',hb⟩ := hv b
  exact ⟨a' / b', by rw [map_div₀, ha, hb]⟩

lemma mapH_surjective_of_denseRange (hd : DenseRange f) : Function.Surjective (mapH f h) :=
  mapH_surjective f h fun b => hd.induction_on b
    ((isometry_mapH f h).isClosedEmbedding.isClosed_range.preimage (y.continuous_val K))
    (fun a => ⟨_, mapH_val f h a⟩)

end OAI.AlgebraicGeometry.Langlands.Berk
