module

public import OAI.AlgebraicGeometry.Langlands.BerkovichSpectra
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Continuous
public import OAI.AlgebraicGeometry.Langlands.Affinoid.TateAffinoid

/-!
# Maps of strict affinoid spectra
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Berk

open Topology Filter

section PointsTopology

variable {K A : Type*} [NormedField K] [CommRing A] [Algebra K A]

/-- Pointwise topology on rational points. -/
scoped instance : TopologicalSpace (A →ₐ[K] K) :=
  .induced DFunLike.coe inferInstance

lemma isEmbedding_coe_pts : IsEmbedding (DFunLike.coe : (A →ₐ[K] K) → A → K) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

lemma continuous_pts_iff {X : Type*} [TopologicalSpace X] {f : X → A →ₐ[K] K} :
    Continuous f ↔ ∀ a, Continuous (fun x => f x a) :=
  isEmbedding_coe_pts.isInducing.continuous_iff.trans continuous_pi_iff

@[fun_prop]
lemma continuous_eval_pt (a : A) : Continuous (fun f : A →ₐ[K] K => f a) :=
  continuous_pts_iff.mp continuous_id a

@[fun_prop]
lemma _root_.OAI.AlgebraicGeometry.Langlands.Analyt.continuous_pt : Continuous (Analyt.pt : (A →ₐ[K] K) → _) :=
  Analyt.continuous_iff.mpr fun a => (continuous_eval_pt (K := K) a).norm

lemma _root_.OAI.AlgebraicGeometry.Langlands.Analyt.pt_injective : Function.Injective (Analyt.pt : (A →ₐ[K] K) → _) := by
  intro x y h
  ext a
  have := DFunLike.congr_fun h (a - algebraMap K A (y a))
  simpa [sub_eq_zero] using this

lemma _root_.OAI.AlgebraicGeometry.Langlands.Analyt.isEmbedding_pt : IsEmbedding (Analyt.pt : (A →ₐ[K] K) → _) := by
  refine ⟨isInducing_iff_nhds.mpr fun x => ?_, Analyt.pt_injective⟩
  refine le_antisymm (map_le_iff_le_comap.mp (Analyt.continuous_pt.tendsto x)) ?_
  rw [isEmbedding_coe_pts.nhds_eq_comap, ← map_le_iff_le_comap]
  change Tendsto DFunLike.coe _ _
  refine tendsto_pi_nhds.mpr fun a => ?_
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Function.comp_def, dist_eq_norm_sub] using
    ((Analyt.continuous_eval (a - algebraMap K A (x a))).tendsto (Analyt.pt x)).comp
      (tendsto_comap (f := Analyt.pt))

end PointsTopology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid K A]
    {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
      [CompleteSpace B] [Affinoid K B]

/-- Contravariant map, using automatic continuity. -/
def map (f : A →ₐ[K] B) : Berk B → Berk A :=
  pull f (Affinoid.bound f)

@[simp] lemma map_apply (f : A →ₐ[K] B) (x : Berk B) (a : A) :
    map f x a = x (f a) := rfl

@[fun_prop] lemma continuous_map (f : A →ₐ[K] B) : Continuous (map f) :=
  continuous_pull ..

lemma map_injective (f : A →ₐ[K] B) (hf : DenseRange f) : Function.Injective (map f) :=
  pull_injective _ _ hf

@[simp] lemma map_id (x : Berk A) : map (AlgHom.id K A) x = x := rfl

@[simp]
lemma map_comp {C : Type*} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C] (g : B →ₐ[K] C) (f : A →ₐ[K] B) (x : Berk C) :
    map (g.comp f) x = map f (map g x) := rfl

/-- A classical point in the spectrum. -/
def pt (f : A →ₐ[K] K) : Berk A := map f (ofField K)

@[simp] lemma pt_apply (f : A →ₐ[K] K) (a : A) : pt f a = ‖f a‖ := rfl
@[simp] lemma map_pt (f : A →ₐ[K] B) (y : B →ₐ[K] K) :
    map f (pt y) = pt (y.comp f) := rfl
@[simp] lemma analyt_pt (f : A →ₐ[K] K) :
    (pt f).analyt K = Analyt.pt f := rfl

@[fun_prop] lemma continuous_pt : Continuous (pt : (A →ₐ[K] K) → _) :=
  continuous_iff.mpr fun a => (continuous_eval_pt (K := K) a).norm

lemma isEmbedding_pt : IsEmbedding (pt : (A →ₐ[K] K) → _) :=
  IsEmbedding.of_comp continuous_pt (continuous_analyt K) Analyt.isEmbedding_pt

lemma pt_injective : Function.Injective (pt : (A →ₐ[K] K) → _) :=
  isEmbedding_pt.injective

end OAI.AlgebraicGeometry.Langlands.Berk
