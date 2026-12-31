module

public import OAI.AlgebraicGeometry.Langlands.Berk.Push
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.CompletedResidueFields
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Finite push -/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]
  [IsAlgClosed K]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid K B] (f : A →ₐ[K] B)

theorem pt_of_map_finite (hf : f.Finite) {y : Berk B} {z : A →ₐ[K] K} (hy : map f y = pt z) :
    ∃ w, pt (K := K) w = y := by
  let I := RingHom.ker (y.val K)
  have he : I.comap f.toRingHom = RingHom.ker z := by
    ext a
    change y.val K (f a) = 0 ↔ z a = 0
    rw [← norm_eq_zero, norm_val, ← map_apply, hy, pt_apply, norm_eq_zero]
  have : I.IsPrime := RingHom.ker_isPrime _
  have hm : I.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap f.toRingHom
      (RingHom.Finite.to_isIntegral hf) I (he.symm ▸ pt_ker_isMaximal z)
  obtain ⟨w,hw⟩ := Affinoid.exists_pt_of_maximal K I hm
  refine ⟨w, ?_⟩
  ext b
  have hz : y.val K (b - algebraMap K B (w b)) = 0 := by
    change _ ∈ I
    rw [← hw]
    simp
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at hz
  rw [pt_apply, ← norm_val K, hz, norm_algebraMap']

theorem fullFibers_finite (hf : f.Finite) (hi : Function.Injective f) :
    FullFibers f :=
  ⟨surjective_finite f hf hi, fun h => pt_of_map_finite f hf h⟩

theorem WPSHOn.push_finite (hf : f.Finite) (hi : Function.Injective f)
    {g : (B →ₐ[K] K) → ℝ} (hg : WPSHOn (inner K B) g)
    (hc : ∀ x ∈ inner K A, Covered K x) :
    WPSHOn (inner K A) (push f g) :=
  (fullFibers_finite f hf hi).wpshOn_push hc
    (hg.mono fun y => (map_mem_inner_iff f hf y).mp)

end OAI.AlgebraicGeometry.Langlands.Berk
