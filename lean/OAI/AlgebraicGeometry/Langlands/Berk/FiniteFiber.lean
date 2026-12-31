module

public import Mathlib.RingTheory.Finiteness.Defs
public import OAI.AlgebraicGeometry.Langlands.HMap

import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Finite fibers and completed residue extensions
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Berk

open scoped TensorProduct

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

variable (f : A →ₐ[K] B) {x : Berk A} {y : Berk B}

/-- Compatible normed structure extending the algebra induced by `mapH`. -/
noncomputable abbrev normedAlgebraH (h : map f y = x) : NormedAlgebra (x.H K) (y.H K) where
  toAlgebra := (mapH f h).toAlgebra
  norm_smul_le a b := by
    change ‖mapH f h a * b‖ ≤ _
    rw [norm_mul, norm_mapH]

lemma towerH (h : map f y = x) :
    letI := normedAlgebraH f h; IsScalarTower K (x.H K) (y.H K) :=
  letI := normedAlgebraH f h
  IsScalarTower.of_algebraMap_eq fun c => (mapH f h).commutes c |>.symm

lemma finite_mapH (hf : f.Finite) (h : map f y = x) :
    (mapH f h).Finite := by
  let := normedAlgebraH f h
  let := f.toAlgebra
  let := (x.val K).toAlgebra
  let := ((y.val K).comp f).toAlgebra
  have : IsScalarTower A (x.H K) (y.H K) :=
    .of_algebraMap_eq fun a => (mapH_val f h a).symm
  have : Module.Finite A B := hf
  let i : B →ₐ[A] y.H K := { y.val K with commutes' := fun _ => rfl }
  let q := Algebra.TensorProduct.lift (Algebra.ofId (x.H K) (y.H K)) i
    (fun _ _ => Commute.all ..)
  have hq (b) : y.val K b ∈ q.range :=
    ⟨1 ⊗ₜ[A] b, by
      change q (1 ⊗ₜ[A] b) = _
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]; rfl⟩
  have : Module.Finite (x.H K) q.range := Module.Finite.range q.toLinearMap
  have hc : IsClosed (q.range : Set (y.H K)) := by
    have : Module.Finite (x.H K) q.range.toSubmodule := this
    exact q.range.toSubmodule.closed_of_finiteDimensional
  change Module.Finite (x.H K) (y.H K)
  refine Module.Finite.of_surjective q.toLinearMap fun z =>
    show z ∈ q.range from closure_minimal ?_ hc (y.dense_frac K z)
  rintro _ ⟨a,b,-,rfl⟩
  rw [div_eq_mul_inv]
  exact q.range.mul_mem (hq a) (q.range.inv_mem_of_algebraic (x := ⟨_, hq b⟩)
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, hq b⟩ : q.range)).algHom q.range.val))

lemma fiber_finite (hf : f.Finite) (x : Berk A) : (map f ⁻¹' {x}).Finite := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  let L := AlgebraicClosure (x.H K)
  let := spectralNorm.normedField (x.H K) L
  let := spectralNorm.normedAlgebra (x.H K) L
  let := ((algebraMap (x.H K) L).comp (x.val K).toRingHom).toAlgebra
  have h (y : map f ⁻¹' {x}) : ∃ t : B →ₐ[A] L, ∀ b, ‖t b‖ = y.val b := by
    have he : map f y = x := y.property
    let := normedAlgebraH f he
    have : Module.Finite (x.H K) (y.val.H K) := finite_mapH f hf he
    let j : y.val.H K →ₐ[x.H K] L := IsAlgClosed.lift
    have hc : Continuous j := j.toLinearMap.continuous_of_finiteDimensional
    have hn (u) : ‖j u‖ = ‖u‖ := (mapCont j hc (ofField L)).eq_norm _ _
    refine ⟨{ j.toRingHom.comp (y.val.val K).toRingHom with commutes' := ?_ }, ?_⟩
    · intro a
      change j (y.val.val K (f a)) = _
      rw [← mapH_val f he]
      exact j.commutes _
    · intro b
      exact (hn (y.val.val K b)).trans (norm_val ..)
  choose g hg using h
  exact @Set.toFinite _ _ (Finite.of_injective g (fun y z he =>
    Subtype.ext (Berk.ext (fun b => by rw [← hg, ← hg, he]))))

end OAI.AlgebraicGeometry.Langlands.Berk
