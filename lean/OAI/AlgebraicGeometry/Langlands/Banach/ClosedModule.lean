module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Closedness in Noetherian Banach modules

The preimage of a dense submodule in a finite presentation is dense
by the open mapping theorem. A dense submodule of a finite free module
contains the rows of a matrix close to identity.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Banach

variable {A : Type*} [NormedCommRing A] [CompleteSpace A]

open Matrix in
private lemma eq_top_free {n : Type*} [Fintype n] (s : Submodule A (n → A))
    (hd : Dense (s : Set (n → A))) : s = ⊤ := by
  classical
  have ho : IsOpen {M : Matrix n n A | IsUnit M.det} :=
    Units.isOpen.preimage continuous_id.matrix_det
  have hd' : Dense {M : Matrix n n A | ∀ i ∈ Set.univ, M i ∈ s} :=
    dense_pi _ (fun _ _ => hd)
  obtain ⟨M, (hu : IsUnit M.det), hM⟩ := hd'.inter_open_nonempty _ ho
    ⟨1, by simp⟩
  refine top_unique fun x _ => ?_
  have : (x ᵥ* M⁻¹) ᵥ* M ∈ s := by
    rw [vecMul_eq_sum]
    exact Submodule.sum_mem _ (fun i _ => s.smul_mem _ (hM i (Set.mem_univ _)))
  rwa [vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one] at this

variable (K : Type*) [NontriviallyNormedField K] [NormedAlgebra K A]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace K M]
  [Module A M] [IsScalarTower K A M] [ContinuousSMul A M]


open Topology

include K

lemma isModuleTopology [CompleteSpace M] [Module.Finite A M] :
    IsModuleTopology A M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  have ho : IsOpenMap f :=
    (ContinuousLinearMap.isOpenMap
      ⟨f.restrictScalars K, f.continuous_on_pi⟩ hf)
  have hq := ho.isQuotientMap f.continuous_on_pi hf
  refine IsModuleTopology.of_continuous_id
    ((@IsQuotientMap.continuous_iff _ _ _ _ _ _ _ (moduleTopology A M) hq).mpr ?_)
  let := moduleTopology A M
  have := IsModuleTopology.toContinuousAdd (R := A) (A := M)
  exact f.continuous_on_pi

private lemma eq_top [CompleteSpace M] [Module.Finite A M]
    (s : Submodule A M) (hd : Dense (s : Set M)) : s = ⊤ := by
  have := isModuleTopology (A := A) (M := M) K
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  have ht : s.comap f = ⊤ :=
    eq_top_free _ (hd.preimage (IsModuleTopology.isOpenMap_of_surjective hf))
  refine top_unique fun y _ => ?_
  obtain ⟨x,rfl⟩ := hf y
  show x ∈ s.comap f
  simp [ht]

lemma isClosed_submodule [CompleteSpace M] [IsNoetherian A M] (s : Submodule A M) :
    IsClosed (s : Set M) := by
  let t := s.topologicalClosure
  have : CompleteSpace t := IsClosed.completeSpace_coe (hs := s.isClosed_topologicalClosure)
  let u := s.comap t.subtype
  have hd : Dense (u : Set t) := by
    intro x
    rw [closure_subtype]
    change (x : M) ∈ closure _
    refine closure_mono (s := (s : Set M)) ?_ x.property
    exact fun y hy => ⟨⟨y, s.le_topologicalClosure hy⟩, hy, rfl⟩
  have hu : u = ⊤ := eq_top K u hd
  refine isClosed_of_closure_subset fun y hy => ?_
  have : (⟨y,hy⟩ : t) ∈ u := by simp [hu]
  exact this

end OAI.AlgebraicGeometry.Langlands.Banach
