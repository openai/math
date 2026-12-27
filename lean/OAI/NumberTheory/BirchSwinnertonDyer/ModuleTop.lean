module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Topology.Algebra.Module.Compact
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Further facts on the module topology

* Finite modules over compact noetherian rings
* Criterion for continuity of families of linear maps
* Topologies on tensor products and linear maps (`open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModuleTop`).
  Designed for p-adic representations. Do **not** open the scope in
  contexts with other topologies, e.g. Mathlib's inner product structure
  on tensor products over `ℝ` or `ℂ`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module Topology

namespace IsModuleTopology
open _root_.IsModuleTopology

variable {R M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [AddCommGroup M] [Module R M] [τ : TopologicalSpace M]

variable (R M)

/-- Recognition principle e.g. for finite `ℤ_p`-modules.
For finite `ℚ_p`-modules see Mathlib's `isModuleTopologyOfFiniteDimensional`. -/
theorem of_compact [CompactSpace R] [Module.Finite R M]
    [ContinuousAdd M] [ContinuousSMul R M] [T2Space M] : IsModuleTopology R M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have h := continuous_of_linearMap f
  constructor
  rw [ModuleTopology.eq_coinduced_of_surjective hf]
  exact (h.isClosedMap.isQuotientMap h hf).eq_coinduced

include R in
theorem t2Space_of_compact [CompactSpace R] [T2Space R] [IsNoetherianRing R]
    [Module.Finite R M] [IsModuleTopology R M] : T2Space M := by
  have := _root_.IsModuleTopology.isTopologicalAddGroup R M
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed,
    (isQuotientMap_of_surjective hf).isClosed_preimage.symm]
  exact (Submodule.isCompact_of_fg (IsNoetherian.noetherian (LinearMap.ker f))).isClosed

include R in
theorem t2Space_of_free [T2Space R] [Free R M] [Module.Finite R M]
    [IsModuleTopology R M] : T2Space M := by
  let b := Free.chooseBasis R M
  have h := continuous_of_linearMap b.equivFun.toLinearMap
  have := _root_.IsModuleTopology.isTopologicalAddGroup R M
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed]
  rw [show ({0} : Set M) = b.equivFun ⁻¹' {0} by ext; simp]
  exact isClosed_singleton.preimage h

theorem le_of_pointwise [Module.Finite R M] [ContinuousAdd M]
    (h : ∀ m : M, Continuous (fun r : R => r • m)) : moduleTopology R M ≤ τ := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  rw [ModuleTopology.eq_coinduced_of_surjective hf, ← continuous_iff_coinduced_le]
  convert continuous_finsetSum Finset.univ
    (fun i _ => (h (f (Pi.basisFun R (Fin n) i))).comp (continuous_apply i)) using 1
  ext x
  simpa only [map_sum, map_smul, Pi.basisFun_repr, Function.comp_apply] using
    (congrArg f ((Pi.basisFun R (Fin n)).sum_repr x)).symm

variable {R M} {X N : Type*} [TopologicalSpace X]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- Pointwise continuity implies joint continuity for maps linear in the second
variable, on a finite module with its module topology. -/
theorem continuous_family [Module.Finite R M] [IsModuleTopology R M]
    [ContinuousAdd N] [ContinuousSMul R N]
    (f : X → M →ₗ[R] N) (h : ∀ m, Continuous (fun x => f x m)) :
    Continuous (fun a : X × M => f a.1 a.2) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  have hg' := isOpenQuotientMap_of_surjective hg
  rw [← (IsOpenQuotientMap.id.prodMap hg').continuous_comp_iff]
  change Continuous (fun a : X × (Fin n → R) => f a.1 (g a.2))
  have hs : Continuous (fun a : X × (Fin n → R) =>
      ∑ i, a.2 i • f a.1 (g (Pi.basisFun R (Fin n) i))) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul ((h _).comp continuous_fst)
  refine hs.congr (fun ⟨x, m⟩ => ?_)
  simpa only [map_sum, map_smul, Pi.basisFun_repr] using
    congrArg (fun t => f x (g t)) ((Pi.basisFun R (Fin n)).sum_repr m)

omit τ [IsTopologicalRing R] in
theorem continuous_linearMap [Free R M] [Module.Finite R M]
    [IsModuleTopology R N] [TopologicalSpace (M →ₗ[R] N)] [IsModuleTopology R (M →ₗ[R] N)]
    (f : X → M →ₗ[R] N) (h : ∀ m, Continuous (fun x => f x m)) :
    Continuous f := by
  let b := Free.chooseBasis R M
  have := _root_.IsModuleTopology.isTopologicalAddGroup R (M →ₗ[R] N)
  exact (continuous_of_linearMap (b.constr R).toLinearMap).comp
    (continuous_pi (fun i => h (b i))) |>.congr
      (fun x => (b.constr R).apply_symm_apply (f x))

end IsModuleTopology

/-- Transfer continuity down a scalar tower. -/
theorem ContinuousSMul.of_tower (R S M : Type*)
    [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace M]
    [Monoid S] [SMul R S] [SMul R M] [MulAction S M]
    [IsScalarTower R S M] [ContinuousSMul R S] [ContinuousSMul S M] :
    ContinuousSMul R M := by
  constructor
  simpa only [smul_assoc, one_smul] using
    (show Continuous (fun x : R × M => (x.1 • (1 : S)) • x.2) from
      (continuous_fst.smul continuous_const).smul continuous_snd)

namespace BSD.ModuleTop

open TensorProduct _root_.IsModuleTopology IsModuleTopology

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

section Hom
variable [TopologicalSpace R]

/-- Module topology on the linear Hom. -/
scoped instance instLinearMap : TopologicalSpace (M →ₗ[R] N) :=
  moduleTopology R _

instance : IsModuleTopology R (M →ₗ[R] N) := ⟨rfl⟩

instance : IsTopologicalAddGroup (M →ₗ[R] N) := _root_.IsModuleTopology.isTopologicalAddGroup R _

end Hom

section Tensor
variable [TopologicalSpace M] [TopologicalSpace N]

/-- Projective topology in topological additive groups. -/
scoped instance instTensor : TopologicalSpace (M ⊗[R] N) :=
  sInf {t | @IsTopologicalAddGroup _ t _ ∧
    @Continuous (M × N) _ _ t (fun x => x.1 ⊗ₜ x.2)}

instance : IsTopologicalAddGroup (M ⊗[R] N) :=
  _root_.isTopologicalAddGroup_sInf fun _ h => h.1

variable (R)

theorem continuous_tmul : Continuous (fun x : M × N => x.1 ⊗ₜ[R] x.2) :=
  continuous_iff_coinduced_le.mpr <|
    le_sInf fun _ h => continuous_iff_coinduced_le.mp h.2

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.tmul {X : Type*} [TopologicalSpace X] {f : X → M} {g : X → N}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x ⊗ₜ[R] g x) :=
  (continuous_tmul R).comp (hf.prodMk hg)

variable {R}
variable [TopologicalSpace R] [IsTopologicalRing R]
  {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [Algebra R S] [ContinuousSMul R S] [Module S M] [IsScalarTower R S M]
  [IsModuleTopology S M] [IsModuleTopology R N] [Module.Finite R N]

omit [IsTopologicalRing S] in
private theorem tensor_le : instTensor ≤ moduleTopology S (M ⊗[R] N) := by
  let := moduleTopology S (M ⊗[R] N)
  have := _root_.IsModuleTopology.isTopologicalAddGroup S (M ⊗[R] N)
  have := ContinuousSMul.of_tower R S (M ⊗[R] N)
  exact sInf_le ⟨inferInstance, continuous_family (AlgebraTensorModule.mk R S M N)
    (fun n => continuous_of_linearMap ((AlgebraTensorModule.mk R S M N).flip n))⟩

/-- Compatibility both with ordinary tensors of two finite modules (`S = R`),
and with change of scalars (`M = S`). -/
instance [Module.Finite S (M ⊗[R] N)] : IsModuleTopology S (M ⊗[R] N) := by
  constructor
  refine le_antisymm tensor_le (le_of_pointwise _ _ (fun t => ?_))
  induction t with
  | tmul m n =>
    simp_rw [smul_tmul']
    exact (continuous_id'.smul continuous_const).tmul _ continuous_const
  | add a b ha hb => simp_rw [smul_add]; exact ha.add hb

end Tensor

end BSD.ModuleTop

end OAI.NumberTheory.BirchSwinnertonDyer
