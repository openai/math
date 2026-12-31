module

public import OAI.NumberTheory.Langlands.FRep.TensorIndDefs
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! # Matrices of tensor induction; continuity -/

public section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands
open Module PiTensorProduct Topology Filter
open LinearMap (toMatrix)

variable {k G : Type} {H : Type*} [Field k] [Group G] [Group H]
variable (X : FRep k H) {f : H →* G} [f.range.FiniteIndex]

theorem dim_tind (hf : Function.Injective f) (s : CosetSection f := default) :
    (X.tind f hf s).dim = X.dim ^ f.range.index := by
  classical
  let := Fintype.ofFinite (G ⧸ f.range)
  have b : Basis (G ⧸ f.range → Fin X.dim) k (X.tind f hf s) :=
    Basis.piTensorProduct fun _ ↦ Module.finBasis k X
  rw [dim, finrank_eq_card_basis b]
  simp [Subgroup.index, Nat.card_eq_fintype_card]

theorem toMatrix_tind (hf : Function.Injective f) (s : CosetSection f)
    [Fintype (G ⧸ f.range)] [DecidableEq (G ⧸ f.range)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k X)
    (g : G) (p q : G ⧸ f.range → ι) :
    let B : Basis _ k (X.tind f hf s) := Basis.piTensorProduct fun _ ↦ b
    toMatrix B B ((X.tind f hf s).ρ g) p q =
      ∏ x, toMatrix b b (X.ρ (s.cocycle g x)) (p (g • x)) (q x) := by
  dsimp only
  rw [ρ_tind, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    LinearMap.comp_apply, map_tprod, LinearEquiv.coe_coe, reindex_tprod,
    Basis.piTensorProduct_repr_tprod_apply, ← Equiv.prod_comp (MulAction.toPerm g)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Equiv.symm_apply_apply, LinearMap.toMatrix_apply]
  rfl

variable {X} [TopologicalSpace H] [TopologicalSpace G] [SeparatelyContinuousMul G]

/- A convenient continuity criterion when dependence is via the pair
(target coset, cocycle). -/
omit [f.range.FiniteIndex] in
private lemma continuous_cyclic {Y : Type*} [TopologicalSpace Y] (hf : IsOpenEmbedding f)
    (s : CosetSection f) (x : G ⧸ f.range) (a : G ⧸ f.range → H → Y) (ha : ∀ i, Continuous (a i)) :
    Continuous (fun g ↦ a (g • x) (s.cocycle g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  let i := g • x
  let L h := s i * f h * (s x)⁻¹
  have ho : IsOpenMap L :=
    (isOpenMap_mul_right _).comp ((isOpenMap_mul_left _).comp hf.isOpenMap)
  have hg : L (s.cocycle g x) = g := by simp [L, i, s.mul_cocycle]
  have he := ho.nhds_le (s.cocycle g x)
  rw [hg] at he
  refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) he
  have eq : (fun k ↦ a (k • x) (s.cocycle k x)) ∘ L = a i := by
    funext h
    have e : L h * s x = s i * f h := inv_mul_cancel_right ..
    have ei : L h • x = i := by
      rw [← s.mk_mul_apply, e, coset_mul_apply, s.mk_apply]
    have eh : s.cocycle (L h) x = h := s.tail_eq hf.injective e.symm
    rw [Function.comp_apply, ei, eh]
  rw [eq]
  exact (ha i).tendsto _

theorem IsContinuous.tind [TopologicalSpace k] [IsTopologicalRing k]
    (h : X.IsContinuous) (hf : IsOpenEmbedding f) (s : CosetSection f := default) :
    (X.tind f hf.injective s).IsContinuous := by
  classical
  let := Fintype.ofFinite (G ⧸ f.range)
  let b := finBasis k X
  rw [isContinuous_iff_matrix (Basis.piTensorProduct fun _ ↦ b)]
  refine continuous_matrix fun p q ↦ ?_
  simp only [X.toMatrix_tind _ s b]
  refine continuous_finsetProd _ fun x _ ↦ continuous_cyclic hf s x
    (fun i g ↦ toMatrix b b (X.ρ g) (p i) (q x)) fun i ↦ ?_
  exact (h.matrix b).matrix_elem _ _

end OAI.NumberTheory.Langlands.FRep
