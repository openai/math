module

public import OAI.AlgebraicTopology.AugmentedComplex.ConcentratedHomology
public import OAI.AlgebraicTopology.PathDescent.Subdivision
public import OAI.AlgebraicTopology.PathDescent.Transport

namespace OAI

@[expose] public section

/-!
# Curves and augmentation
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.Paths
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension LinearMap
open PathDescent
open scoped unitInterval
universe u v w
variable {k : Type u} [CommRing k] {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}

abbrev pointChain (x : X) : ChainGroup k X 1 := basis (ContinuousMap.const _ x)
abbrev constantPathChain (x : X) : ChainGroup k X 2 := basis (ContinuousMap.const _ x)
def pathChain (γ : Curve X) : ChainGroup k X 2 :=
    basis (γ.comp (show C(Δ 2, I) from OAI.AlgebraicTopology.SimplexGeometry.simplexSetHomeomorphUnitInterval))
lemma exists_curve_of_simplex (x : Simplex X 2) : ∃ γ :
    Curve X, x = γ.comp OAI.AlgebraicTopology.SimplexGeometry.simplexSetHomeomorphUnitInterval := by
 let e : Δ 2 ≃ₜ I := OAI.AlgebraicTopology.SimplexGeometry.simplexSetHomeomorphUnitInterval; exact ⟨x.comp e.symm, ContinuousMap.ext fun y => congrArg x (e.symm_apply_apply y).symm⟩
lemma mapChains_pathChain (x : Curve X) (F : C(X, Y)) : (mapChains F (k := k)).f
    (pathChain x) = pathChain (F.comp x) := by rw [pathChain, pathChain, map_basis]; rfl
lemma constant_zeroSimplex (w : Simplex X 1) : w = ContinuousMap.const _ (w (vertex 0)) :=
    ContinuousMap.ext fun y => congrArg w (Subsingleton.elim y _)

abbrev pathSimplex (γ : Curve X) : Simplex X 2 :=
    γ.comp (show C(Δ 2, I) from OAI.AlgebraicTopology.SimplexGeometry.simplexSetHomeomorphUnitInterval)
lemma boundary_pathChain (x : Curve X) : (chain k X).d (pathChain x) = pointChain
    (x 1)-pointChain (x 0) := by
 have p : (pathSimplex x).comp (faceInclusion (0 : Fin 2)) (vertex 0) = x 1 := by simp [pathSimplex, lift_vertex, faceInclusion, vertex]
 have r : (pathSimplex x).comp (faceInclusion (1 : Fin 2)) (vertex 0) = x 0 := by simp [pathSimplex, lift_vertex, faceInclusion, vertex]
 change (chain k X).d (basis (pathSimplex x)) = _; rw [boundary_basis, Fin.sum_univ_two, constant_zeroSimplex ((pathSimplex x).comp (faceInclusion (0 : Fin 2))), p, constant_zeroSimplex ((pathSimplex x).comp (faceInclusion (1 : Fin 2))), r]; simp [pointChain, sub_eq_add_neg]

lemma boundary_constant (x : X) : (chain k X).IsBoundary (pathChain (.const I x)) := by
 refine ⟨basis (show Simplex X 3 from ContinuousMap.const _ x),?_⟩
 rw [boundary_basis, Fin.sum_univ_succ, Fin.sum_univ_two]; simp [pathChain]

local instance : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace (by simp)

lemma splitting (x : Curve X) (t : I) : (chain k X).IsBoundary
    (pathChain (part x 0 t)+pathChain (part x t 1)-pathChain x) := by
 let a := ContinuousMap.id I
 have Z : (chain k I).IsBoundary (pathChain (part a 0 t)+pathChain (part a t 1)-pathChain a) := Suspension.contractible_vanishes _ ((Cycle.iff_d_eq_zero _).2 (by
   rw [map_sub, map_add, boundary_pathChain, boundary_pathChain, boundary_pathChain]; simp))
 have W := (mapChains x).boundary Z; rw [map_sub, map_add, mapChains_pathChain, mapChains_pathChain, mapChains_pathChain] at W; exact W
lemma square (H : ParamSquare X) : (chain k X).IsBoundary
    (pathChain (row H 0)+pathChain (col H 1) -(pathChain (col H 0)+pathChain (row H 1))) := by
 let a := ContinuousMap.id (I × I)
 have Z : (chain k (I × I)).IsBoundary (pathChain (row a 0)+pathChain (col a 1)-(pathChain (col a 0)+pathChain (row a 1))) := Suspension.contractible_vanishes _ ((Cycle.iff_d_eq_zero _).2 (by
    rw [map_sub, map_add, map_add, boundary_pathChain, boundary_pathChain, boundary_pathChain, boundary_pathChain]; simp only [row_apply, col_apply]; abel))
 have W := (mapChains H).boundary Z; rw [map_sub, map_add, map_add, mapChains_pathChain, mapChains_pathChain, mapChains_pathChain, mapChains_pathChain] at W; exact W
abbrev basedPathChain (p : Path x y) : ChainGroup k X 2 := pathChain p.toContinuousMap
lemma isBoundary_sub_of_homotopic {p q : Path x y} (h : Path.Homotopic p q) :
    (chain k X).IsBoundary (basedPathChain p-basedPathChain q) := by
 obtain ⟨H⟩ := h; let K : ParamSquare X := ⟨H, H.continuous⟩; let W := square K (k := k)
 rw [show row K 0 = p.toContinuousMap from ContinuousMap.ext H.map_zero_left,
     show row K 1 = q.toContinuousMap from ContinuousMap.ext H.map_one_left,
     show col K 1 = ContinuousMap.const _ y from ContinuousMap.ext (fun t => H.target t),
     show col K 0 = ContinuousMap.const _ x from ContinuousMap.ext (fun t => H.source t)] at W
 apply (show basedPathChain p-basedPathChain q = pathChain p.toContinuousMap+pathChain (.const I y)-(pathChain (.const I x)+pathChain q.toContinuousMap)-(pathChain (.const I y) (k := k)-pathChain (.const I x)) by change pathChain _-pathChain _ = _; abel).symm ▸ W.sub ((boundary_constant y).sub (boundary_constant x))
lemma isBoundary_trans_sub (p : Path x y) (q : Path y z) : (chain k X).IsBoundary
    (basedPathChain p+basedPathChain q-basedPathChain (p.trans q)) := by
 have W := splitting (p.trans q).toContinuousMap halfI (k := k); rw [trans_left, trans_right] at W; exact W
lemma boundary_basedPathChain (p : Path x y) : (chain k X).d
    (basedPathChain p) = pointChain y-pointChain x := by simp [basedPathChain, boundary_pathChain]
-- street for all σ0.Rem augment
lemma emptySimplex (v : Simplex X 1) : (chain k X).d (basis v) = basis
    (default : Simplex X 0) := by rw [boundary_basis]; simp [Subsingleton.elim (v.comp _) (default : Simplex X 0)]
-- compatibility of selected paths with basis
variable (b : X)
variable [PathConnectedSpace X]
def chosenPath (x : X) := PathConnectedSpace.somePath b x
def pathContraction : ChainGroup k X 1 →ₗ[k] ChainGroup k X 2 :=
    linearExtension fun x => basedPathChain (chosenPath b (x (vertex 0)))
lemma pathContraction_point (x : X) : pathContraction b (pointChain x) = basedPathChain
    (chosenPath b x) (k := k) := linearExtension_basis _ _

end AlgebraicTopology.AugmentedSingular.Paths

end

end

end OAI
