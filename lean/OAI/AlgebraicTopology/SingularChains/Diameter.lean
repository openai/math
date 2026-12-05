module

public import OAI.AlgebraicTopology.SingularChains.UniversalChains
public import OAI.AlgebraicTopology.SingularChains.Support
public import Mathlib.Analysis.Normed.Module.Convex

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
# Estimates for affine simplex maps and barycentric coning
-/
namespace AlgebraicTopology.SingularChains
open Set Function Topology unitInterval Chains
noncomputable section
namespace Diameter
variable {m n k : ℕ}
abbrev CoordinateSpace (n : ℕ) := Fin (n+1) → ℝ
def barycenter (n) : DomainSimplex n := simplexSet.barycenter
lemma barycenter_coord (n) i : barycenter n i = (n+1 : ℝ)⁻¹ := by
 change (simplexSet.barycenter : DomainSimplex n).val i = _; simp [simplexSet.barycenter]
def contractToBarycenter (n) : ContractionTo (barycenter n) :=
    linearContraction (convex_simplexSet _) (barycenter n)
abbrev barycentricCone (g : SingularSimplex (DomainSimplex m) n) :=
    coneSimplex (contractToBarycenter m) g
lemma barycentricCone_apply (g : SingularSimplex (DomainSimplex m) n) s c :
    (barycentricCone g (SimplexCone.coneMap n (s, c))).val = (1-(s : ℝ)) • (g c).val + (s : ℝ) •
    (barycenter m).val := by rw [coneSimplex_apply]; rfl
lemma cone_zero (g : SingularSimplex (DomainSimplex m) n) : barycentricCone g
    (vertex 0) = barycenter m := coneSimplex_apex ..
lemma cone_succ (g : SingularSimplex (DomainSimplex m) n) (i : Fin (n+1)) : barycentricCone g
    (vertex i.succ) = g (vertex i) := by
 rw [← Fin.succAbove_zero_apply i,← face_vertex]; exact DFunLike.congr_fun (coneSimplex_face_zero (contractToBarycenter m) g) (vertex i)
variable (f : SingularSimplex (DomainSimplex m) n) (g : SingularSimplex (DomainSimplex n) k)
/-- preserve linear combinations on homogeneous hyperplane. -/
def IsAffine (f : SingularSimplex (DomainSimplex m) n) :=
    ∃ v : CoordinateSpace n →ₗ[ℝ] CoordinateSpace m, ∀ x : DomainSimplex n, (f x).val=v x.val
lemma affine_face (i : Fin (n+2)) : IsAffine (facet i) :=
    ⟨FunOnFinite.linearMap _ _ i.succAbove, fun _ => rfl⟩
lemma flat_id (n) : IsAffine (ContinuousMap.id (DomainSimplex n)) := ⟨LinearMap.id, fun _ => rfl⟩
lemma affine_comp (a : IsAffine f) (b : IsAffine g) : IsAffine (f.comp g) := by
 obtain ⟨l, a⟩ := a; obtain ⟨u, b⟩ := b; exact ⟨l.comp u, fun x => (a _).trans (congrArg l (b x))⟩
lemma linearCombination_vertices (x : DomainSimplex n) : x.val =∑ i, x i • (vertex i).val := by
 ext i; simp only [Finset.sum_apply, Pi.smul_apply]; erw [Finset.sum_eq_single i]; exact by change x i = x i • (Pi.single i (1 : ℝ) : (Fin (n+1) → ℝ)) i; simp
 · intro j _ l; change x j • (Pi.single j (1 : ℝ) : (Fin (n+1) → ℝ)) i = 0; rw [Pi.single_eq_of_ne l.symm, smul_zero]
 simp
lemma affine_combination (a : IsAffine f) (x : DomainSimplex n) : (f x).val =∑ i, x i •
    (f (vertex i)).val := by
 obtain ⟨l, w⟩ := a; simp_rw [w]; rw [linearCombination_vertices x, map_sum]; simp
lemma affine_of_vertex_formula (f : SingularSimplex (DomainSimplex m) n)
    (a : ∀ x : DomainSimplex n, (f x).val =∑ i, x i • (f (vertex i)).val) : IsAffine f := by
 refine ⟨∑ i:Fin (n+1),(LinearMap.proj i : CoordinateSpace n →ₗ[ℝ] ℝ).smulRight (f (vertex i)).val,fun x=> (a x).trans ?_⟩; simp; rfl
lemma affine_cone (h : IsAffine f) : IsAffine (barycentricCone f) := by
 apply affine_of_vertex_formula; intro x; obtain ⟨⟨s, x⟩, rfl⟩ := (SimplexCone.isQuotientMap_coneMap n).surjective x; rw [Fin.sum_univ_succ, barycentricCone_apply, cone_zero, SimplexCone.coneMap_zero_coord, affine_combination f h]; simp_rw [SimplexCone.coneMap_succ_coord, cone_succ, mul_smul]; rw [← Finset.smul_sum]; exact add_comm ..

-- `a * wedge n` diameter bound after cutting
variable (a : ℝ)
def DiameterLE (f : SingularSimplex (DomainSimplex m) n) (a : ℝ) := ∀ x y, dist (f x) (f y) ≤ a
-- distance is in sup metric induced from D.
lemma dist_le_of_vertex_bounds (w : DomainSimplex m) (u : IsAffine f)
    (b : ∀ i, dist (f (vertex i)) w ≤ a) (x : DomainSimplex n) : dist (f x) w ≤ a := by
 change (f x).val ∈ Metric.closedBall w.val a; rw [affine_combination f u]; exact (convex_closedBall ..).sum_mem (fun i _ => simplexSet.zero_le x i) (simplexSet.sum_eq_one x) (fun i _ => b i)
lemma diameterLE_of_vertices (u : IsAffine f)
    (b : ∀ i j, dist (f (vertex i)) (f (vertex j)) ≤ a) : DiameterLE f a := by
 intro x y; apply dist_le_of_vertex_bounds f a (f y)
 exact u
 intro i; rw [dist_comm]; exact dist_le_of_vertex_bounds f a (f (vertex i)) u (fun j => b j i) y

-- weighted estimate including sharp n/(n+1)
def meshRatio (n : ℕ) : ℝ := (n : ℝ)/(n+1)
lemma meshRatio_bounds (n) : 0 ≤ meshRatio n ∧ meshRatio n<1 :=
    ⟨by unfold meshRatio; positivity, by unfold meshRatio; rw [div_lt_iff₀ (by positivity)]; linarith⟩
lemma meshRatio_mono (n) : meshRatio n ≤ meshRatio
    (n+1) := by unfold meshRatio; rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
lemma dist_barycenter_vertex (u : IsAffine f) (z : DiameterLE f a) (j : Fin (n+1)) : dist
    (f (barycenter n)) (f (vertex j)) ≤ meshRatio n*a := by
 let w := barycenter n; let P (i : Fin (n+1)) := (f (vertex i)).val
 change ‖(f w).val-P j‖≤ meshRatio n*a   -- dist_eq rewrite probably
 rw [affine_combination f u]
 have h : ∑ i, w i • (P i-P j) = (∑ i, w i • P i)-P j := by simp_rw [smul_sub]; rw [Finset.sum_sub_distrib,← Finset.sum_smul, simplexSet.sum_eq_one, one_smul]
 rw [← h]
 refine (norm_sum_le ..).trans ?_; rw [Fin.sum_univ_succAbove _ j]; simp only [sub_self, smul_zero, norm_zero, zero_add]; refine (Finset.sum_le_sum (g := fun i : Fin n => (n+1 : ℝ)⁻¹ * a) ?_).trans ?_
 · intro i _; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (simplexSet.zero_le _ _), show w = (barycenter n) from rfl, barycenter_coord]; apply mul_le_mul_of_nonneg_left _ (by positivity); exact z (vertex (j.succAbove i)) (vertex j)
 simp [meshRatio, div_eq_mul_inv, mul_assoc]
lemma dist_to_barycenter_le (u : IsAffine f) (z : DiameterLE f a) (x) : dist (f x)
    (f (barycenter n)) ≤ meshRatio n*a :=
    dist_le_of_vertex_bounds f _ _ u (fun i => by rw [dist_comm]; exact dist_barycenter_vertex f a u z i) x
lemma diameterLE_cone (t : SingularSimplex (DomainSimplex (n+1)) n)
    (f : SingularSimplex (DomainSimplex m) (n+1)) (h : IsAffine f) (z : DiameterLE f a) (b : IsAffine t)
    (e : DiameterLE (f.comp t) (meshRatio n*a)) : DiameterLE (f.comp (barycentricCone t)) (meshRatio (n+1)*a) := by
 have w : 0 ≤ a := le_trans dist_nonneg (z (vertex 0) (vertex 0)); apply diameterLE_of_vertices _ _ (affine_comp _ _ h (affine_cone t b)); intro i j; cases i using Fin.cases with
 | zero => cases j using Fin.cases with
           | zero => rw [dist_self]; exact mul_nonneg (meshRatio_bounds _).1 w
           | succ j=> simp only [ContinuousMap.comp_apply,cone_zero,cone_succ] -- simp dist loops
                      rw [dist_comm]; exact dist_to_barycenter_le _ _ h z _
 | succ i =>
   cases j using Fin.cases with
   | zero => simp only [ContinuousMap.comp_apply, cone_succ, cone_zero]; exact dist_to_barycenter_le _ _ h z _
   | succ j => simp only [ContinuousMap.comp_apply, cone_succ]; exact (e (vertex i) (vertex j)).trans (mul_le_mul_of_nonneg_right (meshRatio_mono _) w)
end Diameter
end
end AlgebraicTopology.SingularChains

end

end OAI
