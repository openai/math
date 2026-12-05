module

public import OAI.AlgebraicTopology.AugmentedSingular.BarycentricSubdivision
public import Mathlib.Analysis.Normed.Module.Convex

namespace OAI

@[expose] public section

/-!
Estimate for the decrease in diameter under barycentric subdivision.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.Subdivide
open Set Function Topology TopologicalSpace Metric AugmentedComplex FaceSystem FaceSystem.Tuple SimplexInterpolation
open scoped unitInterval Convex
universe u v
variable {k : Type u} [CommRing k]
variable {X : Type v} {n : ℕ}
variable {P Q : Set (Fin n → X)}

lemma cone_preserves_support {p : X} {R : Set (Fin (n+1) → X)} (h : ∀ x ∈ P, Fin.cons p x ∈ R) :
    carrier (A := Tuple X) (k := k) P ≤ (carrier (A := Tuple X) R).comap (cone p) :=
 maps_support _ _ _ fun x hx => by change cone p (Tuple.generator x) ∈ _; rw [cone_on]; exact basis_mem_support _ (h x hx)

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {S S' : Set E} (H : Convex ℝ S)
-- vertices controlled uniformly
abbrev SupportedOnTuples (S' : Set E) (a : Fin n → S) := ∀ i, (a i).1 ∈ S'
abbrev DiameterBound (r : ℝ) (a : Fin n → S) := ∀ i j, dist (a i) (a j) ≤ r
lemma interpolation_mem (w : Convex ℝ S') {a : Fin n → S} (h : SupportedOnTuples S' a)
    (v : Δ n) : ((ofConvex H).κ a v).val ∈ S' := by
 rw [ofConvex_apply, linearCombination_apply]; exact w.sum_mem (fun i _ => v.2.1 i) v.2.2 fun i _ => h i
lemma dist_interpolation_le {a : Fin n → S} {r : ℝ} (x : S) (h : ∀ i, dist x (a i) ≤ r)
    (v : Δ n) : dist x ((ofConvex H).κ a v) ≤ r := by
 rw [dist_comm]; exact interpolation_mem H (convex_closedBall x.1 r) (fun i => ((dist_comm _ _).le.trans (h i) : dist (a i) x ≤ r)) v
lemma diameter_interpolation {a : Fin n → S} {r : ℝ} (h : DiameterBound r a) (v w : Δ n) : dist
    ((ofConvex H).κ a v) ((ofConvex H).κ a w) ≤ r := dist_interpolation_le H _
  (fun i => (dist_comm _ _).le.trans (dist_interpolation_le H _ (h i) _)) _

lemma subdivision_supported_convex {a : Fin n → S} (w : Convex ℝ S')
    (h : SupportedOnTuples S' a) : subdivideTuples (ofConvex H) n (Tuple.generator a) ∈ carrier
    (A := Tuple S) (k := k) {a | SupportedOnTuples S' a} := by
 induction n with
 | zero => rw [subdivideTuples, LinearMap.id_apply]; exact basis_mem_support _ h
 | succ n ih =>
   rw [subdivideTuples_axis, Tuple.boundary_basis, map_sum, map_sum]; simp_rw [map_smul]
   refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
   have W : SupportedOnTuples S' (deleteCoord i a) := fun j => h (i.succAbove j)
   refine cone_preserves_support (p := barycenterImage _ a) ?_ (ih W)
   intro x hx j; refine Fin.cases ?_ (fun j => ?_) j
   · rw [Fin.cons_zero]; exact interpolation_mem H w h _
   rw [Fin.cons_succ]; exact hx j

-- contraction factor (strict for positive n, slot0 empty tuple arbitrary)
def meshRatio : ℕ → ℝ | 0 => 0 | n+1 => n / (n+1 : ℝ)
lemma meshRatio_pos (n) : 0 ≤ meshRatio n := by cases n with | zero => rw [meshRatio] | succ n => rw [meshRatio]; positivity
lemma meshRatio_lt (n) : meshRatio n<1 := by cases n with
 | zero => simp [meshRatio]
 | succ n => rw [meshRatio]; apply (div_lt_one (by positivity)).mpr; linarith
lemma meshRatio_le (n) : meshRatio n ≤ meshRatio (n+1) := by
 cases n with
 | zero => exact meshRatio_pos _
 | succ n => rw [meshRatio, meshRatio]; push_cast; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith

lemma barycenter_apply (i : Fin (n+1)) : (center).val i =
    (n+1 : ℝ)⁻¹ := by simp [center, SimplexGeometry.simplexSet.barycenter]
lemma dist_barycenter_le {a : Fin (n+1) → S} {r : ℝ} (h : DiameterBound r a) (i) : dist
    (barycenterImage (ofConvex H) a) (a i) ≤ meshRatio (n+1)*r := by
 change dist ((barycenterImage _ a).val : E) (a i).1 ≤ _
 rw [barycenterImage, ofConvex_apply, linearCombination_apply, dist_eq_norm]
 let g (j : Fin (n+1)) := center.val j • ((a j).1-(a i).1)
 have gi : g i = 0 := by simp [g]
 have gc : (a i).1 =∑ j, center.val j • (a i).1 := (by rw [← Finset.sum_smul, center.property.2, one_smul] : _ = ∑ j : Fin (n+1), center.val j • (a i).1)
 have W : ∑ j : Fin (n+1), center.val j • (a j).1-(a i).1 =∑ j : Fin (n+1), g j := by
   simp_rw [g, smul_sub, Finset.sum_sub_distrib]; rw [← gc]
 rw [W,←Finset.sum_erase_add _ g (Finset.mem_univ i), gi, add_zero]
 let c := (n+1 : ℝ)
 have e (j : Fin (n+1)) : ‖g j‖ ≤ c⁻¹ * r := by
    have d := h j i
    dsimp only [g]; rw [barycenter_apply, norm_smul, Real.norm_of_nonneg (by positivity)]; apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← dist_eq_norm]; exact d
 calc
   _ ≤ ∑ j ∈ Finset.univ.erase i, c⁻¹ * r := norm_sum_le_of_le _ fun j _ => e j
   _ = meshRatio (n+1)*r := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp [meshRatio, c, div_eq_mul_inv, mul_assoc]

lemma subdivision_diameterBound {a : Fin n → S} {r : ℝ} (v : 0 ≤ r) (h : DiameterBound r a) :
    subdivideTuples (ofConvex H) n (Tuple.generator a) ∈ carrier (A := Tuple S) (k := k)
    {a | DiameterBound (meshRatio n*r) a} := by
 induction n with
 | zero => rw [subdivideTuples, LinearMap.id_apply]; exact basis_mem_support _ (fun i => Fin.elim0 i)
 | succ n ih =>
   rw [subdivideTuples_axis, Tuple.boundary_basis, map_sum, map_sum]; simp_rw [map_smul]
   refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
   let b := barycenterImage (ofConvex H) a
   let R := meshRatio (n+1)*r
   let B := closedBall b.val R
   have W (i : Fin (n+1)) : SupportedOnTuples B (deleteCoord i a) := fun j => (dist_comm _ _).le.trans (dist_barycenter_le H h _)
   have p : DiameterBound r (deleteCoord i a) := fun j k => h (i.succAbove j) (i.succAbove k)
   have L : subdivideTuples (ofConvex H) n (Tuple.generator (deleteCoord i a)) ∈ carrier (A := Tuple S) (k := k) ({a | DiameterBound (meshRatio n*r) a} ∩ {a | SupportedOnTuples B a}) := by
     rw [masked]; exact ⟨ih p, subdivision_supported_convex H (convex_closedBall b.val R) (W i)⟩
   apply cone_preserves_support (p := b) _ L; intro x e j; refine Fin.cases ?_ (fun j => ?_) j
   · intro k; rw [Fin.cons_zero]; refine Fin.cases ?_ (fun k => ?_) k
     · rw [Fin.cons_zero, dist_self]; exact mul_nonneg (meshRatio_pos _) v
     rw [Fin.cons_succ, dist_comm]; exact e.2 k
   intro k; rw [Fin.cons_succ]; refine Fin.cases ?_ (fun k => ?_) k
   · rw [Fin.cons_zero]; exact e.2 j
   rw [Fin.cons_succ]; exact (e.1 j k).trans (mul_le_mul_of_nonneg_right (meshRatio_le _) v)
end AlgebraicTopology.AugmentedSingular.Subdivide

end

end

end OAI
