module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import OAI.AlgebraicTopology.GeneralPosition.Parametric

/-! Dimension and measure bounds for the image of points with vanishing higher derivatives. -/

namespace OAI

@[expose] public section

open Function Set Filter MeasureTheory Measure
open scoped Topology NNReal ENNReal ContDiff
noncomputable section
namespace Analysis.Sard
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "φα" => iteratedFDeriv ℝ

lemma infty_add_nat_le (i : ℕ) : (∞ : WithTop ℕ∞) + ↑i ≤ (∞ : WithTop ℕ∞) := by
 change (↑(⊤: ℕ∞) : WithTop ℕ∞) + ↑(i : ℕ∞) ≤ _; rw[←WithTop.coe_add]; exact_mod_cast (le_top)
def flatPoints (f : E → F) (n : ℕ) := {x | ∀ i, i ≤ n → φα (i+1) f x = 0}
lemma norm_iteratedFDeriv_le_of_flat {f : E→F} {x y} {Q : Set E} (q : Convex ℝ Q)
    (h : ∀ x∈Q,ContDiffAt ℝ ∞ f x) (nx : x∈Q) {N : ℕ} (K : ℝ≥0)
    (k : ∀ v ∈ Q, ‖φα N f v‖ ≤ K) (m : x ∈ flatPoints f N)
    (n i : ℕ) (v : i+n+1 = N) (ny : y ∈ Q) :
    ‖φα i f y - φα i f x‖ ≤ K * ‖y - x‖^(n+1) := by
   induction n generalizing i y with
   | zero =>
     have e := q.norm_image_sub_le_of_norm_fderiv_le
       (f := φα i f) (C := (K : ℝ)) (fun z p => ((h z p).iteratedFDeriv_right (m :=∞) (i := i) (infty_add_nat_le i)).differentiableAt (by simp))
       (fun z p => by rw [norm_fderiv_iteratedFDeriv]; rw[show i+1 = N by omega]; exact k z p)
       nx ny
     simpa using e
   | succ n ih =>
     let S := segment ℝ x y
     have a : S ⊆ Q := q.segment_subset nx ny
     have U (z) (p : z ∈ S) : ‖fderiv ℝ (φα i f) z‖ ≤ (K : ℝ)*‖y-x‖^(n+1) := by
       calc
        _ = ‖φα (i+1) f z‖ := norm_fderiv_iteratedFDeriv
        _ = ‖φα (i+1) f z-φα (i+1) f x‖ := by rw[m i (by omega), sub_zero]
        _ ≤ K * ‖z-x‖^(n+1) := ih (i+1) (by omega) (a p)
        _ ≤ _ := by gcongr; exact norm_sub_le_of_mem_segment p
     calc
      _ ≤ ((K : ℝ)*‖y-x‖^(n+1))* ‖y-x‖ := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z p => ((h z (a p)).iteratedFDeriv_right (m :=∞) (i := i) (infty_add_nat_le i)).differentiableAt (by simp)) U (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      _ = _ := by ring
lemma holderOnWith_flatPoints {f : E→F} {Q} {N : ℕ} (q : Convex ℝ Q)
    (h : ∀ x∈Q,ContDiffAt ℝ ∞ f x) (K : ℝ≥0)
    (k : ∀ v ∈ Q, ‖φα (N+1) f v‖ ≤ K) : HolderOnWith K (N+1) f (Q ∩ flatPoints f (N+1)) := by
 intro x hx y hy
 have B := norm_iteratedFDeriv_le_of_flat q h hy.1 K k hy.2 N 0 (by omega) hx.1
 have C : dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (N+1) := by
   rw [iteratedFDeriv_zero_eq_comp] at B; simpa only [Function.comp_apply, ← map_sub, dist_eq_norm, LinearIsometryEquiv.norm_map, Nat.zero_add]  using B
 have D : nndist (f x) (f y) ≤ K * nndist x y ^ (N+1) := by exact_mod_cast C
 change edist _ _ ≤ (K:ℝ≥0∞) * edist x y ^ ((↑((_ : ℝ≥0)+1):ℝ))
 simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
 rw[← Nat.cast_one (R := ℝ), ← Nat.cast_add, ENNReal.rpow_natCast, edist_nndist, edist_nndist]
 exact_mod_cast D
section chill
variable [FiniteDimensional ℝ E]
open Metric
lemma dimH_image_flatPoints_le {f : E → F} {U : Set E} (u : IsOpen U)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (n) :
    dimH (f '' (U∩flatPoints f (n+1))) ≤ (Module.finrank ℝ E:ℝ≥0∞)/(n+1) := by
 let T := U ∩ flatPoints f (n+1)
 have p : dimH T ≤ (Module.finrank ℝ E:ℝ≥0∞) := le_trans (dimH_mono (subset_univ _)) (le_of_eq <| Real.dimH_univ_eq_finrank E)
 suffices dimH (f '' T) ≤ dimH T / ((n+1:ℝ≥0):ℝ≥0∞) by
   change dimH _ ≤ _; exact le_trans this (by simp only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_natCast]; gcongr)
 refine dimH_image_le_of_locally_holder_on ?_ ?_
 · positivity
 intro x m
 have K := (h _ m.1).iteratedFDeriv_right (i := n+1) (infty_add_nat_le _)
 let k : ℝ≥0 := ‖φα (n+1) f x‖₊+1
 have V : ∀ᶠ y in 𝓝 x, ‖φα (n+1) f y‖ ≤ k := (K.continuousAt.norm.eventually (gt_mem_nhds (show ‖φα _ f x‖ < (k:ℝ) by simp[k]))).mono fun _ h => h.le
 obtain ⟨δ, w, A⟩ := Metric.mem_nhds_iff.mp (V.and (u.mem_nhds m.1))
 refine ⟨k, T ∩ ball x δ, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ w)),?_⟩
 refine (holderOnWith_flatPoints (N := n) (convex_ball x δ) (fun y i => h _ (A i).2) k (fun y i => (A i).1)).mono ?_
 exact fun y i => ⟨i.2, i.1.2⟩
variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
open Module
lemma measure_image_flatPoints {f : E → F} [Nontrivial F] {U : Set E} (u : IsOpen U)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (μ : Measure F) [IsAddHaarMeasure μ] :
    μ (f '' (U ∩ flatPoints f (finrank ℝ E+1))) = 0 := by
   refine measure_zero_of_dimH_lt (d := (finrank ℝ F : ℝ≥0)) (by simp only [NNReal.coe_natCast]; exact absolutelyContinuous_isAddHaarMeasure _ _) ((dimH_image_flatPoints_le u h _).trans_lt ?_)
   have p : (1 : ℝ≥0∞) ≤ (finrank ℝ F : ℝ≥0∞) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=F)
   simp only [ENNReal.coe_natCast]; apply lt_of_lt_of_le _ p
   rw[ENNReal.div_lt_iff (Or.inl ?_) (Or.inr ?_), one_mul]
   · exact_mod_cast (Nat.lt_add_one (finrank ℝ E))
   · positivity
   · finiteness
end chill
end Analysis.Sard

end

end

end OAI
