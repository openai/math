module

public import OAI.AlgebraicTopology.AugmentedSingular.PuncturedEuclidean

namespace OAI

@[expose] public section

/-!
# Inclusion for complements of bounded nonempty convex subsets of model space

Build deformation equivalence with punctured outside any point of the subset.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex Suspension
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k]

def inclusionOfSubset {V : Type v} [TopologicalSpace V] {A B : Set V} (h : A ⊆ B) : C(A, B) :=
    ⟨Set.inclusion h, continuous_inclusion ..⟩
lemma comp_inclusionOfSubset {V : Type v} [TopologicalSpace V] {A B : Set V} (h : A ⊆ B) :
    (subtypeMap B).comp (inclusionOfSubset h) = subtypeMap A := rfl

namespace LocalHomology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E} {p : E}
variable (r : ℝ) (P : p ∈ S)

def displacement (x : Punct p) := x.1-p
omit [NormedSpace ℝ E] in
lemma continuous_displacement : Continuous (fun x : Punct p => displacement x) :=
    continuous_subtype_val.sub continuous_const
omit [NormedSpace ℝ E] in
lemma norm_displacement_pos (x : Punct p) : 0<‖displacement x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr x.2)

def radialPush (a : ℝ) (x : Punct p) := p+(1+a*r/‖displacement x‖) • displacement x
lemma continuous_radialPush : Continuous (fun w : I × Punct p => radialPush r w.1 w.2) := by
  unfold radialPush; apply Continuous.add continuous_const
  exact Continuous.smul (continuous_const.add (Continuous.div (f := fun w : I × Punct p => w.1.val*r) (by fun_prop)
    ((continuous_displacement.comp continuous_snd).norm) (fun x => (norm_displacement_pos x.2).ne'))) (continuous_displacement.comp continuous_snd)

lemma dist_radialPush (E : 0 ≤ r) (t : I) (x : Punct p) : dist
    (radialPush r t x) p =‖displacement x‖+t.val*r := by
  rw [dist_eq_norm, radialPush, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg]
  · rw [add_mul, one_mul, div_mul_cancel₀ _ (norm_displacement_pos x).ne']
  exact add_nonneg zero_le_one (div_nonneg (mul_nonneg t.2.1 E) (norm_nonneg _))
lemma radial_start (x : Punct p) : radialPush r 0 x = x.val := by simp [radialPush, displacement]
lemma radial_avoids_point {r : ℝ} (h : 0 ≤ r) (t : I) (x : Punct p) :
    radialPush r t x ∈ punct p :=
    dist_pos.mp (by rw [dist_radialPush r h]; exact add_pos_of_pos_of_nonneg (norm_displacement_pos x) (mul_nonneg t.2.1 h))

variable {r} (G : 0 ≤ r) (v : S ⊆ closedBall p r) (K : Convex ℝ S)

abbrev complement_subset_puncture (P : p ∈ S) : Sᶜ ⊆ punct p :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr P)

include v G in
lemma radialPush_one_mem_compl (x : Punct p) : radialPush r 1 x ∈ Sᶜ := fun s => by
  have u : dist (radialPush r (1 : I) x) p ≤ r := v s
  rw [dist_radialPush r G] at u; simp at u; exact (norm_pos_iff.mp (norm_displacement_pos x)) u

def retreat : C(Punct p,↥(Sᶜ)) := ⟨fun x => ⟨radialPush r 1 x, radialPush_one_mem_compl G v x⟩,
 by apply Continuous.subtype_mk; exact (continuous_radialPush (p := p) r).comp (f := fun x => (1, x)) (by fun_prop)⟩

include G P K in
lemma radialPush_notMem (x : Punct p) (hx : x.val ∉ S) (t : I) : radialPush r t x ∉ S := fun p1 => by
  let a := 1+t.val*r/‖displacement x‖
  have E : (1 : ℝ) ≤ a := le_add_of_nonneg_right (div_nonneg (mul_nonneg t.2.1 G) (norm_nonneg _))
  have A := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) E
  have W : x.val = (1-a⁻¹) • p+a⁻¹ • radialPush r t x := by
    rw [show radialPush r t x = p+a • (x.val-p) from rfl, smul_add, smul_smul, inv_mul_cancel₀ A.ne', sub_smul, one_smul, one_smul]; abel
  exact hx (by rw [W]; exact K P p1 (sub_nonneg.mpr (inv_le_one_of_one_le₀ E)) (inv_pos.mpr A).le (sub_add_cancel ..))

include K in
theorem quasiIso_complement_inclusion (H : Bornology.IsBounded S) :
    (AugmentedSingular.mapChains (k := k) (inclusionOfSubset (complement_subset_puncture P))).QuasiIso := by
  obtain ⟨r, hr, W⟩ := H.subset_closedBall_lt 0 p
  apply quasiIso_of_homotopy_inverse (g := retreat hr.le W)
  · -- x already outside S: retract/inclusion mixture; build hom id → composition
    apply Homotopic.symm; refine ⟨{
      toFun := fun (w : I × (Sᶜ : Set E)) => ⟨radialPush r w.1 (inclusionOfSubset (complement_subset_puncture P) w.2), radialPush_notMem P hr.le K (inclusionOfSubset (complement_subset_puncture P) w.2) w.2.2 w.1⟩
      continuous_toFun := ?_, map_zero_left := fun x => Subtype.ext (radial_start _ _), map_one_left := fun _ => rfl }⟩
    apply Continuous.subtype_mk; exact (continuous_radialPush r).comp (f := fun (w : I × (Sᶜ : Set E)) => (w.1, inclusionOfSubset (complement_subset_puncture P) w.2)) (by fun_prop)
  apply Homotopic.symm; exact ⟨{
      toFun := fun w => ⟨radialPush r w.1 w.2, radial_avoids_point hr.le w.1 w.2⟩
      continuous_toFun := (continuous_radialPush r).subtype_mk _, map_zero_left := fun x => Subtype.ext (radial_start _ _), map_one_left := fun _ => rfl }⟩
end LocalHomology
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
