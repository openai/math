module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Axes

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

namespace Plan

variable {A : Arena κ} [A.Valid] {m : ℕ} (p : Plan A m)

def flag (i) := A.G p.h (p.axis i)

def row (i) := A.g p.h (p.axis i)

def axisD (i) := A.d p.h (p.flag i) p.K

def axisGram (i j) := ⟪p.row i,p.row j⟫ - A.b p.h (p.axis i) (p.axis j)

theorem axisD_le (i) : p.axisD i ≤ p.slope * ‖p.flag i‖ :=
  A.d_slope _ p.good_K _

theorem axis_bonus (i) : A.b p.h (p.axis i) (p.axis i) ≤ ‖p.flag i‖ ^ 2 :=
  (bonus _ (p.good_axis _) (p.good_axis _)).trans_eq (A.d_G _ (p.good_axis _))

theorem row_le (i) : ‖p.row i‖ ≤ ‖p.flag i‖ :=
  A.norm_g _ (p.good_axis _)


theorem slack_le (i) (B : A.T →ₗ[ℝ] A.T →ₗ[ℝ] ℝ)
    (hb : ∀ j k, B (p.axis j) (p.axis k) ≤ A.b p.h (p.axis j) (p.axis k)) :
    ‖p.flag i‖ ^ 2 - B (p.axis i) (p.axis i) ≤ p.axisD i - B (p.axis i) p.K := by
  unfold axisD flag
  rw [← p.sum_axis, map_sum, map_sum, ← Finset.sum_sub_distrib, ← A.d_G _ (p.good_axis _)]
  apply Finset.single_le_sum (f := fun j =>
    A.d p.h (p.flag i) (p.axis j) - B (p.axis i) (p.axis j)) _ (Finset.mem_univ i)
  exact fun _ _ => sub_nonneg.mpr ((hb ..).trans (bonus _ (p.good_axis _) (p.good_axis _)))

omit [A.Valid] in
theorem row_sum (B : A.T →ₗ[ℝ] A.T →ₗ[ℝ] ℝ) :
    ∑ i, B (p.axis i) p.K = B p.K p.K := by
  rw [← LinearMap.sum_apply, ← map_sum, p.sum_axis]

theorem b_row_le (i) : A.b p.h (p.axis i) p.K ≤ p.axisD i :=
  bonus _ (p.good_axis _) p.good_K

theorem flag_le (i) :
    ‖p.flag i‖ ^ 2 ≤
      (∑ j, (p.slope ^ 2 + 2 * A.e (p.axis j) (p.axis j))) - 2 * A.e p.K p.K := by
  apply (Finset.single_le_sum (f := fun j => ‖p.flag j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
  rw [← p.row_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => by
    linarith only [p.slack_le j _ p.e_axis, p.axisD_le j,
      sq_nonneg (p.slope - ‖p.flag j‖)]

theorem axisGram_ge (i j) :
    -p.axisGram i j ≤ p.R.off (p.flag i) * ‖p.flag j‖ := by
  rw [axisGram, neg_sub]
  have proj k : p.R.proj (p.flag k) = p.row k := A.proj_G _ (p.good_axis _)
  rw [← proj j, ← dot_embed, ← proj i]
  refine (sub_le_sub ?_ le_rfl).trans (diff ..)
  rw [Room.symm]
  exact (bonus _ (p.good_axis _) (p.good_axis _)).trans (A.d_le _ (p.good_axis _) _)

omit [A.Valid] in
theorem axisGram_sum :
    ∑ ij : Axis × Axis, p.axisGram ij.1 ij.2 = ‖A.g p.h p.K‖ ^ 2 - A.b p.h p.K p.K := by
  unfold axisGram row
  rw [Finset.sum_sub_distrib, p.axis_pair, Fintype.sum_prod_type]
  simp only [← inner_sum, ← sum_inner, ← map_sum, p.sum_axis, real_inner_self_eq_norm_sq]

end Plan

/-- Asymptotic equality on each entry from equality of sums. -/
theorem Line.parts {ι : Type*} [Fintype ι] (u : Line) (f g : ℕ → ι → ℝ)
    (h : ∀ i, u.g (fun n => f n i) ≤ᵢ u.g (fun n => g n i))
    (hs : u.g (fun n => ∑ i, g n i) ≤ᵢ u.g (fun n => ∑ i, f n i))
    (i : ι) :
    u.g (fun n => f n i) ≈ᵢ u.g (fun n => g n i) := by
  classical
  rw [g_sum, g_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
  trop only [hs, h i, sum_ale (s := Finset.univ.erase i) (fun j _ => h j)]

variable {A : ℕ → Arena κ} [∀ n, (A n).Valid] {u : Line}
  {m : ℕ → ℕ} {p : Plans A m}

/-- Centralized also on pure traces. -/
structure Ready (u : Line) (p : Plans A m) : Prop extends Central u p where
  off (i : Axis) : u.g (fun n => (p n).R.off ((p n).flag i)) ≺ 1

namespace Central

variable (h : Central u p)
include h

theorem flag (i) : u.g (fun n => ‖(p n).flag i‖) ≼ 1 := by
  have hh :
      u.g (fun n => ∑ j,
        ((p n).slope ^ 2 + 2 * (A n).e ((p n).axis j) ((p n).axis j))) ≼ 1 := by
    rw [Line.g_sum]
    refine Line.sum_bound fun ⟨j,s⟩ _ => ?_
    gtrop u [h.slope, h.e_pure j j s]
  gtrop u [fun n => (p n).flag_le i, hh, h.e_K]

theorem row (i) : u.g (fun n => ‖(p n).row i‖) ≼ 1 :=
  u.bdd_of_le (fun _ => norm_nonneg _) (fun n => (p n).row_le i) (h.flag i)

theorem b_row (i) :
    u.g (fun n => (A n).b (p n).h ((p n).axis i) (p n).K) ≈ᵢ u.g (fun _ => 0) := by
  apply u.parts (fun n j => (A n).b (p n).h ((p n).axis j) (p n).K) (fun _ _ => 0)
  · intro j
    gtrop u [fun n => (p n).b_row_le j, fun n => (p n).axisD_le j, h.slope, h.flag j]
  · gtrop u [h.b_K] with [Finset.sum_const_zero, Plan.row_sum]

theorem axisD (i) : u.g (fun n => (p n).axisD i) ≺ 1 := by
  gtrop u [fun n => (p n).b_row_le i, fun n => (p n).axisD_le i, h.slope, h.flag i, h.b_row i]

theorem diag (i) :
    u.g (fun n => (A n).b (p n).h ((p n).axis i) ((p n).axis i)) ≈ᵢ
      u.g (fun n => ‖(p n).flag i‖ ^ 2) := by
  gtrop u [fun n => (p n).axis_bonus i,
    fun n => (p n).slack_le i _ (fun _ _ => le_rfl), h.axisD i, h.b_row i]

/-- Stability. -/
theorem stable {h' : ∀ n, (A n).Grade}
    (t : ∀ n, (A n).Move (p n).h (h' n)) (h2 : Central u (p.grade h'))
    (i : Axis) :
    u.g (fun n => dist ((p.grade h' n).flag i) ((t n).tr ((p n).flag i))) ≺ 1 := by
  have hb := u.parts
    (fun n (ij : Axis × Axis) => (A n).b (p n).h ((p n).axis ij.1) ((p n).axis ij.2))
    (fun n ij => (A n).b (h' n) ((p n).axis ij.1) ((p n).axis ij.2))
    (fun ij => .of_le (u.le fun n => (p n).b_axis_mono (t n) ..))
    (by gtrop u [h.b_K, h2.b_K] with [Plan.axis_pair, Plans.grade, Plan.grade]) (i,i)
  gtrop u [h.diag i, hb, h2.diag i, fun n => (t n).dist_G_sq ((p n).good_axis i)]
    with [Plans.grade, Plan.grade, Plan.flag, Plan.axis]

theorem ready : ∃ q : Plans A m, Ready u q := by
  obtain ⟨h',t,hs,hc⟩ := simul u (fun n => (p n).h) _ (fun n => (p n).good_K)
    (fun i n => (p n).flag i) h.flag
    (fun i => show 0 ≤ᵢ u.g (fun n => (p n).axisD i) by gtrop u [h.axisD i]) h.slope
  have h2 := h.grade t hs
  refine ⟨_, h2, fun i => u.small (fun _ => off_nn _) ?_⟩
  gtrop u [h.stable t h2 i, hc i,
    fun n => off_tri ((p.grade h' n).flag i) ((t n).tr ((p n).flag i))]
    with [Plan.R, Plans.grade, Plan.grade]

end Central

namespace Ready

variable (h : Ready u p)
include h

/-- Trace rigidity. -/
theorem axisGram (i j) : u.g (fun n => (p n).axisGram i j) ≈ᵢ u.g (fun _ => 0) := by
  apply AlmostEq.symm
  refine u.parts (fun _ _ => 0)
    (fun n (ij : Axis × Axis) => (p n).axisGram ij.1 ij.2) ?_ ?_ (i,j)
  · rintro ⟨a,b⟩
    gtrop u [fun n => (p n).axisGram_ge a b, h.off a, h.flag b]
  · gtrop u [h.b_K, h.slope,
      fun n => (A n).norm_g (p n).h ((p n).good_K),
      fun n => norm_nonneg ((A n).g (p n).h (p n).K)]
      with [Finset.sum_const_zero, Plan.axisGram_sum, Plan.slope]

end Ready
end OAI.NumberTheory.BSD.RADCOM.Frames
