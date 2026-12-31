module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Rates
import OAI.Probability.Langlands.CovarianceDiagonalization
import OAI.NumberTheory.Langlands.PairBasic

/-!
# Meter-flat quietness and zoom metric
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen

def dust (T : Screen B S) (i : T.I) := (((T.k i : ℝ)+1)^3)⁻¹

namespace Running

variable (h : T.Running)

include h

theorem dust_small : Tendsto T.dust T.U.f (𝓝 0) := by
  have top : Tendsto (fun i => (T.k i : ℝ)+1) T.U.f atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h.pat.wide)
  exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp top)

theorem slope (o) (a : T.R) (Q) :
    ∀ᶠ i in T.U.f, (((T.view o i).free _).mix 1 1).SlopeLe (T.chart i a Q) (T.dust i) := by
  filter_upwards [h.pat.slope a.stack Q 3] with i hi
  cases o
  · exact hi
  · exact (((T.E i).free _).mix_swap 1 1).symm.slopeLe hi

theorem dust_tiny (a : T.R) (Q) :
    Tendsto (fun i => T.dust i * dist (T.chart i a Q) 0) T.U.f (𝓝 0) := by
  have top : Tendsto (fun i => (T.k i : ℝ)+1) T.U.f atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h.pat.wide)
  refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (by unfold dust; positivity)
    dist_nonneg) ?_ (tendsto_inv_atTop_zero.comp top)
  filter_upwards [h.pat.size a.stack Q] with i hi
  apply (mul_le_mul_of_nonneg_left hi (by unfold dust; positivity)).trans_eq
  simp only [dust,Function.comp_apply]
  field_simp

end Running
end Screen


namespace Render

open Probability.Langlands

variable (r : Render a)

theorem metric (x y : r.V) :
    Real.sqrt (speed n) * dist (r.cov x.ofLp) (r.cov y.ofLp) = dist x y := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Cov.Point.dist_nonneg ..)) dist_nonneg).mp
  rw [mul_pow,Real.sq_sqrt (by unfold speed; positivity),
    cov,cov,Cov.dist_diag_sq,Fintype.sum_prod_type]
  rw [EuclideanSpace.dist_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cards_entries,Real.dist_eq,sq_abs,speed]
  have := T.cast.n_pos
  field_simp
  ring

variable (h : T.Running) (y : ∀ i, T.W i a)
include h

theorem flat : Assay.Flat T.U r.E (fun i => r.map i (y i)) where
  metric x z := by
    intro S hS
    rw [← Filter.eventually_mem_set,Filter.eventually_map,UFrame.eventually_prod]
    have pos : ∀ᶠ t in Assay.small.f, 0 < t := Assay.small_le self_mem_nhdsWithin
    filter_upwards [pos] with t ht
    have d := (h.pat.weighs.metric r.kit.stack (r.cov (t • x).ofLp) (r.cov (t • z).ofLp)).div_const t
    rw [r.metric,dist_smul₀,Real.norm_of_nonneg ht.le,mul_div_cancel_left₀ _ ht.ne'] at d
    exact d hS
  quiet x := ⟨T.dust,h.slope ..,h.dust_small,h.dust_tiny ..⟩

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
