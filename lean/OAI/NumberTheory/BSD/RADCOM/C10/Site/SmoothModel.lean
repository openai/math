module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Tone
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Wind
public import OAI.NumberTheory.BSD.RADCOM.HMat.Euler
import OAI.NumberTheory.BSD.RADCOM.HMat.DetCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives of the model

Also their averages over diagonal noise.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

section

variable {C : Type} [Fintype C]

theorem one_le {S : HMat C} (h : S ∈ region C) : 1 ≤ S := by
  change (P C).Legal (X S) at h
  have e : S = 1 + ((X S).pull (P C).mat).push (R C) := by
    hmat [P_pull S, R_mul C, Radj_mul C]
  exact le_trans (le_add_of_nonneg_right (HMat.push_nonneg
    (HMat.pull_nonneg h.pos.nonneg _) _)) e.ge

theorem region_pd {S : HMat C} (h : S ∈ region C) : S.PosDef :=
  HMat.posDef_one.of_le (one_le h)

omit [Fintype C] in
theorem dot_axis (A : HMat C) (i : C) : ⟪A, axis i⟫ = A.diagonal i := by
  rw [axis, HMat.inner_cov, HMat.quad_unitCol]

end

def firstGoal (a : ℕ) (i : Bool) (S : Mat) : ℝ :=
  goal a S * ⟪drift a S, axis i⟫

def corr (a : ℕ) (i j : Bool) (q : Mat) : ℝ :=
  QEuler.corr ((a : ℝ)⁻¹) q (axis i) (axis j)

def secondGoal (a : ℕ) (i j : Bool) (S : Mat) : ℝ :=
  goal a S * corr a i j (drift a S)

variable {a : ℕ} {f : ℝ → Mat} {t : ℝ}

theorem derivGoal (a : ℕ) (h : f t ∈ region Bool) {Y : Mat}
    (hf : HasDerivAt f Y t) :
    HasDerivAt (fun u => goal a (f u))
      (goal a (f t) * ⟪drift a (f t), Y⟫) t := by
  have hs := (hf.add_const offset).hmat_det (add_offset_pd (region_pd h)).isUnit
  apply (hs.pow a).congr_deriv
  rw [goal, drift, real_inner_smul_left]
  cases a with
  | zero => simp
  | succ a => rw [pow_succ, Nat.succ_sub_one]; ring

private theorem derivDrift (a : ℕ) (h : f t ∈ region Bool) {Y : Mat}
    (hf : HasDerivAt f Y t) :
    HasDerivAt (fun u => drift a (f u))
      (- ((a : ℝ)⁻¹ • Y.pull (drift a (f t)).mat)) t := by
  have hs := (hf.add_const offset).hmat_inv (add_offset_pd (region_pd h)).isUnit
  apply (hs.const_smul (a : ℝ)).congr_deriv
  by_cases ha : (a : ℝ) = 0
  · simp [ha]
  rw [drift]
  hmat [inv_mul_cancel₀ ha]

theorem derivFirstGoal (a : ℕ) (h : f t ∈ region Bool) (i j : Bool)
    (hf : HasDerivAt f (axis i) t) :
    HasDerivAt (fun u => firstGoal a j (f u)) (secondGoal a i j (f t)) t := by
  apply ((derivGoal a h hf).mul
    ((derivDrift a h hf).inner ℝ (hasDerivAt_const t (axis j)))).congr_deriv
  simp only [inner_zero_right, inner_neg_left, real_inner_smul_left]
  rw [secondGoal, corr, QEuler.corr_apply, HMat.inner_eq_tr ((axis i).pull _),
    HMat.mat_pull, HMat.adj_mat]
  ring

theorem goal_lip (a : ℕ) : LocallyLipschitzOn (region Bool) (goal a) := by
  intro S hS
  have h : ContDiffAt ℝ 1 (goal a) S :=
    ((HMat.contDiffAt_det (add_offset_pd (region_pd hS)).isUnit).comp S
      (contDiffAt_id.add contDiffAt_const)).pow a
  obtain ⟨_, _, ht, hl⟩ := h.exists_lipschitzOnWith
  exact ⟨_, _, mem_nhdsWithin_of_mem_nhds ht, hl⟩

theorem drift_cont (a : ℕ) : ContinuousOn (drift a) (region Bool) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold drift
  have hv := (add_offset_pd (region_pd hx)).continuousAt_inv
  have h : ContinuousAt (fun S => (S + offset)⁻¹) x :=
    hv.tendsto.comp ((continuous_id.add (continuous_const (y := offset))).tendsto x)
  exact (continuousAt_const (y := (a : ℝ))).smul h

theorem firstGoal_cont (a : ℕ) (i : Bool) :
    ContinuousOn (firstGoal a i) (region Bool) :=
  (goal_cont _).continuousOn.mul ((drift_cont _).inner continuousOn_const)

theorem corr_cont (a : ℕ) (i j : Bool) : Continuous (corr a i j) := by
  unfold corr
  simp only [QEuler.corr_apply]
  fun_prop

theorem secondGoal_cont (a : ℕ) (i j : Bool) :
    ContinuousOn (secondGoal a i j) (region Bool) :=
  (goal_cont _).continuousOn.mul ((corr_cont ..).comp_continuousOn (drift_cont _))

theorem drift_le_proj (a : ℕ) {S} (h : base Bool ≤ S) : drift a S ≤ proj a :=
  smul_le_smul_of_nonneg_left
    ((add_offset_pd (region_pd (mem_region le_rfl))).inv_anti (add_le_add h le_rfl))
    (Nat.cast_nonneg _)

namespace Air
variable (n : Air)

/-- Unweighted tone. -/
def avg (f : Mat → ℝ) (S : Mat) :=
  ∫ ω, f (S + n.chord ω) ∂(n.Ω.power Bool).μ

theorem tone_one (f : Mat → ℝ) : n.tone f 1 = n.avg f := by
  funext
  simp [tone, avg]

theorem deriv_avg {f f' : Mat → ℝ} (hf : ContinuousOn f (region Bool))
    (hf' : ContinuousOn f' (region Bool)) {S} (hS : S ∈ region Bool) (Y : Mat)
    (hd : ∀ (g : ℝ → Mat) (t : ℝ), g t ∈ region Bool → HasDerivAt g Y t →
      HasDerivAt (fun u => f (g u)) (f' (g t)) t) :
    HasDerivAt (fun t : ℝ => n.avg f (S + t • Y)) (n.avg f' S) 0 := by
  let l (t : ℝ) := S + t • Y
  have hl : Continuous l := by unfold l; fun_prop
  have h0 : l 0 ∈ region Bool := by simpa [l]
  obtain ⟨s, hs, hs0, hsr⟩ :=
    exists_compact_subset (isOpen_region.preimage hl) (show 0 ∈ _ from h0)
  have hs' := mem_interior_iff_mem_nhds.mp hs0
  let m (t : ℝ) (ω : n.Ω.power Bool) := l t + n.chord ω
  have hm : Continuous (Function.uncurry m) :=
    (hl.comp continuous_fst).add (n.chord_cont.comp continuous_snd)
  have hr t (ht : t ∈ s) ω : m t ω ∈ region Bool := n.plus_mem (hsr ht) _
  obtain ⟨B, hb⟩ := (hs.prod isCompact_univ).exists_bound_of_continuousOn
    (hf'.comp hm.continuousOn (fun p hp => hr _ hp.1 _))
  have mc t : Continuous (m t) := continuous_const.add n.chord_cont
  have hc t (ht : t ∈ s) : Continuous (fun ω => f (m t ω)) :=
    hf.comp_continuous (mc t) (hr _ ht)
  have z := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs'
    ((eventually_mem_set.mpr hs').mono fun t ht => (hc t ht).aestronglyMeasurable)
    ((hc 0 (mem_of_mem_nhds hs')).integrable_of_hasCompactSupport (.of_compactSpace _))
    (F' := fun t ω => f' (m t ω)) (μ := (n.Ω.power Bool).μ)
    ((hf'.comp_continuous (mc 0) (hr _ (mem_of_mem_nhds hs'))).aestronglyMeasurable)
    (Eventually.of_forall (fun ω t ht => hb (t, ω) ⟨ht, trivial⟩))
    (integrable_const B)
    (Eventually.of_forall (fun ω t ht => hd (fun t => m t ω) t (hr _ ht _)
      (by simpa [m,l] using ((((hasDerivAt_id' t).smul_const Y).const_add S).add_const (n.chord ω)))))).2
  simpa [m, l, avg] using z

end Air

namespace Noise
variable (n : Noise)

theorem moment_first (a : ℕ) {S} (hS : S ∈ region Bool) (i : Bool) :
    n.toAir.tone (goal a) (n.first i) S = n.toAir.avg (firstGoal a i) S := by
  have h := n.deriv (goal_lip a) hS i
  rw [Air.tone_one] at h
  exact h.unique (n.toAir.deriv_avg (goal_cont _).continuousOn (firstGoal_cont a i) hS _
    (fun _ _ ht hg => derivGoal _ ht hg))

theorem moment_second (a : ℕ) {S} (hS : S ∈ region Bool) (i j : Bool) :
    n.toAir.tone (goal a) (n.second i j) S = n.toAir.avg (secondGoal a i j) S := by
  have h := n.deriv₂ (goal_lip a) hS i j
  have d := n.toAir.deriv_avg (firstGoal_cont a j) (secondGoal_cont a i j)
    hS (axis i) (fun _ _ ht hg => derivFirstGoal _ ht _ _ hg)
  refine h.unique (d.congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun t : ℝ => S + t • axis i) (𝓝 0) (𝓝 S) := by
    have hc : Continuous (fun t : ℝ => S + t • axis i) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (isOpen_region.eventually_mem hS)] with t ht
  exact n.moment_first _ ht _

end Noise
end OAI.NumberTheory.BSD.RADCOM.C10.Isle
