module

import OAI.MathematicalPhysics.NewtonianGravity.Frame
import OAI.MathematicalPhysics.NewtonianGravity.Poly.Endpoint
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Endpoint alternatives

Paper I §2.1 endpoint theorem, using the more general approach of Paper V.

* `PairMotion.finite`, `PairMotion.infinite`: general pair forces with inverse-power bound.
* `Pos.alternatives` etc.: specialization to maximal ends in the Newtonian problem.

Use `Poly.Endpoint` in a mass-weighted lab frame; when the norm or scaled norm tends to
infinity, so does the respective diameter since the center of mass moves uniformly. In
the Newtonian specialization, a finite limiting configuration at a finite lifetime must
be singular, since otherwise velocity would be bounded, contradicting maximality.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Filter Topology

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}

/-- The equation of motion and force bounds, needed only near the end. The diagonal
forces are included as zeros; no extra regularity or collision avoidance hypothesis
is required here (the inverse power in the bound is interpreted as zero at zero,
for `α > 0`). -/
@[expose] def PairMotion (m : Mass ι) (α : ℝ) (q : ℝ → Config ι d) (l : Filter ℝ) : Prop :=
  ∃ (v a : ℝ → Config ι d) (f : ℝ → ι → ι → V d) (C : ℝ),
    ∀ᶠ t in l, HasDerivAt q (v t) t ∧ HasDerivAt v (a t) t ∧
      (∀ i, m i • a t i = ∑ j, f t i j) ∧
      (∀ i j, f t i j = -f t j i) ∧
      ∀ i j, ‖f t i j‖ ≤ C * ‖q t i - q t j‖ ^ (-1 - α)

namespace PairMotion

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {α : ℝ} {q : ℝ → Config ι d} {l : Filter ℝ}

/-! ### The center moves uniformly -/

private lemma center_sum {a : Config ι d} {f : ι → ι → V d}
    (hf : ∀ i, m i • a i = ∑ j, f i j) (hs : ∀ i j, f i j = -f j i) :
    m.cm a = 0 := by
  rw [m.cm_apply]
  apply smul_eq_zero_of_right
  simp only [hf]
  refine (smul_eq_zero.mp ?_).resolve_left (two_ne_zero (α := ℝ))
  rw [two_smul ℝ]
  apply neg_eq_iff_add_eq_zero.mp
  refine Eq.trans ?_ Finset.sum_comm.symm
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hs j i).symm

private lemma center_affine (hq : m.PairMotion α q l)
    {p : ℝ → Prop} {s : ℝ → Set ℝ} (hl : l.HasBasis p s) (ho : ∀ i, IsOpen (s i))
    (hc : ∀ i, IsPreconnected (s i)) :
    ∃ b w, ∀ᶠ t in l, m.cm (q t) = b + t • w := by
  obtain ⟨v, a, f, C, h⟩ := hq
  obtain ⟨i, hi, hs⟩ := hl.eventually_iff.mp h
  have const {g : ℝ → V d} (hg : ∀ t ∈ s i, HasDerivAt g 0 t) : ∃ b, ∀ t ∈ s i, g t = b :=
    (ho i).exists_is_const_of_deriv_eq_zero (hc i)
      (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hg t ht).deriv)
  obtain ⟨w, hw⟩ := const (g := m.cm ∘ v) (fun _ ht =>
    (m.cm.hasFDerivAt.comp_hasDerivAt _ (hs ht).2.1).congr_deriv
      (center_sum (hs ht).2.2.1 (hs ht).2.2.2.1))
  obtain ⟨b, hb⟩ := const (g := fun t => m.cm (q t) - t • w) (fun t ht =>
    (((m.cm.hasFDerivAt.comp_hasDerivAt _ (hs ht).1).congr_deriv (hw t ht)).sub
      ((hasDerivAt_id' t).smul_const w)).congr_deriv (by rw [one_smul, sub_self]))
  exact ⟨b, w, hl.eventually_iff.mpr ⟨i, hi, fun t ht => sub_eq_iff_eq_add.mp (hb t ht)⟩⟩

/-! ### The abstract equation in a frame -/

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma symmetrize (f g : ι → ι → ℝ) (h : ∀ i j, (f i j + f j i) / 2 = g i j) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
  simp only [← h, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm, add_self_div_two]

/-- Pair acceleration decomposition, as a sum over *ordered* pairs. -/
private lemma embed_pair [FiniteDimensional ℝ E] (F : Frame m d E)
    {a : Config ι d} {f : ι → ι → V d}
    (hf : ∀ i, m i • a i = ∑ j, f i j) (hs : ∀ i j, f i j = -f j i) :
    F.embed a = ∑ i, ∑ j, (2 : ℝ)⁻¹ • (F.diff i j).adjoint (f i j) := by
  refine ext_inner_right ℝ fun x => ?_
  rw [F.inner_embed_left, m.pairing_apply]
  simp only [← real_inner_smul_left, hf, sum_inner]
  apply symmetrize
  intro i j
  rw [hs j i, inner_neg_left, real_inner_smul_left, adjoint_inner_left, F.diff_apply,
    inner_sub_right, ← sub_eq_add_neg, div_eq_inv_mul]

private lemma motion [FiniteDimensional ℝ E] (hq : m.PairMotion α q l) (F : Frame m d E) :
    Poly.IsMotion (fun ij : ι × ι => F.diff ij.1 ij.2) (fun _ => α) (fun t => F.embed (q t)) l := by
  obtain ⟨v, a, f, C, h⟩ := hq
  let P (ij : ι × ι) := (2 : ℝ)⁻¹ • (F.diff ij.1 ij.2).adjoint
  let g (t : ℝ) (ij : ι × ι) := P ij (f t ij.1 ij.2)
  obtain ⟨D, hD⟩ := (Set.finite_range fun ij => ‖P ij‖ * C).bddAbove
  refine ⟨F.embed ∘ v, g, max 1 D, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [h] with t ht
  refine ⟨F.embed.hasFDerivAt.comp_hasDerivAt _ ht.1, ?_, fun ij => ⟨?_, ?_⟩⟩
  · have he : F.embed (a t) = ∑ ij, g t ij := by
      rw [Fintype.sum_prod_type]; exact embed_pair F ht.2.2.1 ht.2.2.2.1
    rw [← he]
    exact F.embed.hasFDerivAt.comp_hasDerivAt _ ht.2.1
  · rw [F.diff_embed]
    refine ((P ij).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (ht.2.2.2.2 _ _) (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hD ⟨ij, rfl⟩).trans (le_max_right ..))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx
    unfold g P
    rw [smul_apply, inner_smul_right, adjoint_inner_right, hx, inner_zero_left, mul_zero]

/-! ### Transporting the conclusions back to positions -/

private lemma diameter_escape (F : Frame m d E)
    {l : Filter ℝ} {p : ℝ → Config ι d} {v : V d}
    (h : Tendsto (fun t => ‖F.embed (p t)‖) l atTop)
    (hc : Tendsto (fun t => m.cm (p t)) l (𝓝 v)) :
    Tendsto (fun t => diameter (p t)) l atTop := by
  have hp : Tendsto (fun t => ‖p t‖) l atTop := by
    have hE := add_pos_of_nonneg_of_pos (norm_nonneg F.embed) zero_lt_one
    refine tendsto_atTop_mono' _ ?_ (h.atTop_div_const hE)
    exact Eventually.of_forall fun _ => (div_le_iff₀' hE).mpr
      ((F.embed.le_opNorm _).trans <| mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  refine tendsto_atTop_mono' _ ?_ (hp.atTop_add hc.norm.neg)
  refine Eventually.of_forall fun t => sub_le_iff_le_add'.mpr ?_
  cases isEmpty_or_nonempty ι
  · rw [Subsingleton.elim (p t) 0, norm_zero]
    exact add_nonneg (norm_nonneg _) (diameter_nonneg _)
  · exact F.positive.norm_le_cm_add_diameter _

end

/-- Endpoint alternatives at a finite end, Paper I §2.1. The equation and bound
need only hold for all `t < T` sufficiently close to `T`. -/
theorem finite {T : ℝ} (hq : m.PairMotion α q (𝓝[<] T)) (hm : m.Pos) (hα : 0 < α) :
    Tendsto (fun t => diameter (q t)) (𝓝[<] T) atTop ∨
    (∃ x, Tendsto q (𝓝[<] T) (𝓝 x) ∧
      (fun t => q t - x) =O[𝓝[<] T] (fun t => (T - t) ^ (2 / (2 + α)))) := by
  let F := Frame.lab m d hm
  rcases (hq.motion F).finite hα (fun _ => ⟨hα, le_rfl⟩) with h | ⟨x, hx, hr⟩
  · obtain ⟨b, w, he⟩ := hq.center_affine (nhdsLT_basis T)
      (fun _ => isOpen_Ioo) (fun _ => isPreconnected_Ioo)
    have ht : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    exact .inl (diameter_escape F h (((ht.smul_const w).const_add b).congr'
      (he.mono fun _ ht => ht.symm)))
  · have he (p) : F.pos (F.embed p) = p := by
      rw [F.pos_embed, Frame.lab_centered, ite_eq_right Bool.false_ne_true]
    refine .inr ⟨F.pos x, ?_, ?_⟩
    · simpa only [Function.comp_def, he] using (F.pos.continuous.tendsto x).comp hx
    · simpa only [map_sub, he] using (F.pos.isBigO_comp _ _).trans hr

/-- Endpoint alternatives at infinity, Paper I §2.1. -/
theorem infinite (hq : m.PairMotion α q atTop) (hm : m.Pos) (hα : 0 < α) :
    Tendsto (fun t => diameter (q t) / t) atTop atTop ∨
    (∃ v, Tendsto (fun t => t⁻¹ • q t) atTop (𝓝 v) ∧
      (fun t => q t - t • v) =O[atTop] (fun t => t ^ (2 / (2 + α)))) := by
  let F := Frame.lab m d hm
  rcases (hq.motion F).infinite hα (fun _ => le_rfl) with h | ⟨v, hv, hr⟩
  · obtain ⟨b, w, he⟩ := hq.center_affine atTop_basis_Ioi
      (fun _ => isOpen_Ioi) (fun _ => isPreconnected_Ioi)
    have hc := (tendsto_inv_atTop_zero.smul_const (M := ℝ) b).add_const w
    have hp := eventually_gt_atTop (0 : ℝ)
    simp only [← map_smul] at h
    refine .inl ((diameter_escape F h (hc.congr' ?_)).congr' ?_)
    · filter_upwards [he, hp] with t ht ht'
      rw [map_smul, ht, smul_add, inv_smul_smul₀ ht'.ne']
    · filter_upwards [hp] with t ht
      rw [diameter_smul, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul]
  · have he (p) : F.pos (F.embed p) = p := by
      rw [F.pos_embed, Frame.lab_centered, ite_eq_right Bool.false_ne_true]
    refine .inr ⟨F.pos v, ?_, ?_⟩
    · simpa only [Function.comp_def, map_smul, he] using (F.pos.continuous.tendsto v).comp hv
    · simpa only [map_sub, he, map_smul] using (F.pos.isBigO_comp _ _).trans hr

end PairMotion

/-! ## Maximal ends for the Newtonian force -/

variable {s : Side} {z : Phase ι d}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {g : E} {t : ℝ}

lemma deriv_on_side (h : HasDerivAt f g (s.time t)) :
    HasDerivAt (fun u => f (s.time u)) (s.time 1 • g) t := by
  have hs : HasDerivAt s.time (s.time 1) t := by
    cases s
    · exact hasDerivAt_id _
    · exact (hasDerivAt_id t).neg
  exact h.scomp t hs

lemma deriv_on_side_again (h : HasDerivAt f g (s.time t)) :
    HasDerivAt (fun u => s.time 1 • f (s.time u)) g t := by
  have hs : s.time 1 * s.time 1 = 1 := by cases s <;> simp
  have h' := (deriv_on_side h).const_smul (s.time 1)
  rwa [smul_smul, hs, one_smul] at h'

end

namespace Pos

variable [Nontrivial ι] (hm : m.Pos)
include hm

private noncomputable def q (m : Mass ι) (s : Side) (z : Phase ι d) (t : ℝ) :=
  ((m.vf d).flow (s.time t) z).1

private lemma limiting_irregular (hz : z ∈ ordinary) (h : (m.vf d).life s z ≠ ⊤)
    {x : Config ι d} (hx : Tendsto (q m s z) ((m.vf d).endFilter s z) (𝓝 x)) :
    x ∉ regularConfig := by
  intro hr
  -- Energy bounds velocities eventually
  have hu := (m.differentiableAt_U hr).continuousAt.tendsto.comp hx
  have hk := ((hu.const_add (m.H z)).const_mul 2).sqrt.const_mul (Real.sqrt m.minMass)⁻¹
  obtain ⟨B, hB⟩ := exists_gt ((Real.sqrt m.minMass)⁻¹ * Real.sqrt (2 * (m.H z + m.U x)))
  obtain ⟨K, hK, hKi, hKs⟩ := exists_compact_subset isOpen_regularConfig hr
  have hev := (m.vf d).eventually_notMem_compact hz h
    (hK.prod (isCompact_closedBall (0 : Config ι d) B)) (fun _ h => hKs h.1)
  obtain ⟨t, ht, hq, hv⟩ := (hev.and
    ((hx.eventually (mem_interior_iff_mem_nhds.mp hKi)).and
     (hk.eventually (gt_mem_nhds hB)))).exists
  apply ht
  refine ⟨hq, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (hm.norm_le_radius _).trans
  rw [radius, ← two_mul_K, m.K_eq_H_add_U ((m.vf d).flow (s.time t) z), H_flow]
  exact le_of_lt hv

omit hm [Nontrivial ι] in
private lemma orbit_motion (hz : z ∈ ordinary) :
    m.PairMotion 1 (q m s z) ((m.vf d).endFilter s z) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun ij : ι × ι => ‖m ij.1 * m ij.2‖)).bddAbove
  refine ⟨fun t => s.time 1 • ((m.vf d).flow (s.time t) z).2, fun t => m.accel (q m s z t),
    fun t i j => (m i * m j) • grav (q m s z t j - q m s z t i), C, ?_⟩
  filter_upwards [(m.vf d).eventually_time_mem_times s hz] with t ht
  refine ⟨deriv_on_side (m.hasDerivAt_flow_fst ht.2),
    deriv_on_side_again (m.hasDerivAt_flow_snd ht.2), fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [accel_apply, Finset.smul_sum, smul_smul]
  · rw [← neg_sub, grav_neg, smul_neg, mul_comm]
  · rw [norm_smul, norm_grav, norm_sub_rev, show -1 - (1 : ℝ) = -2 by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (hC ⟨(i, j), rfl⟩) (inv_nonneg.mpr (sq_nonneg _))

omit [Nontrivial ι] in
private lemma at_infinity
    (hz : z ∈ ordinary) (hl : (m.vf d).life s z = ⊤) :
    m.Super s z ∨ (∃ v,
      Tendsto (fun t => t⁻¹ • q m s z t) atTop (𝓝 v) ∧
      (fun t => q m s z t - t • v) =O[atTop] (fun t => t ^ (2 / 3 : ℝ))) := by
  have ho := orbit_motion (m := m) (s := s) hz
  rw [VF.endFilter, hl, endFilter_top] at ho
  have h := ho.infinite hm zero_lt_one
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
  exact h.imp_left fun he => ⟨hz, hl, he⟩

omit [Nontrivial ι] in
private lemma at_finite
    (hz : z ∈ ordinary) (hl : (m.vf d).life s z ≠ ⊤) :
    m.Explosive s z ∨ (∃ x,
      Tendsto (q m s z) ((m.vf d).endFilter s z) (𝓝 x) ∧
      (fun t => q m s z t - x) =O[(m.vf d).endFilter s z]
        (fun t => (((m.vf d).life s z).toReal - t) ^ (2 / 3 : ℝ))) := by
  let T := ((m.vf d).life s z).toReal
  have he' : (m.vf d).endFilter s z = 𝓝[<] T := endFilter_of_ne_top hl
  have ho := orbit_motion (m := m) (s := s) hz
  rw [he'] at ho
  have h := ho.finite hm zero_lt_one
  rw [show (2 : ℝ) + 1 = 3 by norm_num, ← he'] at h
  exact h.imp_left fun he => ⟨hz, hl, he⟩

omit [Nontrivial ι] in
theorem normal_or_super (hz : z ∈ ordinary) (h : (m.vf d).life s z = ⊤) :
    m.Normal s z ∨ m.Super s z := by
  rcases hm.at_infinity hz h with hs | ⟨v, hv, _⟩
  · exact .inr hs
  · exact .inl ⟨hz, h, v, hv⟩

theorem collision_or_explosive (hz : z ∈ ordinary) (h : (m.vf d).life s z ≠ ⊤) :
    m.Collision s z ∨ m.Explosive s z := by
  rcases hm.at_finite hz h with he | ⟨x, hx, _⟩
  · exact .inr he
  · exact .inl ⟨hz, h, x, hm.limiting_irregular hz h hx, hx⟩

theorem alternatives (hz : z ∈ ordinary) (s : Side) :
    m.Normal s z ∨ m.Super s z ∨ m.Explosive s z ∨ m.Collision s z := by
  by_cases h : (m.vf d).life s z = ⊤
  · exact (hm.normal_or_super hz h).imp_right Or.inl
  · exact .inr (.inr (hm.collision_or_explosive hz h).symm)

omit [Nontrivial ι] in
theorem normal_rate (h : m.Normal s z) :
    ∃ v : Config ι d,
      (fun t => ((m.vf d).flow (s.time t) z).1 - t • v) =O[atTop]
        (fun t => t ^ (2 / 3 : ℝ)) := by
  obtain ⟨v, _, hr⟩ := (hm.at_infinity h.1 h.2.1).resolve_left h.not_super
  exact ⟨v, hr⟩

theorem collision_rate (h : m.Collision s z) :
    ∃ x : Config ι d, x ∉ regularConfig ∧
      (fun t => ((m.vf d).flow (s.time t) z).1 - x) =O[(m.vf d).endFilter s z]
        (fun t => (((m.vf d).life s z).toReal - t) ^ (2 / 3 : ℝ)) := by
  obtain ⟨x, hx, hr⟩ := (hm.at_finite h.1 h.2.1).resolve_left h.not_explosive
  exact ⟨x, hm.limiting_irregular h.1 h.2.1 hx, hr⟩

end Pos

end OAI.MathematicalPhysics.NewtonianGravity.Mass
