module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Frame
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.ApertureMass
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Rigid
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width

/-!
# Sharing geometry with small mass outside the aperture

As in (a:chosenprofile), two anchors cut out the aperture and their
reflections about the axis site, together with that site itself, give
the three shares. We get the small mass by dominated convergence,
choosing anchors sufficiently far out (there is no size requirement
on the sites).
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory Filter
open scoped RealInnerProductSpace Classical Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame

variable (L : ℝ) (x : Plane)

private def a : Plane := L • !₂[2, -1]
private def b : Plane := L • !₂[-3, 1]

private def tip : Fin 3 → Plane :=
  ![axis, (2 : ℝ) • axis - a L, (2 : ℝ) • axis - b L]

private def frame : ReadFrame where
  anchors := {a L, b L}
  shares i := {tip L i}

private lemma dot_a : ⟪a L, x⟫ = L * (2 * x 0 - x 1) := by
  rw [a, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg]

private lemma dot_b : ⟪b L, x⟫ = L * (x 1 - 3 * x 0) := by
  rw [b, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg, add_comm]

private lemma profile :
    (frame L).F x = min (max (x 0) 0)
      (min (max (2 * x 0 - ⟪a L, x⟫) 0) (max (2 * x 0 - ⟪b L, x⟫) 0)) := by
  apply eq_of_forall_le_iff
  intro t
  simp [F, Profile.le_mask_apply, Profile.span, Cell.profile_apply, frame, tip,
    Fin.forall_fin_succ, inner_sub_left, real_inner_smul_left]

private lemma profile_le : (frame L).F x ≤ max (x 0) 0 := by
  rw [profile]
  exact min_le_left ..

private lemma profile_pos :
    0 < (frame L).F x ↔ 0 < x 0 ∧ ⟪a L, x⟫ < 2 * x 0 ∧ ⟪b L, x⟫ < 2 * x 0 := by
  simp [profile]

variable {L x}

/-- If both anchor pairings are below twice the horizontal coordinate,
we're in the wider sector. -/
private lemma in_plus (hL : 20 ≤ L) (hx : 0 < x 0)
    (ha : ⟪a L, x⟫ < 2 * x 0) (hb : ⟪b L, x⟫ < 2 * x 0) :
    x ∈ aperturePlus := by
  rw [dot_a] at ha
  rw [dot_b] at hb
  have h : 0 < L := by linarith
  have hLx := mul_le_mul_of_nonneg_right hL hx.le
  refine ⟨hx, (mul_le_mul_iff_right₀ h).mp ?_, (mul_le_mul_iff_right₀ h).mp ?_⟩ <;>
    linarith

/-- In the narrower sector, the anchors don't pay and the profile reaches full value. -/
private lemma in_aperture (hL : 20 ≤ L) (h : x ∈ aperture) :
    (frame L).cell.support x ≤ 0 ∧ (frame L).F x = x 0 := by
  have hL' : 0 ≤ L := by linarith
  have ha : ⟪a L, x⟫ ≤ 0 := by
    rw [dot_a]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.1)
  have hb : ⟪b L, x⟫ ≤ 0 := by
    rw [dot_b]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.2)
  constructor
  · simp [cell, frame, ha, hb]
  · rw [profile, max_eq_left h.1.le]
    refine min_eq_left (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith [h.1]

private lemma frame_profile (hL : 20 ≤ L) : ApertureProfile (frame L).F where
  le := profile_le L
  eqOn h := (in_aperture hL h).2
  outside {x} h := by
    apply le_antisymm _ ((frame L).F.apply_nonneg x)
    by_contra! hp
    obtain ⟨hx, ha, hb⟩ := (profile_pos ..).mp hp
    exact h (in_plus hL hx ha hb)

private lemma eventual_profile (x : Plane) :
    ∀ᶠ L in atTop, (frame L).F x = aperture.indicator (fun x => x 0) x := by
  have h (c : ℝ) : ∀ᶠ L in atTop, L * c < 2 * x 0 → c ≤ 0 := by
    rcases le_or_gt c 0 with hc | hc
    · exact .of_forall (fun _ _ => hc)
    · filter_upwards [eventually_ge_atTop (2 * x 0 / c)] with L hL h
      exact (h.not_ge ((div_le_iff₀ hc).mp hL)).elim
  filter_upwards [eventually_ge_atTop (20 : ℝ), h (2 * x 0 - x 1), h (x 1 - 3 * x 0)]
    with L hL hlo hhi
  by_cases hx : x ∈ aperture
  · rw [Set.indicator_of_mem hx]
    exact (frame_profile hL).eqOn hx
  rw [Set.indicator_of_notMem hx]
  apply le_antisymm _ ((frame L).F.apply_nonneg x)
  by_contra! hp
  rw [profile_pos, dot_a, dot_b] at hp
  exact hx ⟨hp.1, sub_nonpos.mp (hlo hp.2.1), sub_nonpos.mp (hhi hp.2.2)⟩

private lemma tendsto_mass :
    Tendsto (fun L => ∫ x, (frame L).F x ∂angular) atTop (𝓝 apertureMass) := by
  rw [apertureMass, ← integral_indicator measurableSet_aperture]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Plane => max (x 0) 0)
  · exact .of_forall (fun L => (frame L).F.continuous.aestronglyMeasurable)
  · refine .of_forall (fun L => .of_forall (fun x => ?_))
    rw [Real.norm_of_nonneg ((frame L).F.apply_nonneg x)]
    exact profile_le ..
  · exact Continuous.integrable_angular (by fun_prop)
  · exact .of_forall (fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (eventual_profile x)))

/-- If neither anchor pays at a target momentum, the momentum must
be finite. Indeed the anchors have opposite vertical components. -/
private lemma no_escape {P : Momentum} (hL : 20 ≤ L) (hs : P.s = 1)
    (ha : P.coord (a L) ≤ ((3 / 4 : ℝ) : EReal))
    (hb : P.coord (b L) ≤ ((3 / 4 : ℝ) : EReal)) :
    P ∈ Set.range Momentum.of := by
  -- Rigid approximants satisfy the same inequalities. Thus they stay
  -- in a compact ball, whose image in momentum space is closed.
  suffices P ∈ Momentum.of '' Metric.closedBall 0 5 from Set.image_subset_range _ _ this
  apply ((isCompact_closedBall ..).image Momentum.continuous_of).isClosed.mem_of_tendsto
    P.tendsto_rigid_of
  filter_upwards [
      (Momentum.stableObs_s.eq 1).eventually (P := P) (by rw [hs, EReal.coe_one]),
      ((Momentum.stableObs_coord _).le _).eventually ha,
      ((Momentum.stableObs_coord _).le _).eventually hb]
    with x hx ax bx
  rw [Momentum.of_s, EReal.coe_eq_coe_iff] at hx
  rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ax bx
  refine ⟨x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
  obtain ⟨_, hlo, hhi⟩ :=
    in_plus (x := x) hL (by linarith) (by linarith) (by linarith)
  have : 0 ≤ x 1 := by linarith
  have : x 1 ≤ 4 := by linarith
  nlinarith [plane_norm_sq x]

private lemma frame_good (hL : 20 ≤ L) : (frame L).Good where
  aperture_profile := frame_profile hL
  width := by
    rw [add_comm, ← le_sub_iff_add_le, Cell.width_sup_seg_sub, div_eq_inv_mul]
    apply mul_apertureMass_le
    · exact Continuous.integrable_angular (by fun_prop)
    · exact fun _ => le_max_right ..
    · intro x hx
      apply le_max_of_le_left
      rw [finalSite, real_inner_smul_left, axis_inner, one_div]
      exact (le_sub_self_iff _).mpr (in_aperture hL hx).1
  integral := by
    let g := Profile.span (frame L).anchors
    let f := (frame L).F ⊔ g
    have hf := f.continuous.integrable_angular
    have hg := g.continuous.integrable_angular
    change apertureMass ≤ f.mass - g.mass
    rw [Profile.mass, Profile.mass, ← integral_sub hf hg, ← one_mul apertureMass]
    refine mul_apertureMass_le _ (hf.sub hg) (fun _ => sub_nonneg.mpr (le_max_right ..)) ?_
    intro x hx
    rw [one_mul]
    obtain ⟨h, he⟩ := in_aperture hL hx
    have : g x ≤ 0 := h
    exact (he.ge.trans (le_max_left _ (g x))).trans ((le_sub_self_iff _).mpr this)
  placement P hs := by
    refine or_iff_not_imp_left.mpr ?_
    intro h
    push Not at h
    have ha := h (a L) (by simp [frame])
    have hb := h (b L) (by simp [frame])
    obtain ⟨x, rfl⟩ := no_escape hL hs ha hb
    rw [Momentum.of_s, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hs
    rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ha hb
    refine ⟨x, in_plus hL (by linarith) (by linarith) (by linarith), rfl, hs, ?_⟩
    intro i
    refine ⟨tip L i, Finset.mem_singleton_self _, ?_⟩
    rw [Momentum.of_coord, EReal.coe_lt_coe_iff]
    fin_cases i <;> simp [tip, inner_sub_left, real_inner_smul_left] <;> linarith

/-- Sharing geometry with profile mass close to that on the aperture. -/
public theorem exists_good {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ReadFrame, r.Good ∧ r.F.mass ≤ apertureMass + ε := by
  obtain ⟨L, hL, h⟩ := ((eventually_ge_atTop 20).and
    (tendsto_mass.eventually (ge_mem_nhds (lt_add_of_pos_right apertureMass hε)))).exists
  exact ⟨frame L, frame_good hL, h⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
