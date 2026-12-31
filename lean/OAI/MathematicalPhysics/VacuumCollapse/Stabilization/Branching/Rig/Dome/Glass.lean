module

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreTube
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Joint
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# From the prism to the physical tube

Working geometry for combining single pulses (Ml array hypotheses and
pair geometry; Mm and Mn physical verification; finite tube widths
as in Xh and Xj). Assume the forward chart properties (`Prism`).
Here we develop the quantitative inverse estimates in the tubes, as
well as inverse mapping with a margin at physical radial scale. We also
set up some notation about locations, labels and transfer of frames.

* A synthetic point `z` has physical image `x`. For working in the
  other direction, use `Screen` (internal predicate on physical points at
  any tube width up through 4) and `Sight` (asserts this at width 4, with
  the chart properties available). `back` is the unique inverse here.
* `age` is the rounded synthetic radius R; `thin` is d. These and other
  physical fields depending on `back` are intended for use only in
  `Screen 4`. This file makes no particular assignment to other points.
  Stability for precision-sensitive geometry (e.g., thinness, factors
  of r) can use `Sight.margin`, `lip`, `size_diff`.
* `label` is synthetic s on a chosen half, `sky` the associated direction,
  `reed` the physical label gradient times physical radius.
  These are used on `Cone` (in particular, away from the spherical
  coordinate singularity). `reed_frame` is the exact frame formula
  for the covector with positive factor `pitch`. See `ray_physical`
  for the vector counterpart (factor `pace`).
* `solo_back`, `joint_iff`: work with fields at corresponding points in
  the tubes. This is isotropic jet calculus at R or smaller.
  `Solo` is definitionally a `RoundAt` with the two size arguments
  swapped. The age-scale estimates here also serve as input to
  more specialized plots.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

/-! ## A few general helpers -/

open Set Filter Metric
open scoped Topology

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma first_exit [FiniteDimensional ℝ E] {x y : E} {u : Set E}
    (hu : IsOpen u) (hx : x ∈ u) (hy : y ∉ u) :
    ∃ z ∉ u, ‖z - x‖ ≤ ‖y - x‖ ∧ closedBall x ‖z - x‖ ⊆ closure u := by
  have hn : uᶜ.Nonempty := ⟨y, hy⟩
  obtain ⟨z, hz, e⟩ := hu.isClosed_compl.exists_infDist_eq_dist hn x
  have hp := (hu.isClosed_compl.notMem_iff_infDist_pos hn).mp
    (show x ∉ uᶜ from fun h => h hx)
  refine ⟨z, hz, ?_⟩
  rw [← dist_eq_norm, dist_comm z x, ← e, ← dist_eq_norm, dist_comm y x,
    ← closure_ball x hp.ne']
  exact ⟨infDist_le_dist_of_mem hy, closure_mono ball_infDist_compl_subset⟩

lemma mean_bound {β : Budget} {A : Hy ℝ} {x y : Hy E} {f : Hy (E → F)}
    {s : Hy (Set E)} (hs : Ev (Convex ℝ s)) (hx : Ev (x ∈ s)) (hy : Ev (y ∈ s))
    (h : ∀ z : Hy E, Ev (z ∈ s) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[β] A) :
    ‖f y - f x‖ ≲[β] A * ‖y - x‖ := by
  obtain ⟨C, hC, hp, he⟩ := β.uniform (fun z => z ∈ s) (fun z => ‖fderiv ℝ f z‖)
    (fun _ => A) (fun z hz => (h z hz).2)
  have hd : Ev (∀ z ∈ s, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  refine ⟨C, hC, hp, ?_⟩
  filter_upwards [hs, hx, hy, he, hd] with k hs hx hy he hd
  rw [abs_norm, abs_mul, abs_norm, ← mul_assoc]
  exact hs.norm_image_sub_le_of_norm_fderiv_le hd
    (fun z hz => (le_abs_self _).trans (he z hz)) hx hy

lemma ball_bound {β : Budget} {A : Hy ℝ} {x y : Hy E} {f : Hy (E → F)}
    (h : ∀ z : Hy E, Ev (‖z - x‖ ≤ ‖y - x‖) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[β] A) :
    ‖f y - f x‖ ≲[β] A * ‖y - x‖ := by
  apply mean_bound (s := closedBall x ‖y - x‖)
  · exact .of_forall (by intro; exact convex_closedBall ..)
  · exact .of_forall (mem_closedBall_self (norm_nonneg _))
  · exact .of_forall (mem_closedBall.mpr (dist_eq_norm ..).le)
  · simpa only [mem_closedBall, dist_eq_norm] using h

end

section
variable {β : Budget} {A B : Hy ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative regularity when the derivative is a regular
function of the output. For instance in differentiating an inverse. -/
lemma self_jet {f : Hy (V 4 → V 4)} {x : Hy (V 4)}
    {g : Hy (V 4 → V 4 →L[ℝ] V 4)}
    (hA : Ev (A ≠ 0))
    (hd : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (g (f y)) y))
    (hg : Solo β B A g (f x)) {s : Hy ℝ} (hs : s * B ≲[β] A) :
    Solo β (s * B) s (fun y => f y - f x) x := by
  let F : Hy (V 4 → V 4) := fun y => f (x + s • y) - f x
  have hz : Ev (F 0 = 0) := .of_forall (by intro; dsimp only [F]; rw [smul_zero, add_zero, sub_self])
  have hv : ‖F 0‖ ≲[β] s * B :=
    .of_abs_le (hz.mono fun h => by rw [h, norm_zero, abs_zero]; exact abs_nonneg _)
  have hF : Ev (∀ᶠ y in 𝓝 0, HasFDerivAt F (s • g (f (x + s • y))) y) := by
    filter_upwards [hd] with i hd
    have ht : Tendsto (fun y => x + s • y) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun y => x + s • y) := by fun_prop
      simpa only [smul_zero, add_zero] using hc.tendsto (0 : V 4)
    filter_upwards [ht.eventually hd] with y hy
    have h := (hy.comp y (((hasFDerivAt_id y).const_smul s).const_add x)).sub_const (f x)
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h
    exact h
  intro k
  change JetAt β k _ F 0
  induction k with
  | zero =>
    refine .of_order_zero ?_ hv
    filter_upwards [hF] with i hi
    exact contDiffAt_zero.mpr ⟨_, hi, fun _ hd => hd.continuousAt.continuousWithinAt⟩
  | succ k ih =>
    have h : JetAt β k 1 (fun y => A⁻¹ • F y) 0 :=
      (ih.const_smul (.refl _)).mono (by ugrow [hs])
    have hw : JetAt β k B (fun y => g (f (x + s • y))) 0 := by
      refine (h.comp_left ((hg k).congr_point ?_) ?_).congr ?_
      · exact hz.mono fun e => by rw [e, smul_zero]
      · exact .const _
      · exact hA.mono fun ha => .of_forall fun y => by
          dsimp only [F]
          rw [smul_inv_smul₀ ha, add_sub_cancel]
    exact (hw.const_smul (.refl _)).of_hasFDerivAt hv hF

lemma all_of_der {f : Hy (V 4 → E)} {x : Hy (V 4)}
    {g : Hy (V 4 → V 4 →L[ℝ] E)}
    (hg : AllJetAt β A g x) (hv : ‖f x‖ ≲[β] A)
    (hd : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (g y) y)) :
    AllJetAt β A f x :=
  fun k => ((hg k).of_hasFDerivAt hv hd).of_le (.of_forall (Nat.le_succ _))

lemma smaller {f : Hy (V 4 → E)} {c : Hy ℝ}
    (hf : AllJetAt β A f 0) (hc : c ≲[β] 1) :
    AllJetAt β (c * A) (fun y => f (c • y) - f 0) 0 := by
  apply all_of_der (g := fun y => c • fderiv ℝ f (c • y))
  · have hi : AllJetAt β 1 (fun y : V 4 => c • y) 0 :=
      (all_id₀.const_smul hc).mono (by ugrow [])
    exact (all_comp hf.fderiv hi (.of_forall (smul_zero _))).const_smul (.refl _)
  · simp only [smul_zero, sub_self, norm_zero]
    ugrow []
  · filter_upwards [all_diff hf] with i hi
    have ct : Continuous (fun y : V 4 => c • y) := by fun_prop
    have ht := ct.tendsto 0
    rw [smul_zero] at ht
    filter_upwards [ht.eventually hi] with y hy
    have e := (hy.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul c)).sub_const (f 0)
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at e
    exact e

lemma Solo.smaller {f : Hy (V 4 → E)} {x : Hy (V 4)} {s t : Hy ℝ}
    (hf : Solo β A s f x) (hs : Ev (s ≠ 0)) (ht : t ≲[β] s) :
    Solo β ((t / s) * A) t (fun y => f y - f x) x := by
  apply (Dome.smaller (c := t / s) hf (by ugrow [ht])).congr
  exact hs.mono fun h => .of_forall fun y => by
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ h, smul_zero, add_zero]

lemma solo_mono {f : Hy (V 4 → E)} {x : Hy (V 4)} {s : Hy ℝ}
    (hf : Solo β A s f x) (h : A ≲[β] B) : Solo β B s f x :=
  AllJetAt.mono hf h

lemma Solo.of_diff {f : Hy (V 4 → E)} {x : Hy (V 4)} {s : Hy ℝ}
    (hf : Solo β A s (fun y => f y - f x) x) (hx : ‖f x‖ ≲[β] A) :
    Solo β A s f x := by
  simpa only [sub_add_cancel] using AllJetAt.add hf (.const hx)
end

open Matrix
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma invert_jac {n : ℕ} {f g : V n → V n} {z : V n}
    (hf : ContDiffAt ℝ 1 f z) (hn : (jacmat f z).det ≠ 0)
    (hi : ∀ᶠ y in 𝓝 z, g (f y) = y) :
    map f (𝓝 z) = 𝓝 (f z) ∧ HasFDerivAt g (mulVecB (jacmat f z)⁻¹) (f z) := by
  have hu := isUnit_iff_ne_zero.mpr hn
  let e : V n ≃L[ℝ] V n :=
    .equivOfInverse (mulVecB (jacmat f z)) (mulVecB (jacmat f z)⁻¹)
      (fun v => by
        change (jacmat f z)⁻¹ *ᵥ (jacmat f z) *ᵥ v = v
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec])
      (fun v => by
        change (jacmat f z) *ᵥ (jacmat f z)⁻¹ *ᵥ v = v
        rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec])
  have hd : HasStrictFDerivAt f (e : V n →L[ℝ] V n) z := by
    rw [show (e : V n →L[ℝ] V n) = fderiv ℝ f z from
      ContinuousLinearMap.ext (jacmat_mulVec f z)]
    exact hf.hasStrictFDerivAt one_ne_zero
  exact ⟨hd.map_nhds_eq_of_equiv, (hd.to_local_left_inverse hi).hasFDerivAt⟩

open SmoothBranching.Cyl hiding back

section

lemma radius_tick {n : ℕ} (x : Hy (V n)) :
    Ev (‖x‖ ≤ rad x ∧ 0 ≤ rad x) ∧ rad x ≐ ‖x‖ := by
  have h : Ev (‖x‖ ≤ rad x ∧ 0 ≤ rad x ∧ rad x ≤ √n * ‖x‖) :=
    .of_forall ⟨norm_le_rad _, rad_nonneg _, rad_le _⟩
  ugrow [h]

lemma radius_diff {n : ℕ} (x y : Hy (V n)) : rad y - rad x ≲ ‖y - x‖ := by
  have h : Ev (|rad y - rad x| ≤ rad (y - x)) := .of_forall (abs_rad_sub_rad_le ..)
  ugrow [h, radius_tick (y - x)]

lemma radius_near {n : ℕ} {β : Budget} {x y : Hy (V n)}
    (h : ‖y - x‖ ≺[β] rad x) : Ev (0 < rad x ∧ 0 < rad y) ∧ rad y ≐ rad x := by
  ugrow [h, radius_tick x, radius_tick y, radius_diff x y]

lemma lat_tick (x : Hy (V 4)) : Ev (lat x * rad x = x 0) ∧ lat x ≲ 1 := by
  have h : Ev (|x 0| ≤ rad x) :=
    .of_forall ((norm_le_pi_norm _ _).trans (norm_le_rad _))
  refine ⟨.of_forall ?_, by unfold lat; ugrow [h]⟩
  intro
  by_cases hx : x = 0
  · rw [hx, rad_zero, mul_zero]; rfl
  · exact div_mul_cancel₀ _ (rad_eq_zero.not.mpr hx)

lemma lat_diff {x y : Hy (V 4)} (hx : Ev (0 < rad x)) :
    lat y - lat x ≲ ‖y - x‖ / rad x := by
  have h : Ev (|y 0 - x 0| ≤ ‖y - x‖) := .of_forall (norm_le_pi_norm (y - x) 0)
  have e : Ev ((lat y - lat x) * rad x = y 0 - x 0 - lat y * (rad y - rad x)) := by
    filter_upwards [(lat_tick x).1, (lat_tick y).1] with i e f
    rw [mul_sub, sub_mul, e, f]
    abel
  ugrow [e, hx, h, radius_diff x y, lat_tick y]

lemma log_ok {β : Budget} {x : Hy ℝ} (hx : Ev (0 < x)) (h : x ≐[β] 1) :
    Real.log x ≲[β] 1 := by
  have he : Ev (Real.log x ≤ x ∧ -Real.log x ≤ x⁻¹) := hx.mono fun hx => by
    rw [← Real.log_inv]
    exact ⟨Real.log_le_self hx.le, Real.log_le_self (inv_pos.mpr hx).le⟩
  ugrow [he, hx, h]

lemma log_diff {β : Budget} {x y : Hy ℝ} (hx : Ev (0 < x)) (hy : Ev (0 < y))
    (h : x ≐[β] y) : Real.log x - Real.log y ≲[β] 1 := by
  have g : Real.log (x / y) ≲[β] 1 :=
    log_ok (by ugrow [hx, hy]) (by ugrow [hx, hy, h])
  have e := (hx.and hy).mono fun h => Real.log_div h.1.ne' h.2.ne'
  ugrow [g, e]

end

/-! ## Physical tube -/

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Rig.Pulse

variable [Zoom] [Depth] [Bench]

/-- Presence of a point in the physical tube of width `t`. -/
def Screen : Hy (ℝ → Kit → Lift → V 4 → Prop) :=
  fun t d i x =>
    d.has i ∧ x ≠ 0 ∧ back d i x ∈ (tube d i t).region ∧
    back d i x ∈ Ω d i ∧ (chart d i).ψ (back d i x) = x

/-- Working widths inside the full tube. -/
abbrev Lit : Hy (Kit → Lift → V 4 → Prop) := Screen 2
abbrev View : Hy (Kit → Lift → V 4 → Prop) := Screen 3
abbrev Window : Hy (Kit → Lift → V 4 → Prop) := Screen (7 / 2)

/-- A point of the full physical tube with the estimates available. -/
structure Sight (d : Hy Kit) (i : Hy Lift) (x : Hy (V 4)) : Prop where
  prism : Prism d i
  screen : Ev (Screen 4 d i x)

variable {d : Hy Kit} {i : Hy Lift} {x y z : Hy (V 4)} {t u : Hy ℝ}

/-- Radius and thickness in tube coordinates, at a physical point. -/
abbrev age : Hy (Kit → Lift → V 4 → ℝ) :=
  fun d i x => R r (back d i x)
abbrev thin : Hy (Kit → Lift → V 4 → ℝ) :=
  fun d i x => Pulse.d r (back d i x)

lemma screen_full (h : Ev (Screen t d i x)) : Ev (Screen 4 d i x) :=
  h.mono fun h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2⟩

lemma back_chart (hp : Prism d i) :
    Ev (LeftInvOn (back d i) (chart d i).ψ (Ω d i)) :=
  hp.inj.mono fun h => h.leftInvOn_invFunOn

namespace Sight

lemma of_screen (hp : Prism d i) (h : Ev (Screen t d i x)) : Sight d i x :=
  ⟨hp, screen_full h⟩

lemma at_ψ (hp : Prism d i) (hi : Ev (d.has i)) (hz : Ev (z ∈ Ω d i)) :
    Sight d i ((chart d i).ψ z) := by
  refine ⟨hp, ?_⟩
  filter_upwards [hi, hz, back_chart hp, (hp.here hz).loc] with k hi hz he hl
  refine ⟨hi, hl, ?_⟩
  rw [he hz]
  exact ⟨hz, hz, rfl⟩

variable (p : Sight d i x)
include p

lemma has : Ev (d.has i) := p.screen.mono fun h => h.1

lemma ne : Ev (x ≠ 0) := p.screen.mono fun h => h.2.1

lemma rad_pos : Ev (0 < rad x) := p.ne.mono rad_pos_iff.mpr

lemma mem : Ev (back d i x ∈ Ω d i) := p.screen.mono fun h => h.2.2.1

lemma right : Ev ((chart d i).ψ (back d i x) = x) :=
  p.screen.mono fun h => h.2.2.2.2

lemma here : Prism.At d i (back d i x) :=
  p.prism.here p.mem

lemma scale : rad x ≐[mac] (d.vertex i).L * tail r (back d i x) := by
  have he := p.right.mono fun h => congrArg rad h
  ugrow [p.here.scale_rad, he]

end Sight

lemma screen_nest [Early] [Slow] [Brief]
    (ht : Ev (t ≤ u)) (hu : Ev (1 ≤ u)) (h : Ev (Screen t d i x)) :
    Ev (Screen u d i x) := by
  filter_upwards [tube_nest, ht, hu, h] with k m ht hu h
  exact ⟨h.1, h.2.1, m _ _ _ _ ht hu h.2.2.1, h.2.2.2⟩

variable [Early] [Slow] [Brief]

omit [Slow] [Brief] in
lemma ψ_reg_at (hp : Prism d i) (hz : Ev (z ∈ Ω d i)) (n : ℕ) :
    Ev (ContDiffAt ℝ n (chart d i).ψ z) := by
  have h := (hp.here hz).ψ.cd r_pos n
  filter_upwards [h] with j h
  simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := (d.vertex i).x))

lemma screen_ψ (hp : Prism d i) (hi : Ev (d.has i)) (ht : Ev (t ≤ 4))
    (hz : Ev (z ∈ (tube d i t).region)) :
    Ev (Screen t d i ((chart d i).ψ z)) := by
  have hm : Ev (z ∈ Ω d i) := by
    filter_upwards [in_Ω, ht, hz] with j h ht hz using h _ _ _ ht hz
  filter_upwards [(Sight.at_ψ hp hi hm).screen, back_chart hp, hm, hz] with j g h hm hz
  exact ⟨g.1, g.2.1, (h hm).symm ▸ hz, g.2.2.2⟩

lemma full_vertex (hp : Prism d i) (hi : Ev (d.has i)) :
    Sight d i (d.vertex i).x ∧ Ev (back d i (d.vertex i).x = 0) := by
  refine ⟨⟨hp, ?_⟩, ?_⟩
  · have hz : Ev ((0 : V 4) ∈ Ω d i) := Ω_zero.mono fun h => h _ _
    filter_upwards [hp.zero, (Sight.at_ψ hp hi hz).screen] with j he h
    rwa [he] at h
  · filter_upwards [back_chart hp, hp.zero, Ω_zero] with j h he hz
    rw [← he, h (hz d i)]

namespace Sight

variable (p : Sight d i x)
include p

lemma ticks :
    Ev (0 < rad x ∧ 0 < r ∧ r ≤ thin d i x ∧ thin d i x ≤ age d i x) ∧
    age d i x ≲[subp] 1 :=
  ⟨p.rad_pos.and (sizes r_pos _), Ω_R p.mem⟩

lemma invert :
    Ev (map (chart d i).ψ (𝓝 (back d i x)) = 𝓝 x ∧
      HasFDerivAt (back d i) (mulVecB (jacmat (chart d i).ψ (back d i x))⁻¹) x) := by
  filter_upwards [ψ_reg_at p.prism p.mem 1, p.here.jdet, p.mem, Ω_open, p.right,
    back_chart p.prism] with j hc hd hm ho he hi
  rw [Nat.cast_one] at hc
  simpa only [he] using invert_jac hc hd (((ho d i).eventually_mem hm).mono fun _ hz => hi hz)

lemma eventually_screen (ht : Ev (0 < t ∧ t ≤ 4)) (hx : Ev (Screen t d i x)) :
    Ev (∀ᶠ y in 𝓝 x, Screen t d i y) := by
  have h : Ev (∀ z ∈ (tube d i t).region, Screen t d i ((chart d i).ψ z)) :=
    ev_forall.mpr fun _ => ev_imp.mpr (screen_ψ p.prism p.has (ht.mono And.right))
  filter_upwards [p.invert, h, tube_good, ht, hx] with j he h g ht hx
  rw [← he.1, eventually_map]
  exact ((g d i _ ht.1).isOpen.eventually_mem hx.2.2.1).mono h

lemma eventually_full : Ev (∀ᶠ y in 𝓝 x, Screen 4 d i y) :=
  p.eventually_screen (.of_forall ⟨by norm_num, le_rfl⟩) p.screen

lemma eventually_right : Ev (∀ᶠ y in 𝓝 x, (chart d i).ψ (back d i y) = y) :=
  p.eventually_full.mono fun e => e.mono fun _ h => h.2.2.2.2

lemma eventually_der :
    Ev (∀ᶠ y in 𝓝 x, HasFDerivAt (back d i)
      (mulVecB (jacmat (chart d i).ψ (back d i y))⁻¹) y) := by
  have h : Ev (∀ y, Screen 4 d i y → HasFDerivAt (back d i)
      (mulVecB (jacmat (chart d i).ψ (back d i y))⁻¹) y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h =>
      (of_screen p.prism h).invert.mono And.right
  filter_upwards [h, p.eventually_full] with j h e using e.mono h

end Sight

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma Solo.minv {β : Budget} {A s : Hy ℝ} {f : Hy (V 4 → Mat 4 4)}
    (hf : Solo β A s f x) (hn : Ev ((f x).det ≠ 0)) (hi : ‖(f x)⁻¹‖ ≲[β] A⁻¹) :
    Solo β (A⁻¹) s (fun y => (f y)⁻¹) x := by
  exact jet_minv hf
    (by simpa only [smul_zero, add_zero] using hn)
    (by simpa only [smul_zero, add_zero] using hi)

namespace Sight

variable (p : Sight d i x)
include p

omit [Slow] [Brief] in
lemma jac :
    Solo subp (rad x) (age d i x)
      (jacmat (chart d i).ψ) (back d i x) :=
  solo_mono p.here.jac (by ugrow [p.scale, mac_subp])

omit [Slow] [Brief] in
lemma jinv :
    Solo subp (rad x)⁻¹ (age d i x)
      (fun z => (jacmat (chart d i).ψ z)⁻¹) (back d i x) :=
  p.jac.minv p.here.jdet (by ugrow [p.here.jinv, p.scale, mac_subp])

lemma back_diff {s : Hy ℝ} (hs : s ≲[subp] age d i x) :
    Solo subp s (s * rad x) (fun y => back d i y - back d i x) x :=
  solo_mono (self_jet
    (g := fun z => mulVecB (jacmat (chart d i).ψ z)⁻¹)
    (A := age d i x) (B := (rad x)⁻¹)
    (by ugrow [p.ticks]) p.eventually_der
    (AllJetAt.map mulVecB p.jinv) (by ugrow [hs])) (by ugrow [])

lemma solo_back :
    Solo subp (age d i x) (age d i x * rad x) (back d i) x :=
  .of_diff (p.back_diff (.refl _))
    (.of_le (.of_forall (norm_nonneg _)) ((reach r _).mono And.left))

lemma der_bound :
    Ev (DifferentiableAt ℝ (back d i) x) ∧ ‖fderiv ℝ (back d i) x‖ ≲[subp] (rad x)⁻¹ := by
  refine ⟨p.invert.mono (fun e => e.2.differentiableAt), ?_⟩
  have h : Solo subp (rad x)⁻¹ (age d i x)
      (fun z => mulVecB (jacmat (chart d i).ψ z)⁻¹) (back d i x) :=
    AllJetAt.map mulVecB p.jinv
  have e := p.invert.mono fun h => congrArg norm h.2.fderiv
  ugrow [e, h.val]

lemma ψ_diff {s : Hy ℝ} (hs : s ≲[subp] age d i x) :
    Solo subp (s * rad x) s (fun z => (chart d i).ψ z - x) (back d i x) := by
  have hf : Solo subp (rad x * age d i x) (age d i x)
      (fun z => (chart d i).ψ z - (d.vertex i).x) (back d i x) :=
    solo_mono p.here.ψ (by ugrow [p.scale, mac_subp])
  apply AllJetAt.congr (solo_mono (hf.smaller (by ugrow [p.ticks]) hs) (by ugrow []))
  exact p.right.mono fun e => .of_forall fun _ => by
    simp only [sub_sub_sub_cancel_right, e]

end Sight

/-! ## Topology of the tubes -/

lemma tube_closure :
    Ev (∀ d i t u, t < u → 1 ≤ u →
      closure (tube d i t).region ⊆ (tube d i u).region) := by
  filter_upwards [tube_margin, δ_pos] with j hm hd d i t u ht hu z hz
  let c := (u - t) * δ ^ 2 / 100
  have hp : 0 < c := by unfold c; have := sub_pos.mpr ht; positivity
  obtain ⟨w, hw, e⟩ := Metric.mem_closure_iff.mp hz (c / 2) (by positivity)
  apply hm _ _ _ _ ht.le hu _ hw
  rw [dist_eq_norm, lt_div_iff₀' (by norm_num : (0:ℝ) < 2)] at e
  exact (rad_le _).trans (le_trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg _)) e.le)

lemma tube_compact :
    Ev (∀ d i t, t ≤ 4 → IsCompact (closure (tube d i t).region)) := by
  filter_upwards [in_Ω, Ω_bound] with j h bnd d i t ht
  apply (isCompact_rad_le (13 * T)).closure_of_subset
  exact fun z hz => (rad_le_R ..).trans (bnd d i z (h _ _ _ ht hz))

omit [Slow] [Brief] in
lemma ψ_continuous (hp : Prism d i) :
    Ev (ContinuousOn (chart d i).ψ (Ω d i)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun h =>
    (ψ_reg_at hp h 0).mono fun g => g.continuousAt.continuousWithinAt

lemma screen_open (hp : Prism d i) (ht : Ev (0 < t ∧ t ≤ 4)) :
    Ev (IsOpen {x | Screen t d i x}) := by
  simp only [isOpen_iff_mem_nhds]
  exact ev_forall.mpr fun _ => ev_imp.mpr fun h =>
    (Sight.of_screen hp h).eventually_screen ht h

lemma screen_image (hp : Prism d i) (hi : Ev (d.has i)) (ht : Ev (t ≤ 4)) :
    Ev ({x | Screen t d i x} = (chart d i).ψ '' (tube d i t).region) := by
  have h : Ev (∀ z ∈ (tube d i t).region, Screen t d i ((chart d i).ψ z)) :=
    ev_forall.mpr fun _ => ev_imp.mpr (screen_ψ hp hi ht)
  exact h.mono fun h => subset_antisymm
    (fun _ hx => ⟨_, hx.2.2.1, hx.2.2.2.2⟩) (image_subset_iff.mpr h)

lemma screen_closure (hp : Prism d i) (hi : Ev (d.has i))
    (ht : Ev (t < u)) (hu : Ev (1 ≤ u ∧ u ≤ 4)) :
    Ev (closure {x | Screen t d i x} ⊆ {x | Screen u d i x}) := by
  have ht' : Ev (t ≤ 4) := by
    filter_upwards [ht, hu] with _ ht hu using ht.le.trans hu.2
  filter_upwards [screen_image hp hi ht', screen_image hp hi (hu.mono And.right),
    ht, hu, ht', tube_closure, in_Ω, tube_compact, ψ_continuous hp] with j e f ht hu ht' hs g hk hc
  rw [e, f]
  have hm := hs d i t u ht hu.1
  have h := (hk d i t ht').image_of_continuousOn (hc.mono (hm.trans (g _ _ _ hu.2)))
  exact (closure_minimal (image_mono subset_closure) h.isClosed).trans (image_mono hm)

namespace Sight

variable (p : Sight d i x)
include p

private lemma lip_ball (h : ‖y - x‖ ≺[subp] rad x)
    (hm : ∀ z : Hy (V 4), Ev (‖z - x‖ ≤ ‖y - x‖) → Ev (Screen 4 d i z)) :
    ‖back d i y - back d i x‖ ≲[subp] (rad x)⁻¹ * ‖y - x‖ := by
  apply ball_bound
  intro z hz
  have hd := (of_screen p.prism (hm z hz)).der_bound
  have h' : ‖z - x‖ ≺[subp] rad x := by ugrow [hz, h]
  exact ⟨hd.1, by ugrow [hd.2, radius_near h']⟩

/-- The tube can be widened to absorb perturbations at the
physical unit radial scale (no loss of the cone age here). -/
lemma margin {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 4)
    (hx : Ev (Screen a d i x)) (h : ‖y - x‖ ≺[subp] rad x) :
    Ev (Screen b d i y) := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have c1 := ha.trans hac.le
  have c0 := zero_lt_one.trans_le c1
  have c4 := hcb.trans_le hb
  have hc : Ev (Screen c d i x) := screen_nest (.of_forall hac.le) (.of_forall c1) hx
  refine screen_nest (.of_forall hcb.le) (.of_forall (ha.trans hab.le)) ?_
  by_contra hh
  have ho := screen_open (t := c) p.prism (.of_forall ⟨c0, c4.le⟩)
  have hc4 := screen_closure (t := c) (u := 4) p.prism p.has (.of_forall c4)
    (.of_forall ⟨by norm_num, le_rfl⟩)
  -- Towards an alleged missing point, stop at the first exit for the
  -- intermediate tube. Inside, invert with bounded differential cost
  -- (independent of the shortest age). The same holds at the stop point by
  -- using the tube of width 4; then it must still be inside.
  have ex : Ev (∃ w, ¬Screen c d i w ∧ ‖w - x‖ ≤ ‖y - x‖ ∧
      ∀ z, ‖z - x‖ ≤ ‖w - x‖ → Screen 4 d i z) := by
    filter_upwards [ho, hc4, hc, ev_not.mpr hh] with j ho hc4 hc hy
    obtain ⟨w, hw, le, hb⟩ := first_exit ho hc hy
    exact ⟨w, hw, le, fun z hz => hc4 (hb (by rwa [mem_closedBall, dist_eq_norm]))⟩
  obtain ⟨w, hw⟩ := ev_exists.mp ex
  obtain ⟨hw, hl⟩ := ev_and.mp hw
  obtain ⟨hl, hr⟩ := ev_and.mp hl
  have hw4 := hr.mono fun g => g w le_rfl
  have hs : ‖w - x‖ ≺[subp] rad x := by ugrow [hl, h]
  have hp := p.lip_ball hs fun z => ev_imp.mp (ev_forall.mp hr z)
  have hn : ‖back d i w - back d i x‖ ≺[mac] c - a := by
    have : Ev (0 < c - a) := .of_forall (sub_pos.mpr hac)
    ugrow [mac_subp, hp, hs, this]
  apply (ev_not.mp hw)
  have hm := flat_margin (.of_forall hac) (.of_forall c1)
    (hx.mono fun g => g.2.2.1) hn
  filter_upwards [hw4, hm] with j g gm using ⟨g.1, g.2.1, gm, g.2.2.2⟩

lemma lip {a : ℝ} (ha : 1 ≤ a) (ha' : a < 4)
    (hx : Ev (Screen a d i x)) (h : ‖y - x‖ ≺[subp] rad x) :
    ‖back d i y - back d i x‖ ≲[subp] ‖y - x‖ / rad x := by
  apply Budget.Bound.trans _ (show (rad x)⁻¹ * ‖y - x‖ ≲[subp] ‖y - x‖ / rad x by ugrow [])
  exact p.lip_ball h fun z hz => p.margin ha ha' le_rfl hx (by ugrow [h, hz])

end Sight

/-! ## Echo -/

section
omit [Early] [Slow] [Brief]

omit [Zoom] [Depth] [Bench] in
lemma dy_inj (k : ℤ) {x y : V 4} : dy k x = dy k y ↔ x = y :=
  (Function.LeftInverse.injective (dy_neg_dy k)).eq_iff

lemma back_echo (hp : Prism d i) :
    Ev (∀ (k : ℤ) x, back d (i.1, i.2 + k) (dy (k * period) x) = back d i x) := by
  filter_upwards [hp.echo] with j h k x
  unfold back
  rw [(h k).1]
  change Function.invFunOn _ (Ω d i) _ = _
  -- invFunOn depends only on the fiber (including the fallback case).
  let pick (p : V 4 → Prop) :=
    @dite _ (∃ a, p a) (Classical.propDecidable _)
      Classical.choose (fun _ => Classical.choice (inferInstance : Nonempty (V 4)))
  change pick (fun a => a ∈ Ω d i ∧ _ = _) = pick (fun a => a ∈ Ω d i ∧ _ = _)
  simp only [Function.comp_apply, dy_inj]

lemma screen_echo (hp : Prism d i) :
    Ev (∀ (k : ℤ) t x,
      Screen t d (i.1, i.2 + k) (dy (k * period) x) ↔ Screen t d i x) := by
  filter_upwards [hp.echo, back_echo hp] with j h e k t x
  unfold Screen
  rw [(h k).1, e, Function.comp_apply, dy_inj, Ne, dy_eq_zero]
  rfl

lemma back_bump (hp : Prism d i) :
    Ev (∀ x, back d (bump i) (dy period x) = back d i x) := by
  filter_upwards [back_echo hp] with j h x
  simpa only [one_mul, bump] using h 1 x

lemma screen_bump (hp : Prism d i) :
    Ev (∀ t x, Screen t d (bump i) (dy period x) ↔ Screen t d i x) := by
  filter_upwards [screen_echo hp] with j h t x
  simpa only [one_mul, bump] using h 1 t x

end

/-! ## Comparisons of radii and thicknesses -/

section Flat
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
variable {r : Hy ℝ} {h : Hy Half}

lemma soft_tick (r u : Hy ℝ) :
    Ev (|r| ≤ soft r u ∧ |u| ≤ soft r u ∧ soft r u ≤ |r| + |u|) :=
  .of_forall ⟨left_le_soft .., right_le_soft .., soft_le ..⟩

lemma R_tick (r : Hy ℝ) (x : Hy (V 4)) :
    Ev (|r| ≤ R r x ∧ rad x ≤ R r x ∧ R r x ≤ |r| + rad x) :=
  .of_forall ⟨r_le_R .., rad_le_R .., R_le ..⟩

lemma R_diff (r : Hy ℝ) (x y : Hy (V 4)) : R r y - R r x ≲ ‖y - x‖ := by
  have g : Ev (|R r y - R r x| ≤ rad (y - x)) := .of_forall (R_sub_le ..)
  ugrow [g, radius_tick (y - x)]

lemma d_diff (hr : Ev (0 < r)) (x y : Hy (V 4)) : Pulse.d r y - Pulse.d r x ≲ ‖y - x‖ := by
  have hd : ‖Pulse.d r y - Pulse.d r x‖ ≲[Budget.base] 1 * ‖y - x‖ := by
    apply ball_bound
    intro z _
    have h := thin_d Budget.base hr z
    have dv : ‖fderiv ℝ (Pulse.d r) z‖ ≲[Budget.base] Pulse.d r z / Pulse.d r z :=
      (h.fderiv hr).val
    exact ⟨(h.cd hr 1).mono fun g => g.differentiableAt (by simp), by ugrow [dv]⟩
  ugrow [hd]

lemma s_diff (h : Hy Half) (x y : Hy (V 4)) : s h y - s h x ≲ ‖y - x‖ := by
  have g : Ev (|s h y - s h x| ≤ 2 * rad (y - x)) := .of_forall (Beam.s_sub ..)
  ugrow [g, radius_tick (y - x)]

lemma cone_d_any (hr : Ev (0 < r)) (h : Hy Half) (x : Hy (V 4)) :
    Pulse.d r x ≲ r + |s h x| := by
  have g := hr.mono fun hr => d_le_s hr h x
  ugrow [g, soft_tick r (s h x), hr, sizes hr x]

lemma cone_if (hx : r ≺ R r x) (hs : s h x ≺ R r x) :
    Ev (OnCone h r x) := by
  have g : Ev (R r x ≤ 2 * soft r (s h x) + 2 * ρ x) := .of_forall (R_le_s ..)
  unfold OnCone
  ugrow [g, hx, hs, R_tick r x, soft_tick r (s h x)]

lemma cone_exists (hr : Ev (0 < r)) (hx : Pulse.d r x ≺ R r x) :
    ∃ h : Hy Half, Ev (OnCone h r x) := by
  rcases cone_cases r x with h | h
  · exact h
  · exfalso
    ugrow [sizes hr x, off_sizes hr h, hx]

lemma cone_near (hr : Ev (0 < r)) (hx : Pulse.d r x ≺ R r x)
    (hc : Ev (OnCone h r x)) (hy : ‖y - x‖ ≺ R r x) :
    Ev (OnCone h r y) := by
  apply cone_if
  · ugrow [sizes hr x, hx, hy, R_diff r x y]
  · ugrow [sizes hr x, hx, hy, R_diff r x y, cone_sizes hr hc, s_diff h x y]

lemma cone_bearing (hr : Ev (0 < r)) (hc : Ev (OnCone h r x)) (hc' : Ev (OnCone h r y)) :
    ‖bearing h y - bearing h x‖ ≲ ‖y - x‖ / R r x := by
  have g : Ev (ρ x * rad (bearing h y - bearing h x) ≤ 2 * rad (y - x)) :=
    hc'.mono fun hc' => by rw [rad_sub_comm, rad_sub_comm y]; exact Beam.bearing_sub h x y hc'.pos
  ugrow [g, radius_tick (bearing h y - bearing h x), radius_tick (y - x), cone_sizes hr hc]

lemma tail_ok (h : R r x ≲ 1) : tail r x ≐ 1 := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (show R r x / √2 ≲ 1 by ugrow [h])
  have g : Ev (1 ≤ tail r x ∧ tail r x ≤ Real.exp C) :=
    hC.mono fun h => ⟨one_le_tail .., Real.exp_le_exp.mpr ((le_abs_self _).trans h)⟩
  ugrow [g]

lemma tail_compare (r : Hy ℝ) (h : ‖y - x‖ ≲ 1) : tail r y ≐ tail r x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp
    (show (R r y - R r x) / √2 ≲ 1 by ugrow [h, R_diff r x y])
  have g : Ev (Real.exp (-C) ≤ tail r y / tail r x ∧ tail r y / tail r x ≤ Real.exp C) :=
    hC.mono fun h => by
      simp only [tail, ← Real.exp_sub, ← sub_div, Real.exp_le_exp]
      exact abs_le.mp h
  have p : Ev (0 < Real.exp (-C)) := .of_forall (Real.exp_pos _)
  ugrow [g, p]

end Flat

lemma vertex_rad (hp : Prism d i) (hi : Ev (d.has i)) :
    rad (d.vertex i).x ≐[mac] (d.vertex i).L := by
  obtain ⟨p, h⟩ := full_vertex hp hi
  have g : R r (back d i (d.vertex i).x) ≲ 1 := by
    have e := h.mono fun e => (congrArg rad e).trans rad_zero
    ugrow [R_tick r (back d i (d.vertex i).x), e, r_pos, r_lt]
  ugrow [p.scale, tail_ok g]

lemma vertex_screen (hp : Prism d i) (hi : Ev (d.has i)) :
    Ev (Screen 1 d i (d.vertex i).x) := by
  have hz : Ev (0 ∈ (tube d i 1).region) :=
    tube_good.mono fun g => (g d i 1 zero_lt_one).zero
  filter_upwards [hp.zero, screen_ψ hp hi (.of_forall (by norm_num)) hz] with j he hz
  rwa [he] at hz

namespace Sight

variable (p : Sight d i x)
include p

omit [Early] [Slow] [Brief] in
lemma displacement :
    ‖x - (d.vertex i).x‖ ≐[mac] rad x * min 1 (rad (back d i x)) := by
  have he := p.right.mono fun h => congrArg (fun y => ‖y - (d.vertex i).x‖) h
  ugrow [p.here.displacement, p.scale, he]

lemma displacement_age :
    r + ‖x - (d.vertex i).x‖ / rad x ≐[subp] age d i x := by
  have hd : min 1 (rad (back d i x)) ≐[subp] rad (back d i x) := by
    by_cases h : Ev (rad (back d i x) ≤ 1)
    · ugrow [h.mono min_eq_right]
    · have g := (ev_not.mpr h).mono fun h => (lt_of_not_ge h).le
      ugrow [g, g.mono min_eq_left, p.ticks, R_tick r (back d i x)]
  ugrow [hd, p.displacement, p.ticks, R_tick r (back d i x), radius_tick (back d i x), mac_subp]

lemma ell_shift :
    ell x - ell (d.vertex i).x - age d i x / √2 ≲[mac] 1 := by
  have hp := (full_vertex p.prism p.has).1.rad_pos
  have ht : Ev (0 < tail r (back d i x)) := .of_forall (tail_pos ..)
  have h : rad x ≐[mac] rad (d.vertex i).x * tail r (back d i x) := by
    ugrow [p.scale, vertex_rad p.prism p.has]
  have g := log_diff p.rad_pos (by ugrow [hp, ht]) h
  have e : Ev (Real.log (rad (d.vertex i).x * tail r (back d i x)) =
      Real.log (rad (d.vertex i).x) + age d i x / √2) := by
    filter_upwards [hp, ht] with j hp ht
    rw [Real.log_mul hp.ne' ht.ne', tail, Real.log_exp]
  unfold ell
  simp only [sub_sub]
  -- Keep the cancellation in the log difference.
  refine Budget.Bound.trans (.of_abs_le ?_) g
  filter_upwards [e] with i e
  rw [e]

lemma ell_span : Ev (|ell x - ell (d.vertex i).x| ≤ 16 * T) := by
  have b : Ev (age d i x ≤ 13 * T) := p.mem.mp (Ω_bound.mono fun g => g _ _ _)
  have h : Ev (0 ≤ age d i x) := .of_forall (R_nonneg ..)
  have e : Ev (|ell x - ell (d.vertex i).x - age d i x / √2| ≤ T) := by
    ugrow [p.ell_shift, T_tick]
  filter_upwards [e, h, b, T_tick.1] with j e h b ht
  have h₁ := div_nonneg h (Real.sqrt_nonneg 2)
  have h₂ := (div_le_self h (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2))).trans b
  rw [abs_le] at e ⊢
  constructor <;> linarith only [e.1, e.2, h₁, h₂, ht]

lemma ψ_lip {a : ℝ} (ha : a < 4)
    (hx : Ev (Screen a d i x)) (h : ‖z - back d i x‖ ≺[mac] 1) :
    ‖(chart d i).ψ z - x‖ ≲[subp] rad x * ‖z - back d i x‖ := by
  suffices g : ‖(chart d i).ψ z - (chart d i).ψ (back d i x)‖ ≲[subp]
      rad x * ‖z - back d i x‖ by
    exact Budget.Bound.trans (.of_abs_le (p.right.mono fun h => by rw [h])) g
  apply ball_bound
  intro w hw
  have hn : ‖w - back d i x‖ ≺[mac] 1 := by ugrow [hw, h]
  have hm : Ev (w ∈ Ω d i) :=
    flat_margin (t := a) (u := 4) (.of_forall ha) (.of_forall (by norm_num))
      (hx.mono fun g => g.2.2.1) (by
        have : Ev (0 < 4 - a) := .of_forall (sub_pos.mpr ha)
        ugrow [hn, this])
  refine ⟨(ψ_reg_at p.prism hm 1).mono (fun h => h.differentiableAt (by simp)), ?_⟩
  have hj := ((p.prism.here hm).jac.map mulVecB).val
  change ‖mulVecB (jacmat (chart d i).ψ w)‖ ≲[subp] _ at hj
  have ht := tail_compare (x := back d i x) (y := w) r (by ugrow [hn])
  have e : Ev (‖mulVecB (jacmat (chart d i).ψ w)‖ = ‖fderiv ℝ (chart d i).ψ w‖) :=
    .of_forall (congrArg norm (ContinuousLinearMap.ext (jacmat_mulVec _ _)))
  ugrow [hj, p.scale, ht, e, mac_subp]

lemma size_diff {a : ℝ} (ha : 1 ≤ a) (ha' : a < 4)
    (hx : Ev (Screen a d i x)) (h : ‖y - x‖ ≺[subp] rad x) :
    age d i y - age d i x ≲[subp] ‖y - x‖ / rad x ∧
    thin d i y - thin d i x ≲[subp] ‖y - x‖ / rad x := by
  ugrow [p.lip ha ha' hx h, R_diff r (back d i x) (back d i y),
    d_diff r_pos (back d i x) (back d i y)]

end Sight

/-! ## Working in the tube -/

/-- The frame, at the physical point. -/
abbrev mount : Hy (Kit → Lift → V 4 → Mat 4 4) :=
  fun d i x => (chart d i).M (back d i x)

abbrev label : Hy (Kit → Lift → Half → V 4 → ℝ) :=
  fun d i h x => s h (back d i x)

abbrev sky : Hy (Kit → Lift → Half → V 4 → V 3) :=
  fun d i h x => bearing h (back d i x)

abbrev Cone : Hy (Kit → Lift → Half → V 4 → Prop) :=
  fun d i h x => OnCone h r (back d i x)

/-- The covector of optical time, scaled at the physical unit. -/
def reed : Hy (Kit → Lift → Half → V 4 → V 4) :=
  fun d i h x j => rpd j (label d i h) x

namespace Sight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Sight d i x)
include p

lemma to_joint {s A : Hy ℝ} {f : Hy (Nil E)}
    (hs : Ev (s ≠ 0)) (hl : s ≲[subp] age d i x) (hf : Joint subp A s f (back d i x)) :
    Joint subp A (s * rad x) (fun t y => f t (back d i y)) x :=
  hf.comp (w := fun _ => back d i) hs (p.back_diff hl).joint (.of_forall rfl)

lemma from_joint {s A : Hy ℝ} {f : Hy (Nil E)}
    (hs : Ev (s ≠ 0)) (hl : s ≲[subp] age d i x) (hf : Joint subp A (s * rad x) f x) :
    Joint subp A s (fun t z => f t ((chart d i).ψ z)) (back d i x) :=
  hf.comp (w := fun _ => (chart d i).ψ)
    (by ugrow [hs, p.rad_pos]) (p.ψ_diff hl).joint p.right

lemma joint_iff {β : Budget} (hb : subp ≤ β) {s A : Hy ℝ} {f : Hy (Nil E)}
    (hs : Ev (s ≠ 0)) (hl : s ≲[subp] age d i x) :
    Joint β A (s * rad x) f x ↔
      Joint β A s (fun t z => f t ((chart d i).ψ z)) (back d i x) := by
  constructor
  · exact fun hf => hf.comp (w := fun _ => (chart d i).ψ)
      (by ugrow [hs, p.rad_pos]) ((p.ψ_diff hl).joint.mono_budget hb) p.right
  · intro hf
    refine (hf.comp (w := fun _ => back d i) hs ((p.back_diff hl).joint.mono_budget hb)
      (.of_forall rfl)).congr ?_
    filter_upwards [p.eventually_right] with j e
    filter_upwards [continuous_snd.continuousAt.eventually e] with q eq
    rw [eq]

lemma solo_iff {β : Budget} (hb : subp ≤ β) {s A : Hy ℝ} {f : Hy (V 4 → E)}
    (hs : Ev (s ≠ 0)) (hl : s ≲[subp] age d i x) :
    Solo β A (s * rad x) f x ↔
      Solo β A s (fun z => f ((chart d i).ψ z)) (back d i x) :=
  ⟨fun hf => ((p.joint_iff hb hs hl).mp hf.joint).solo,
    fun hf => ((p.joint_iff hb (f := fun _ => f) hs hl).mpr hf.joint).solo⟩

lemma solo_reg {A : Hy ℝ} {f : Hy (V 4 → E)}
    (hf : Solo subp A (age d i x) f (back d i x)) :
    Solo subp A (age d i x * rad x) (fun y => f (back d i y)) x :=
  (p.to_joint (by ugrow [p.ticks]) (.refl _) hf.joint).solo

lemma solo_small {A : Hy ℝ} {f : Hy (V 4 → E)}
    (hf : Solo subp A (thin d i x) f (back d i x)) :
    Solo subp A (thin d i x * rad x) (fun y => f (back d i y)) x :=
  (p.to_joint (by ugrow [p.ticks]) (by ugrow [p.ticks]) hf.joint).solo

lemma solo_mount :
    Solo subp 1 (age d i x * rad x) (mount d i) x :=
  p.solo_reg p.here.M

lemma solo_minv :
    Solo subp 1 (age d i x * rad x) (fun y => (mount d i y)⁻¹) x :=
  solo_mono (p.solo_mount.minv p.here.mdet (by ugrow [p.here.minv, mac_subp])) (by ugrow [])

lemma solo_age :
    Solo subp (age d i x) (age d i x * rad x) (age d i) x :=
  p.solo_reg (reg_R _ r_pos _)

lemma solo_thin :
    Solo subp (thin d i x) (thin d i x * rad x) (thin d i) x :=
  p.solo_small ((thin_d _ r_pos _).small r_pos)

variable {h : Hy Half}

lemma solo_sky (hc : Ev (Cone d i h x)) :
    Solo subp 1 (age d i x * rad x) (sky d i h) x :=
  p.solo_reg (reg_bearing _ r_pos hc)

lemma solo_label (hc : Ev (Cone d i h x)) :
    Solo subp (age d i x) (age d i x * rad x) (label d i h) x :=
  p.solo_reg (reg_s _ r_pos hc)

lemma solo_reed (hc : Ev (Cone d i h x)) :
    Solo subp 1 (age d i x * rad x) (reed d i h) x := by
  unfold reed
  apply AllJetAt.pi
  intro j
  exact solo_mono ((p.solo_label hc).joint.rpd (by ugrow [p.ticks]) p.ne
    (by ugrow [p.ticks]) j).solo (by ugrow [])

lemma eventually_cone (hc : Ev (Cone d i h x)) :
    Ev (∀ᶠ y in 𝓝 x, Cone d i h y) := by
  filter_upwards [hc, p.invert] with j hc hi
  exact hi.2.continuousAt.eventually hc.eventually

lemma reed_eq (hc : Ev (Cone d i h x)) :
    Ev (reed d i h x =
      rad x • (((jacmat (chart d i).ψ (back d i x))⁻¹)ᵀ *ᵥ tx 1 (-sky d i h x))) := by
  filter_upwards [hc, p.invert] with j hc hi
  funext k
  have hd := (smooth_s (n := 1) h hc.pos).differentiableAt one_ne_zero
  unfold reed label
  rw [rpd, pd_fun_comp hd hi.2.differentiableAt, fderiv_s h hc.pos, pd, hi.2.fderiv]
  change _ • (_ ⬝ᵥ _ *ᵥ Pi.single k 1) = _
  rw [dotProduct_mulVec, dotProduct_single, mul_one, mulVec_transpose]
  rfl

end Sight

/-! ## Normalizations in the frame -/

/-- Differential of the chart relative to the frame and radial scale. -/
def hinge : Hy (Kit → Lift → V 4 → Mat 4 4) :=
  fun d i x => (rad x)⁻¹ • ((mount d i x)⁻¹ * jacmat (chart d i).ψ (back d i x))

def unhinge : Hy (Kit → Lift → V 4 → Mat 4 4) :=
  fun d i x => rad x • ((jacmat (chart d i).ψ (back d i x))⁻¹ * mount d i x)

/-- Factors in the ray and covector relations. -/
def pace : Hy (Kit → Lift → Half → V 4 → ℝ) :=
  fun d i h x => (hinge d i x *ᵥ tx 1 (sky d i h x)) 0

def pitch : Hy (Kit → Lift → Half → V 4 → ℝ) :=
  fun d i h x => ((unhinge d i x)ᵀ *ᵥ tx 1 (-sky d i h x)) 0

namespace Sight

variable {h : Hy Half} (p : Sight d i x)
include p

lemma solo_hinge : Solo subp 1 (age d i x * rad x) (hinge d i) x := by
  unfold hinge
  have e : Ev (rad (x + (age d i x * rad x) • 0) = rad x) := .of_forall (by simp)
  pjet [e, p.solo_minv, p.solo_reg p.jac, p.ticks,
    (solo_rad (β := subp) p.ne).narrow (by ugrow [p.rad_pos])
      (show age d i x * rad x ≲[subp] rad x by ugrow [p.ticks])]

lemma solo_unhinge : Solo subp 1 (age d i x * rad x) (unhinge d i) x := by
  unfold unhinge
  pjet [p.solo_mount, p.solo_reg p.jinv,
    (solo_rad (β := subp) p.ne).narrow (by ugrow [p.rad_pos])
      (show age d i x * rad x ≲[subp] rad x by ugrow [p.ticks])]

lemma solo_pace (hc : Ev (Cone d i h x)) :
    Solo subp 1 (age d i x * rad x) (pace d i h) x := by
  unfold pace
  pjet [p.solo_hinge, p.solo_sky hc]

lemma solo_pitch (hc : Ev (Cone d i h x)) :
    Solo subp 1 (age d i x * rad x) (pitch d i h) x := by
  unfold pitch
  pjet [p.solo_unhinge, p.solo_sky hc]

omit [Early] [Slow] [Brief] in
lemma cancel :
    Ev (unhinge d i x * hinge d i x = 1 ∧ hinge d i x * unhinge d i x = 1) := by
  filter_upwards [p.rad_pos, p.here.mdet, p.here.jdet] with j hr hm hj
  have um : IsUnit (mount d i x).det := isUnit_iff_ne_zero.mpr hm
  have uj := isUnit_iff_ne_zero.mpr hj
  unfold hinge unhinge
  constructor
  · rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ hr.ne',
      Matrix.mul_assoc, ← Matrix.mul_assoc (mount d i x), mul_nonsing_inv _ um,
      Matrix.one_mul, nonsing_inv_mul _ uj]
  · rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hr.ne',
      Matrix.mul_assoc, ← Matrix.mul_assoc (jacmat _ _), mul_nonsing_inv _ uj,
      Matrix.one_mul, nonsing_inv_mul _ um]

omit [Early] [Slow] [Brief] in
lemma aligned (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    Ev (Prism.Aligned (hinge d i x) (sky d i h x)) := by
  filter_upwards [p.rad_pos, p.here.align, hl, hc] with j hr ha hl hc
  have he : hinge d i x =
      ((rad x)⁻¹ * (d.vertex i).L) • Prism.tensor d i (back d i x) := by
    unfold Prism.tensor Prism.compare
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hl.ne', mul_one]
    rfl
  rw [he]
  have hp := mul_pos (inv_pos.mpr hr) hl
  have a : Prism.Aligned (Prism.tensor d i (back d i x)) (sky d i h x) := ha h hc
  constructor
  · obtain ⟨_, hb, e⟩ := a.ray
    exact ⟨_, mul_pos hp hb, by rw [smul_mulVec, e, smul_smul]⟩
  · obtain ⟨_, hb, e⟩ := a.cov
    exact ⟨_, mul_pos hp hb, by rw [transpose_smul, smul_mulVec, e, smul_smul]⟩

end Sight

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]

private abbrev Sends (A : Mat 4 4) (v : V 4) :=
  0 < (A *ᵥ v) 0 ∧ A *ᵥ v = (A *ᵥ v) 0 • v

private lemma sends_of_exists {A : Mat 4 4} {v : V 4} (hv : v 0 = 1)
    (h : ∃ a : ℝ, 0 < a ∧ A *ᵥ v = a • v) : Sends A v := by
  obtain ⟨_, ha, e⟩ := h
  simp only [Sends, e, Pi.smul_apply, hv, smul_eq_mul, mul_one]
  exact ⟨ha, trivial⟩

private lemma sends_inverse {A B : Mat 4 4} {v : V 4} (hv : v 0 = 1)
    (h : Sends A v) (he : B * A = 1) :
    Sends B v ∧ (A *ᵥ v) 0 * (B *ᵥ v) 0 = 1 := by
  have e : (A *ᵥ v) 0 • (B *ᵥ v) = v := by
    rw [← mulVec_smul, ← h.2, mulVec_mulVec, he, one_mulVec]
  exact ⟨sends_of_exists hv ⟨_, inv_pos.mpr h.1,
    by rw [← smul_right_inj h.1.ne', e, smul_inv_smul₀ h.1.ne']⟩,
    (congrFun e 0).trans hv⟩

end

namespace Sight

variable {h : Hy Half} (p : Sight d i x)
include p

omit [Early] [Slow] [Brief] in
lemma ray (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    Ev (0 < pace d i h x ∧ hinge d i x *ᵥ tx 1 (sky d i h x) =
      pace d i h x • tx 1 (sky d i h x)) :=
  (p.aligned hl hc).mono fun g => sends_of_exists (tx_zero ..) g.ray

omit [Early] [Slow] [Brief] in
lemma cov (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    Ev (0 < pitch d i h x ∧ (unhinge d i x)ᵀ *ᵥ tx 1 (-sky d i h x) =
      pitch d i h x • tx 1 (-sky d i h x)) := by
  filter_upwards [p.aligned hl hc, p.cancel] with j ha e
  exact (sends_inverse (tx_zero ..) (sends_of_exists (tx_zero ..) ha.cov)
    (by rw [← transpose_mul, e.2, transpose_one])).1

lemma reed_frame (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    Ev ((mount d i x)ᵀ *ᵥ reed d i h x = pitch d i h x • tx 1 (-sky d i h x)) := by
  filter_upwards [p.reed_eq hc, p.cov hl hc] with j e f
  rw [← f.2, e, mulVec_smul, mulVec_mulVec, unhinge, transpose_smul, smul_mulVec, transpose_mul]

omit [Early] [Slow] [Brief] in
lemma ray_physical (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    Ev (jacmat (chart d i).ψ (back d i x) *ᵥ tx 1 (sky d i h x) =
      (rad x * pace d i h x) • (mount d i x *ᵥ tx 1 (sky d i h x))) := by
  filter_upwards [p.ray hl hc, p.here.mdet, p.rad_pos] with j g hm hr
  have u : IsUnit (mount d i x).det := isUnit_iff_ne_zero.mpr hm
  rw [mul_smul, ← mulVec_smul, ← g.2, hinge, smul_mulVec, mulVec_smul, smul_inv_smul₀ hr.ne',
    mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.one_mul]

lemma pace_unit (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    pace d i h x ≐[subp] 1 := by
  have g : Solo subp 1 (age d i x * rad x)
      (fun y => (unhinge d i y *ᵥ tx 1 (sky d i h y)) 0) x := by
    pjet [p.solo_unhinge, p.solo_sky hc]
  have e : Ev (pace d i h x * (unhinge d i x *ᵥ tx 1 (sky d i h x)) 0 = 1) := by
    filter_upwards [p.aligned hl hc, p.cancel] with j ha h
    exact (sends_inverse (tx_zero ..) (sends_of_exists (tx_zero ..) ha.ray) h.1).2
  ugrow [e, g.val, (p.solo_pace hc).val]

lemma pitch_unit (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    pitch d i h x ≐[subp] 1 := by
  have g : Solo subp 1 (age d i x * rad x)
      (fun y => ((hinge d i y)ᵀ *ᵥ tx 1 (-sky d i h y)) 0) x := by
    pjet [p.solo_hinge, p.solo_sky hc]
  have e : Ev (((hinge d i x)ᵀ *ᵥ tx 1 (-sky d i h x)) 0 * pitch d i h x = 1) := by
    filter_upwards [p.aligned hl hc, p.cancel] with j ha h
    exact (sends_inverse (tx_zero ..) (sends_of_exists (tx_zero ..) ha.cov)
      (by rw [← transpose_mul, h.2, transpose_one])).2
  ugrow [e, g.val, (p.solo_pitch hc).val]

lemma reed_unit (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    ‖reed d i h x‖ ≐[subp] 1 := by
  have e : Ev (((mount d i x)ᵀ *ᵥ reed d i h x) 0 = pitch d i h x) :=
    (p.reed_frame hl hc).mono fun g => by rw [g, Pi.smul_apply, tx_zero, smul_eq_mul, mul_one]
  have g : Solo subp ‖reed d i h x‖ (age d i x * rad x)
      (fun y => ((mount d i y)ᵀ *ᵥ reed d i h x) 0) x := by pjet [p.solo_mount]
  ugrow [e, g.val, (p.solo_reed hc).val, p.pitch_unit hl hc]

section
omit [Early] [Slow] [Brief]

lemma mount_frame :
    Ev (pull (met d.g x) (mount d i x) = eta 4 ∧
      mount d i x *ᵥ e₀ = pole d x ∧ (mount d i x).det ≠ 0) := by
  filter_upwards [p.right, p.here.pull, p.here.axis, p.here.mdet] with j e hp ha hd
  rw [e] at hp ha
  exact ⟨hp, ha, hd⟩

end

lemma null (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    Ev (bil (met d.g x)⁻¹ (reed d i h x) (reed d i h x) = 0) := by
  filter_upwards [p.mount_frame, p.reed_frame hl hc, hc] with j f e hc
  have u : rad (sky d i h x) = 1 := hc.unit
  rw [← bil_inv_pull _ f.2.2, f.1, e, inv_eta, bil_smul_left, bil_smul_right, bil_eta_tx,
    neg_dotProduct, dotProduct_neg, rad_eq_one.mp u]
  simp

lemma raise (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    Ev ((met d.g x)⁻¹ *ᵥ reed d i h x =
      -(pitch d i h x • (mount d i x *ᵥ tx 1 (sky d i h x)))) := by
  filter_upwards [p.mount_frame, p.reed_frame hl hc] with j f e
  have he (n : V 3) : eta 4 *ᵥ tx 1 (-n) = -tx 1 n := by
    funext k
    cases k using Fin.cases <;> simp [eta_mulVec_apply]
  rw [← raise_pull _ f.2.2, f.1, e, inv_eta, mulVec_smul, he, mulVec_smul, mulVec_neg, smul_neg]

end Sight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
