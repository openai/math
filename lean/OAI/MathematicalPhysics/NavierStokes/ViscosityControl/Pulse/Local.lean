module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Gauge
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TubeLemmas
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates


/-!
# Evolution near a compact family (V Lemma 2.1)

We package local estimates from `Strong` and prove the global small-data
assertion. For use also during preparation, we can conveniently do energy
estimates up to any time short of lifespan, using the regularization of
solutions at positive times (`evolves_sol`).
-/

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
open Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob
open scoped Real RealInnerProductSpace
open _root_.MeasureTheory
open SobolevSolution Sob
open scoped Topology

variable {m : ℕ} {t ε c : ℝ}

private theorem smooth_sol (hm : 2 ≤ m) {ν : ℝ} (hν : 0 < ν) {f : Sobolev m R3}
    (ht : 0 < t) (hl : t < lifespan ν c f) :
    ∃ u : Sobolev (m + 2) R3, solution ν c f t = HartleySpace.toWeight (.polynomial m) u ∧
      HasDerivAt (solution ν c f)
        (ν • HartleySpace.coordLaplacian (.polynomial m) u - c • HartleySpace.leray (HartleySpace.matrixDivergence (.polynomial m) (HartleySpace.outer u u))) t := by
  -- Restart a little earlier with extra regularity.
  obtain ⟨T, htT, hT⟩ := EReal.exists_between_coe_real hl
  rw [EReal.coe_lt_coe_iff] at htT
  obtain ⟨a, ha, hat⟩ := exists_between ht
  have ha' := (EReal.coe_lt_coe_iff.mpr hat).trans hl
  let w := Weight.polynomial (m + 2)
  let g := solLift w ν c f a
  have hw : Good w := good_polynomial (by omega)
  change 2 ≤ (Weight.polynomial m).order at hm
  obtain ⟨hlife, he⟩ := compatible (good_polynomial hm) hw hν c
    (fun x => (solLift_apply (good_polynomial hm) hw hν ha ha' x).symm)
  have hs (s : ℝ) (h : s ∈ Icc a T) : (↑(s - a) : EReal) < lifespan ν c g ∧
      solution ν c f s = HartleySpace.toWeight (.polynomial m) (solution ν c g (s - a)) := by
    have ht : (↑(a + (s - a)) : EReal) < lifespan ν c f := by
      rw [add_sub_cancel]; exact (EReal.coe_le_coe h.2).trans_lt hT
    have has := sub_nonneg.mpr h.1
    have hr := (restart_lifespan hm hν ha.le ha' has).mp ht
    refine ⟨hr.trans_eq hlife, HartleySpace.ext ?_⟩
    rw [HartleySpace.coe_toWeight (show Weight.polynomial m ≤ w from Weight.le_up _ _),
      ← add_sub_cancel a s, restart hm hν ha.le has ht, add_sub_cancel]
    exact (he _ has hr).2
  have hT' := (hs T ⟨(hat.trans htT).le, le_rfl⟩).1
  have eq : solution ν c f =ᶠ[𝓝 t] fun s => HartleySpace.toWeight (.polynomial m) (solution ν c g (s - a)) := by
    filter_upwards [Icc_mem_nhds hat htT] with s h using (hs s h).2
  have ho := Icc_mem_nhds (sub_pos.mpr hat) (sub_lt_sub_right htT a)
  have l := lwp ℝ hw.1 hν c
  have hd := (l.hasDerivWithinAt (v := .polynomial m) le_rfl
    (l.solves hT') (mem_of_mem_nhds ho)).hasDerivAt ho
  rw [rhs_unforced] at hd
  exact ⟨_, eq.self_of_nhds, (hd.comp_sub_const t a).congr_of_eventuallyEq eq⟩

theorem evolves_sol (hm : 2 ≤ m) (hε : 0 < ε) {f : Sobolev m R3}
    (ht : 0 < t) (hl : t < lifespan (ε ^ 2) (ε * c) f) :
    let y := solution (ε ^ 2) (ε * c) f
    Evolves ε y t (c • HartleySpace.outer (y t) (y t)) 0 := by
  obtain ⟨u, hu, hd⟩ := smooth_sol hm (sq_pos_of_pos hε) ht hl
  refine ⟨_, by rw [add_zero]; exact hd, ?_⟩
  change 2 ≤ (Weight.polynomial m).order at hm
  have hm' : 2 ≤ (Weight.polynomial (m + 2)).order := by simp
  have h₀ : Weight.polynomial m ≤ Weight.polynomial (m + 2) := Weight.le_up _ _
  have h₁ : (Weight.polynomial m).up 1 ≤ Weight.polynomial (m + 2) := Weight.le_up (.polynomial (m + 1)) 1
  have he : HartleySpace.outer (HartleySpace.toWeight (.polynomial m) u) (HartleySpace.toWeight (.polynomial m) u) =
      HartleySpace.toWeight (.polynomial m) (HartleySpace.outer u u) := by
    refine HartleySpace.ext fun x => ?_
    rw [HartleySpace.outer_apply hm, HartleySpace.coe_toWeight h₀, HartleySpace.coe_toWeight h₀, HartleySpace.outer_apply hm']
  rw [hu, he, HartleySpace.hartleyTransform_toWeight h₀]
  have ho := (HartleySpace.outer u u).hasHart
  refine (((u.hasHart.coordLaplacian le_rfl).smul _).sub ((ho.matrixDivergence h₁).leray.smul _)).congr_ae ?_
  filter_upwards [((ho.toWeight h₀).smul c).ae_neg] with ξ e
  rw [e, map_smul, Dsym, _root_.neg_apply, ContinuousLinearMap.comp_apply, HartleySpace.angularFrequency, mul_pow]
  module

/-! ## Small data -/

-- The capped dissipation controls Hartley L¹ since even at zero
-- frequency the inverse weight is locally square-integrable in 3D.
private theorem absorb_stress (hm : 2 ≤ m) :
    ∃ η > 0, ∀ (c : ℝ) (v : Sobolev m R3), |c| * ‖v‖ ≤ η →
      2 * ‖c • HartleySpace.outer v v‖ ≤ ‖((H m).diss 1).lift v‖ := by
  let G := (H m).diss 1
  obtain ⟨K, hk, h⟩ := H_wiener
  refine ⟨1 / (2 * (2 ^ (m + 2) * K)), by positivity, fun c v hc => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hc
  calc
    2 * ‖c • HartleySpace.outer v v‖ = (2 * |c|) * ‖HartleySpace.outer v v‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    _ ≤ (2 * |c|) * (2 ^ (m + 2) * ‖v‖ * (K * ‖G.lift v‖)) := by
      refine mul_le_mul_of_nonneg_left ((H_outer hm v).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left ((h hm).le v) (by positivity)
    _ = (|c| * ‖v‖) * (2 * (2 ^ (m + 2) * K)) * ‖G.lift v‖ := by ring
    _ ≤ ‖G.lift v‖ := mul_le_of_le_one_left (norm_nonneg _) hc

/-- Barrier argument used here and later. While below a threshold, the
function can't increase. No differentiability required at time zero. -/
theorem trap {T b : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 T)) (h₀ : f 0 < b)
    (hd : ∀ t ∈ Ioo 0 T, f t < b → ∃ d, HasDerivAt f d t ∧ d ≤ 0) :
    f T ≤ f 0 := by
  by_contra! he
  have hk : IsCompact (Icc 0 T ∩ f ⁻¹' Ici (min (f T) b)) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s, ⟨⟨hs, hsT⟩, hfs⟩, hmin⟩ := hk.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, min_le_left (f T) b⟩
  have hf : f 0 < f s := (lt_min he h₀).trans_le hfs
  have hs' := hs.lt_of_ne (ne_of_apply_ne f hf.ne)
  have h t (ht : t ∈ Ioo 0 s) := hd t ⟨ht.1, ht.2.trans_le hsT⟩ (lt_of_not_ge fun hb =>
    ht.2.not_ge (hmin ⟨⟨ht.1.le, ht.2.le.trans hsT⟩, le_trans (min_le_right (f T) b) hb⟩))
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hs' (hc.mono (Icc_subset_Icc_right hsT))
    (fun t ht => (h t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨_, hd, hle⟩ := h t ht
  rw [← hd.deriv, ht'] at hle
  exact (div_pos (sub_pos.mpr hf) (sub_pos.mpr hs')).not_ge hle

private theorem right_of (x : ℝ) {b : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (h : f x < b) :
    ∃ y > x, f y < b :=
  (eventually_mem_nhdsWithin.and
    ((hc.continuousWithinAt (s := Ioi x)).eventually (gt_mem_nhds h))).exists

/-- Global estimate of Lemma 2.1, here with constant 1. -/
theorem global_small (hm : 2 ≤ m) :
    ∃ η > 0, ∀ (c : ℝ) (f : Sobolev m R3), |c| * ‖f‖ < η →
      lifespan 1 c f = ⊤ ∧ ∀ t : ℝ, 0 ≤ t → ‖solution 1 c f t‖ ≤ ‖f‖ := by
  obtain ⟨η, hη, ha⟩ := absorb_stress hm
  refine ⟨η, hη, fun c f hf => ?_⟩
  obtain ⟨B, hB, hb⟩ : ∃ B > ‖f‖, |c| * B < η :=
    right_of _ (continuous_const.mul continuous_id) hf
  have l := lwp ℝ (w := .polynomial m) hm zero_lt_one c
  let u := solution 1 c f
  have bound (T : ℝ) (hT : 0 ≤ T) (hl : T < lifespan 1 c f) : ‖u T‖ ≤ ‖f‖ := by
    have h₀ : u 0 = f := l.solution_zero f
    rw [← h₀]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (trap hT (f := fun t => ‖u t‖ ^ 2) ((l.continuous hl).norm.pow 2) (b := B ^ 2) ?_ ?_)
    · rw [h₀]
      exact pow_lt_pow_left₀ hB (norm_nonneg _) (by decide)
    intro t ht h
    have hl' := (EReal.coe_lt_coe_iff.mpr ht.2).trans hl
    have he : Evolves 1 u t (c • HartleySpace.outer (u t) (u t)) 0 := by
      simpa only [one_pow, one_mul] using evolves_sol hm zero_lt_one (c := c) (f := f) ht.1
        (by rwa [one_pow, one_mul])
    obtain ⟨d, hd, hle⟩ := pairing_H he zero_le_one
    have hut : ‖u t‖ ≤ B := le_of_sq_le_sq h.le ((norm_nonneg _).trans hB.le)
    have ha' := ha c (u t) ((mul_le_mul_of_nonneg_left hut (abs_nonneg _)).trans hb.le)
    have ha₂ := pow_le_pow_left₀ (by positivity) ha' 2
    exact ⟨d, hd, by linear_combination hle + ha₂ / 2 + sq_nonneg ‖((H m).diss 1).lift (u t)‖⟩
  have lifeT (T : ℝ) : T < lifespan 1 c f :=
    l.continue_of_bound _ (fun t ht => bound t ht.1)
  refine ⟨?_, fun t ht => bound t ht (lifeT t)⟩
  by_contra h
  obtain ⟨T, ht, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
  exact ht.not_gt (lifeT T)

/-! ## Packaging the local theory

* `LWP.jointly` gives joint continuity.
* `SobolevSolution.lifespan_polynomial` with `LWP.solution_toWeight` gives persistence.
* `uniform_short` and `uniform_compact` below cover the uniform dependence in
  V Lemma 2.1.
-/

local notation "State" => ℝ × ℝ × Sobolev m R3 × Ici (0 : ℝ)

/-- Perturb any compact family regular through time T (V Lemma 2.1).
Uniform tolerance on parameters and even on the observation time. -/
theorem uniform_compact (hm : 2 ≤ m) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ν c : X → ℝ} {f : X → Sobolev m R3}
    (cn : Continuous ν) (cc : Continuous c) (cf : Continuous f) (pn : ∀ x, 0 < ν x)
    {T : ℝ} (hl : ∀ x, T < lifespan (ν x) (c x) (f x)) (hε : 0 < ε) :
    ∃ r > 0, ∃ B, ∀ x, ∀ t ∈ Icc 0 T, ∀ {v d g s}, 0 ≤ s →
      dist (v, d, g, s) (ν x, c x, f x, t) < r →
      s < lifespan v d g ∧ ‖solution v d g s‖ ≤ B ∧ dist (solution v d g s) (solution (ν x) (c x) (f x) t) < ε := by
  let q (p : X × Icc 0 T) : State := (ν p.1, c p.1, f p.1, ⟨p.2, p.2.property.1⟩)
  have : CompactSpace (range q) := isCompact_iff_compactSpace.mp (isCompact_range (by fun_prop))
  let u (p : State) := solution p.1 p.2.1 p.2.2.1 p.2.2.2
  let ok (p : State) := p.2.2.2.val < lifespan p.1 p.2.1 p.2.2.1
  have good (p : range q) : (∀ᶠ y in 𝓝 p.val, ok y) ∧ ContinuousAt u p.val := by
    obtain ⟨_, ⟨⟨x, t⟩, rfl⟩⟩ := p
    exact (lwp ℝ (w := .polynomial m) hm (pn x) _).jointly
      continuousAt_fst continuousAt_snd.fst continuousAt_snd.snd.fst
      continuous_snd.snd.snd.subtype_val.continuousAt (fun z => z.2.2.2.property)
      ((EReal.coe_le_coe t.property.2).trans_lt (hl x))
  have cu : Continuous (fun p : range q => u p.val) :=
    continuous_iff_continuousAt.mpr fun p => (good p).2.comp continuousAt_subtype_val
  obtain ⟨M, hb⟩ := (isCompact_range cu.norm).bddAbove
  obtain ⟨r, hr, h⟩ := ReturningProfiles.tube continuous_subtype_val
    (p := fun p : range q => fun y => ok y ∧ dist (u y) (u p.val) < ε) fun p => by
      have cd : ContinuousAt (fun z => dist (u z.2) (u z.1.val)) (p, p.val) :=
        ((good p).2.comp_of_eq continuousAt_snd rfl).dist (cu.comp continuous_fst).continuousAt
      exact (continuousAt_snd.eventually (good p).1).and (cd.eventually (gt_mem_nhds (by simpa)))
  refine ⟨r, hr, ε + M, fun x t ht v d g s hs hd => ?_⟩
  let p : range q := ⟨_, mem_range_self (x, ⟨t, ht⟩)⟩
  obtain ⟨hok, near⟩ := h p (v, d, g, ⟨s, hs⟩) hd
  rw [dist_eq_norm] at near
  exact ⟨hok, (norm_le_norm_sub_add ..).trans (add_le_add near.le (hb (mem_range_self p))),
    (dist_eq_norm ..).trans_lt near⟩

/-- On a bounded set, evolution uniformly approximates heat evolution
as `√t |c|` tends to zero. -/
theorem near_heat (hm : 2 ≤ m) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : ℝ), ∀ {t c : ℝ} {f : Sobolev m R3}, 0 ≤ t → ‖f‖ ≤ B → √t * |c| ≤ x →
      (t : EReal) < lifespan 1 c f ∧ dist (solution 1 c f t) (HartleySpace.heat t f) < ε := by
  obtain ⟨r, hr, C, hC, hs⟩ := short_bound ℝ (.polynomial m) hm zero_lt_one
  filter_upwards [((continuous_id'.tendsto (0 : ℝ)).mul_const B).eventually
      (ge_mem_nhds (by simpa using hr)),
    (((continuous_id'.tendsto (0 : ℝ)).const_mul C).mul_const (B ^ 2)).eventually
      (gt_mem_nhds (by simpa using hε))] with x hx hx' t c f ht hf h
  have hx₀ : 0 ≤ x := le_trans (by positivity) h
  obtain ⟨hl, _, hd⟩ := hs le_rfl f ht ((mul_le_mul h hf (norm_nonneg _) hx₀).trans hx)
  rw [free, one_mul, mul_assoc C] at hd
  exact ⟨hl, (dist_eq_norm ..).trans_lt (hd.trans_lt (lt_of_le_of_lt (by gcongr) hx'))⟩

theorem near_heat_short (hm : 2 ≤ m) (B C : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), ∀ {c : ℝ} {f : Sobolev m R3}, ‖f‖ ≤ B → |c| ≤ C →
      (t : EReal) < lifespan 1 c f ∧ dist (solution 1 c f t) (HartleySpace.heat t f) < ε := by
  have ht : Tendsto (fun t => √t * C) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.mul_const C)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (near_heat hm B hε)] with t ht h c f hf hc
  exact h ht hf (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))

local notation "Pair" => ℝ × Sobolev m R3

/-- Short-time uniform Lipschitz dependence on bounded sets
of both parameter and data. -/
theorem uniform_short (hm : 2 ≤ m) (B : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∃ K > 0, ∀ x : Pair, ‖x‖ ≤ B →
      T < lifespan 1 x.1 x.2 ∧
      ∀ y : Pair, ‖y‖ ≤ B → ∀ t ∈ Icc 0 T,
        dist (solution 1 x.1 x.2 t) (solution 1 y.1 y.2 t) ≤ K * dist x y := by
  obtain ⟨T, hT, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (near_heat_short hm B B one_pos)
  let M := 1 + B
  have hu (x : Pair) (hx : ‖x‖ ≤ B) {t} (ht : t ∈ Icc 0 T) :
      t < lifespan 1 x.1 x.2 ∧ |x.1| ≤ M ∧ ‖solution 1 x.1 x.2 t‖ ≤ M := by
    rw [Prod.norm_def, max_le_iff] at hx
    obtain ⟨hl, hd⟩ := h ht hx.2 hx.1
    rw [dist_eq_norm] at hd
    exact ⟨hl, le_add_of_nonneg_of_le zero_le_one hx.1, (norm_le_norm_sub_add ..).trans
      (add_le_add hd.le ((HartleySpace.norm_heat_le ht.1 _).trans hx.2))⟩
  obtain ⟨C, hc, hs⟩ := stability ℝ (w := .polynomial m) hm zero_lt_one M hT.le
  refine ⟨T, hT, max C ((M + M) * C), hc.trans_le (le_max_left ..), fun x hx => ?_⟩
  have hl := (hu x hx ⟨hT.le, le_rfl⟩).1
  refine ⟨hl, fun y hy t ht => ?_⟩
  obtain ⟨_, px, bx⟩ := hu x hx ht
  obtain ⟨_, py, by'⟩ := hu y hy ht
  have hp := (abs_nonneg _).trans px
  rcases le_total (C * dist x y) 1 with small | large
  · rw [dist_eq_norm]
    have d : |x.1 - y.1| ≤ dist x y ∧ ‖x.2 - y.2‖ ≤ dist x y := by
      rw [← Real.dist_eq, ← dist_eq_norm, ← max_le_iff, Prod.dist_eq]
    have hz := (hs le_rfl le_rfl px py (isDrift_zero ..)
      (fun _ _ => by rw [liftDrift_zero, Pi.zero_apply, norm_zero]; exact hp)
      hl (fun _ ht => (hu x hx ht).2.2) small (by simp) d.1 d.2).2 ht
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  · calc
      _ ≤ M + M := (dist_le_norm_add_norm ..).trans (add_le_add bx by')
      _ ≤ (M + M) * (C * dist x y) := le_mul_of_one_le_right (by positivity) large
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
