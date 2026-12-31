module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustAmber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Calm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase

/-!
# Thread: the easier Carve estimate

For high-order jobs the discrepancy in the potential may still spike,
but only at sub-power size on a thin set, deep in the interior
(`carve_thin`). The spacetime L² norm of the discrepancy applied to a
trial field is thus power-small times the L² norm of its first jet; we
spell this out directly by integrating on lines. The potential-replaced
equation has an ordinary `Budget` by `Seed` + `Tame`. So by absorption
we get uniform energy costs on unit intervals. Thus both polynomial
gains by iteration, even without the support assumption in the long
estimate. Internal to `Bridge`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate
open Filter Topology Set MeasureTheory Wave ER Aug

namespace Robust
open StableAttractors.Extensions

/-! ## Thin-set estimate -/

private def shift (t : ℝ) : X 4 := t • axis (X 4) (1 : Fin 4)
private theorem axis1 : axis (X 4) (1 : Fin 4) = Pi.single 1 1 := rfl

private theorem shift_no (t : ℝ) : shift t 0 = 0 := by simp [shift, axis1]
private theorem shift_norm (t : ℝ) : ‖shift t‖ = |t| := by simp [shift, axis1, norm_smul, Pi.norm_single]

variable {u : TenF}

private theorem thread {d : ℝ} (hd : 0 < d) (hs : d ≤ 1)
    {x : X 4} (hu : ∀ t ∈ Icc 0 d, CAt 2 u (x + shift t)) :
    (d/4) * ‖u x‖^2 ≤ ∫ t in Icc 0 d, ‖first u (x + shift t)‖^2 := by
  let v t := first u (x + shift t)
  let b t := (t-d) • v t (some 1) + v t none
  have vc : ContinuousOn v (Icc 0 d) := fun t ht =>
    ((first_reg (n := 1) (hu t ht)).continuousAt.comp
      (f := fun t => x + shift t) (hasDerivAt_affine ..).continuousAt).continuousWithinAt
  have bc : ContinuousOn b (Icc 0 d) := by unfold b; fun_prop
  have eq : ∫ t in Icc 0 d, b t = d • u x := by
    have der : ∀ t ∈ uIcc 0 d, HasDerivAt (fun t => (t-d) • u (x + shift t)) (b t) t := by
      rw [uIcc_of_le hd.le]
      intro t ht
      simp only [b, v, first_some]
      simpa only [one_smul] using! ((hasDerivAt_id' t).sub_const d).smul
        (((hu t ht).diff (by decide)).along_path (hasDerivAt_affine ..) rfl)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt der (bc.intervalIntegrable_of_Icc hd.le)]
    simp [shift]
  have hv : MemLp v 2 (volume.restrict (Icc 0 d)) := by
    obtain ⟨C, h⟩ := isCompact_Icc.exists_bound_of_continuousOn vc
    exact .of_bound (vc.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono h)
  have hb t (ht : t ∈ Icc 0 d) : ‖b t‖ ≤ ‖(2 : ℝ)‖ * ‖v t‖ := by
    rw [Real.norm_of_nonneg (by norm_num), two_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ (norm_le_pi_norm ..))
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_le_pi_norm ..)
    exact abs_le.mpr ⟨by linarith only [hs, ht.1], by linarith only [ht.2]⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_norm2_mul (memLp_const 2)
    hv ((ae_restrict_mem measurableSet_Icc).mono hb)) 2
  rw [eq, norm_smul, Real.norm_of_nonneg hd.le, mul_pow, mul_pow, norm2_sq, norm2_sq,
    setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hd.le,
    Real.norm_of_nonneg (by norm_num), smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hd
  linear_combination h / 4

/-- A thin exceptional set T: from each point in T run a spatial
thread of length d staying within W. We require low overlap: points
of T within d on this line are actually within ε. -/
private theorem thin_set {W T : Set (X 4)} {d ε : ℝ}
    (hw : MeasurableSet W) (ht : MeasurableSet T)
    (hd : 0 < d) (hs : d ≤ 1) (he : 0 ≤ ε)
    (hu : COn 2 u W)
    (hi : IntegrableOn (fun x => ‖first u x‖^2) W)
    (hr : ∀ x ∈ T, ∀ t, |t| ≤ d →
      x + shift t ∈ W ∧ (x + shift t ∈ T → |t| ≤ ε)) :
    (d/4) * sqOn T u ≤ ε * sqOn W (first u) := by
  let F := W.indicator fun x => ‖first u x‖^2
  have hF : Integrable F := (integrable_indicator_iff hw).mpr hi
  have hn (x) : 0 ≤ F x := indicator_nonneg (by intros; positivity) _
  let μ := volume.restrict (Icc 0 d)
  let B : Set (ℝ × X 4) := {p | p.2 - shift p.1 ∈ T}
  have hb : MeasurableSet B := ht.preimage
    (f := fun p : ℝ × X 4 => p.2 - shift p.1) (by unfold shift; fun_prop)
  let g := B.indicator fun p => F p.2
  have hg : Integrable g (μ.prod volume) := (hF.comp_snd μ).indicator hb
  let φ := fun p : ℝ × X 4 => (p.1, p.2 + shift p.1)
  have hp : MeasurePreserving φ (μ.prod volume) (μ.prod volume) := by
    refine (MeasurePreserving.id μ).skew_product (g := fun t x => x + shift t)
      (by unfold Function.uncurry shift; fun_prop) ?_
    exact .of_forall fun _ => (measurePreserving_add_right _ _).map_eq
  have gi : Integrable (g ∘ φ) (μ.prod volume) := (hp.integrable_comp hg.aestronglyMeasurable).mpr hg
  calc
    -- bound by average of translated densities along each thread
    _ ≤ ∫ p, (g ∘ φ) p ∂μ.prod volume := by
      rw [sqOn, ← integral_const_mul, ← integral_indicator ht, integral_prod_symm _ gi]
      refine integral_mono_of_nonneg (.of_forall ?_) gi.integral_prod_right (.of_forall ?_)
      · exact indicator_nonneg (by intros; positivity)
      intro x
      by_cases hx : x ∈ T
      · rw [indicator_of_mem hx]
        have hr' (t) (ht' : t ∈ Icc 0 d) := (hr x hx t ((abs_of_nonneg ht'.1).le.trans ht'.2)).1
        refine (thread hd hs fun t h => hu _ (hr' t h)).trans_eq ?_
        refine setIntegral_congr_fun measurableSet_Icc fun t h => ?_
        simp [g, B, F, φ, hx, hr' t h]
      · rw [indicator_of_notMem hx]
        exact integral_nonneg fun _ => indicator_nonneg (fun _ _ => hn _) _
    -- straighten by skew product
    _ = ∫ p, g p ∂μ.prod volume := by
      simp only [Function.comp_apply]
      rw [← integral_map hp.measurable.aemeasurable (f := g) _, hp.map_eq]
      rw [hp.map_eq]
      exact hg.aestronglyMeasurable
    -- a point receives contribution from a set of times of diameter ≤ ε
    _ ≤ ∫ y, ε * F y := by
      rw [integral_prod_symm _ hg]
      refine integral_mono hg.integral_prod_right (hF.const_mul _) fun y => ?_
      let S := {t | (t, y) ∈ B}
      have hm : MeasurableSet S := hb.preimage (f := fun t => (t, y)) (by fun_prop)
      rw [show (fun t => g (t, y)) = S.indicator (fun _ => F y) by rfl,
        integral_indicator hm, setIntegral_const, smul_eq_mul, measureReal_restrict_apply hm]
      refine mul_le_mul_of_nonneg_right ?_ (hn y)
      apply ENNReal.toReal_le_of_le_ofReal he
      refine (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le ?_)
      rintro t ⟨ht, h₁, h₂⟩ s ⟨hs, h₃, h₄⟩
      have hh := hr (y - shift t) ht (t-s)
        (abs_le.mpr ⟨by linarith only [h₁, h₄], by linarith only [h₂, h₃]⟩)
      rw [show y - shift t + shift (t-s) = y - shift s by unfold shift; module] at hh
      exact hh.2 hs
    _ = _ := by unfold F; rw [integral_const_mul, integral_indicator hw]; rfl

/-! ## Uniform energy -/

variable {s : Stage} {a b : LinearEq IdS} {M k d H δ ε : ℝ}

private theorem split_cost {W U : Set (X 4)} (hw : MeasurableSet W) (hm : MeasurableSet U)
    (hu : IntegrableOn (fun x => ‖u x‖^2) W)
    (ha : IntegrableOn (fun x => ‖residual a u x‖^2) W)
    (hh : ∀ x ∈ W, Fintype.card IdS * ‖a x - b x‖ ≤ H)
    (hz : ∀ x ∈ W, x ∉ U → Fintype.card IdS * ‖a x - b x‖ ≤ δ) :
    sqOn W (residual (replacePot a b) u) ≤
      2 * (sqOn W (residual a u) + (δ^2 * sqOn W u + H^2 * sqOn (W ∩ U) u)) := by
  have hi := (hu.integrable.const_mul (δ^2)).add
    ((hu.integrable.indicator hm).const_mul (H^2))
  unfold sqOn
  rw [← setIntegral_indicator hm, ← integral_const_mul, ← integral_const_mul,
    ← integral_add' (hu.integrable.const_mul _) ((hu.integrable.indicator hm).const_mul _),
    ← integral_add ha hi, ← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((ha.integrable.add hi).const_mul _)
  refine (ae_restrict_mem hw).mono fun x hx => ?_
  simp only [Pi.add_apply]
  rw [sub_eq_iff_eq_add'.mp (potential_eq ..)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans (add_sq_le.trans ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  have hp {z} (he : Fintype.card IdS * ‖a x - b x‖ ≤ z) :
      ‖potential (a x - b x) (u x)‖^2 ≤ z^2 * ‖u x‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((potential_le ..).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) _
  by_cases hy : x ∈ U
  · rw [indicator_of_mem hy]
    exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hp (hh x hx))
  · rw [indicator_of_notMem hy, mul_zero, add_zero]
    exact hp (hz x hx hy)

private theorem unit_interval
    (hd : 0 < d) (hs : d ≤ 1) (he : 0 ≤ ε)
    (hi : Invoice s (replacePot a b) M)
    (ha : ContinuousOn a s.D) (hb : ContinuousOn b s.D)
    (hr : ∀ x ∈ s.D, amber k (a x) (b x) →
      ∀ y ∈ Metric.closedBall x d, y ∈ interior s.D ∧
        (x 0 = y 0 → amber k (a y) (b y) → dist x y ≤ ε))
    (hh : ∀ x ∈ s.D, Fintype.card IdS * ‖a x - b x‖ ≤ H)
    (hz : Fintype.card IdS * k ^ (-0.02 : ℝ) ≤ δ)
    (hcut : 2 * feeExp IdS M 1 * (δ^2 + H^2 * (ε/(d/4))) ≤ 1)
    {r t : ℝ} (hlt : r ≤ t) (ht : t-r ≤ 1)
    (hu : COn 2 u (s.slab (Icc r t))) :
    eSq s.slice t u ≤ 2 * feeExp IdS M 1 * input s r t a u := by
  set C := feeExp IdS M 1
  let W := spaceTime s.slice (Icc r t)
  have hw : MeasurableSet W := measurable_spaceTime hi.stage measurableSet_Icc
  let U := interior s.D ∩ (fun x => ‖a x - b x‖) ⁻¹' Ioi (k ^ (-0.02 : ℝ))
  let T := W ∩ U
  have hopen : IsOpen U := ((ha.sub hb).norm.mono interior_subset).isOpen_inter_preimage
    isOpen_interior isOpen_Ioi
  have hm := hw.inter hopen.measurableSet
  have hc := hi.stage.compact_slab (isCompact_Icc (a := r) (b := t))
  have hsub := spaceTime_subset s (Icc r t)
  have hf : IntegrableOn (fun x => ‖first u x‖^2) W := by
    have hf : COn 1 (first u) (s.slab (Icc r t)) := fun _ h => first_reg (hu _ h)
    exact ((hf.continuousOn.norm.pow 2).integrableOn_compact hc).mono_set hsub
  -- The amber spot is thin.
  have hthin : sqOn T u ≤ ε/(d/4) * bulk s r t (first u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    refine thin_set hw hm hd hs he (fun _ hx => hu _ (hsub hx)) hf ?_
    rintro x ⟨hx, -, hu⟩ τ ht
    have hdx : dist (x + shift τ) x = |τ| := by simp [shift_norm]
    have htime : (x + shift τ) 0 = x 0 := by simp [shift_no]
    have hpatch := hr x (hsub hx).1 hu _ (hdx.trans_le ht)
    refine ⟨?_, fun hy => hdx ▸ ?_⟩
    · rw [spaceTime_slice hi.stage]
      exact ⟨hpatch.1, htime.symm ▸ (hsub hx).2⟩
    · rw [dist_comm]
      exact hpatch.2 htime.symm hy.2.2
  -- Pay for potential error in both regions.
  have hg : bulk s r t (residual (replacePot a b) u) ≤
      2 * (bulk s r t (residual a u) + (δ^2 * sqOn W u + H^2 * sqOn T u)) := by
    refine split_cost hw hopen.measurableSet
      (((hu.continuousOn.norm.pow 2).integrableOn_compact hc).mono_set hsub)
      (residual_int hi.stage isCompact_Icc hu (ha.mono fun _ hx => hx.1))
      (fun _ hx => hh _ (hsub hx).1) ?_
    intro x hx hn
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hz
    rw [spaceTime_slice hi.stage] at hx
    exact le_of_not_gt fun hg => hn ⟨hx.1, hg⟩
  have hu' : sqOn W u ≤ bulk s r t (first u) := integral_mono_of_nonneg
    (.of_forall fun _ => sq_nonneg _) hf
    (.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (first u x) none) _)
  -- Absorb.
  have hc0 : 0 < C := mul_pos (fee_pos hi.one) (Real.exp_pos _)
  have hen := hi.energy hlt hu ht
  have hn := mul_nonneg hc0.le (eSq_nonneg s.slice r u)
  have hz' := mul_le_mul_of_nonneg_right hcut (bulk_nonneg s r t (first u))
  unfold input at hen ⊢
  linear_combination hen + C*hg + 2*C*H^2*hthin + 2*C*δ^2*hu' + hz' + hn

private theorem repeat_unit (hs : s.Valid) (ha : ContinuousOn a s.D)
    (hm : 0 ≤ M)
    (h : ∀ r t : ℝ, r ≤ t → t-r ≤ 1 →
      ∀ u : TenF, COn 2 u (s.slab (Icc r t)) →
        eSq s.slice t u ≤ M * input s r t a u)
    {r t d : ℝ} (hrt : r ≤ t) (hd : t-r ≤ d) {S} :
    CostAt s a r t S (Real.exp (M * (d+1))) := by
  intro u hu _
  let b := bulk s r t (residual a u)
  have hb : 0 ≤ b := bulk_nonneg ..
  let f := fun x => eSq s.slice x u + b
  have hf (x) : 0 ≤ f x := add_nonneg (eSq_nonneg ..) hb
  have step (x y) (hx : r ≤ x) (he : x ≤ y) (hy : y ≤ t) (hd : y-x ≤ 1) :
      f y ≤ Real.exp M * f x := by
    have hsub := Icc_subset_Icc hx hy
    have hge := sqOn_mono (space_mono hsub)
      (residual_int hs isCompact_Icc hu (ha.mono fun _ hz => hz.1))
    have hl : input s x y a u ≤ f x := add_le_add le_rfl hge
    calc
      _ ≤ M * input s x y a u + b :=
        add_le_add (h _ _ he hd _ (fun _ hz => hu _ (slab_mono hsub hz))) le_rfl
      _ ≤ (M+1) * f x := by
        rw [add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hl hm)
          (le_add_of_nonneg_left (eSq_nonneg ..))
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hf _)
  have iter (n : ℕ) (y) (hy : r ≤ y) (hy' : y ≤ t) (hn : y-r ≤ n) :
      f y ≤ Real.exp (M*n) * f r := by
    induction n generalizing y with
    | zero =>
      rw [Nat.cast_zero, sub_nonpos] at hn
      rw [le_antisymm hn hy]
      simp
    | succ n ih =>
      push_cast at hn ⊢
      let x := max r (y-1)
      have hx : r ≤ x := le_max_left ..
      have he : x ≤ y := max_le hy (by linarith only)
      have hd : y-x ≤ 1 := by linarith only [show y-1 ≤ x from le_max_right ..]
      have hl : x-r ≤ n := sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith only [hn]))
      rw [mul_add M, mul_one, add_comm _ M, Real.exp_add, mul_assoc]
      exact (step x y hx he hy' hd).trans
        (mul_le_mul_of_nonneg_left (ih x hx (he.trans hy') hl) (by positivity))
  have hd0 : 0 ≤ d := (sub_nonneg.mpr hrt).trans hd
  calc
    _ ≤ f t := le_add_of_nonneg_right hb
    _ ≤ Real.exp (M * ⌈d⌉₊) * f r := iter _ _ hrt le_rfl (hd.trans (Nat.le_ceil _))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hd0).le hm)) (hf _)

private theorem tame_invoice {K : Scale} {a' : ℋ (LinearEq IdS)}
    (h : Seed K s b a')
    (ht : ∀ (x : ℋ (X 4)) z, Ev (x ∈ s.D) → Cv x z → Tame K b a' x) :
    ∃ M : ℝ, Ev (Invoice s (replacePot a' b) M) := by
  refine (Calm.collect (q := replacePot a' b) (W := s.D) ?_).imp ?_
  · intro x hx
    obtain ⟨n, z, hz, hc⟩ := h.valid.echo_cv hx
    let y : ℋ (X 4) := x + n • X.cons s.L 0
    have hy := hx.mono fun hx => (Function.Periodic.zsmul h.valid.periodic_D n x).mpr hx
    have hb : CvJet 6 b y b z := CvJet.fixed ((h.ref.reg z hz).lower (by decide)) hc
    refine ⟨_, ((ht y z hy hc).calm hb (h.ref.good z hz) ?_).shift ?_⟩
    · evt [h.ready, hy] with ha hy
      exact ⟨ha.reg _ hy, ha.good _ hy⟩
    · exact h.ready.mono fun ha => (replacePot_periodic ha.periodic h.ref.periodic).zsmul n
  · intro M hb
    evt [hb, h.ready] with hb ha
    exact ⟨hb.1, h.valid, ha.barrier⟩

end Robust

namespace Focus.Presented
open scoped Dominance
open Robust

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)}

theorem threaded (h : Presented v K p) (ho : 8 ≤ j.order) :
    BothGains j K (Pinned.eqn p) := by
  obtain ⟨M, hi⟩ := tame_invoice h.pin_seed (fun _ _ hx hc => h.pin_tame hx hc (by omega))
  obtain ⟨r, hr, ht⟩ := h.carve_thin ho
  let d := min 1 r
  have hd : 0 < d := lt_min one_pos hr
  let H : ℋ ℝ := K.val ^ (0.1 : ℝ)
  let ε : ℋ ℝ := K.val ^ (-0.5 : ℝ)
  let δ : ℋ ℝ := Fintype.card IdS * K.val ^ (-0.02 : ℝ)
  have hh : Ev (∀ x ∈ j.D.wedge,
      Fintype.card IdS * ‖Pinned.eqn p x - Pinned.eqn j.base x‖ ≤ H) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    unfold H
    dominance only [h.carve_cost hx ho]
  let C := 2 * feeExp IdS M 1
  have hcut : Ev (C * (δ^2 + H^2 * (ε/(d/4))) ≤ 1) := by
    unfold δ H ε
    dominance only
  have g (u v w : ℋ ℝ) (hrt : Ev (u ≤ v)) (hl : Ev (v ≤ u + w)) (S : ℋ (Set (X 4)))
      (hm : K.Modt (Real.exp (C * (w+1)))) : Gain K j.base.toStage (Pinned.eqn p) u v S := by
    refine Gain.mk hm ?_
    evt [hi, ht, hh, hcut, h.pin_seed.ready, hrt, hl] with hi ht hh hcut ha hrt hl
    have hc0 : 0 < feeExp IdS M 1 := mul_pos (fee_pos hi.one) (Real.exp_pos _)
    refine repeat_unit hi.stage ha.reg.continuousOn (by unfold C; positivity)
      ?_ hrt (by linarith only [hl])
    intro u v hu hl f hf
    exact unit_interval hd (min_le_left ..) (Real.rpow_nonneg K.pos.le _) hi
      ha.reg.continuousOn h.pin_seed.ref.reg.continuousOn
      (fun x hx hg y hy => ht x hx hg y (Metric.closedBall_subset_closedBall (min_le_right ..) hy))
      hh le_rfl hcut hu hl hf
  refine ⟨fun u v hrt hl => g u v _ hrt hl _ (by dominance only),
    1, one_pos, fun n u v hrt hl => g u v _ hrt hl _ ?_⟩
  refine Scale.Modt.congr (show K.Modt (K.val ^ (C*n) * Real.exp C) by dominance only) ?_
  evt []
  rw [Real.rpow_def_of_pos K.pos, ← Real.exp_add]
  ring_nf

end Focus.Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
