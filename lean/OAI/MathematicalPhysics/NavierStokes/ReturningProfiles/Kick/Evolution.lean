module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick.Statement
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.LocalTheory

/-!
# Late kicks: price estimates and local theory through jumps
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

open Set _root_.MeasureTheory
open scoped ENNReal Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

/-! ## Price estimates -/

section
local notation "α" => (1 / 8 : ℝ)

variable {d : ℝ} {v : X}

lemma order_ok : 2 ≤ (Weight.polynomial 3).order := by decide
private lemma hp3 : 2 ≤ (3 : ℝ≥0∞) := by norm_num
lemma hp4 : 2 ≤ (4 : ℝ≥0∞) := by norm_num

abbrev Split (v : X) (f : Leb 3 R3) (g : Leb 4 R3) :=
  (v : R3 → R3) =ᵐ[volume] fun x => f x + g x

lemma split_left (v : X) : Split v (v.toLp 3) 0 := by
  filter_upwards [HartleySpace.toLp_ae order_ok hp3 v, Lp.coeFn_zero R3 4 volume]
  intro x hx hz
  rw [hx, hz, Pi.zero_apply, add_zero]

private lemma split_right (v : X) : Split v 0 (v.toLp 4) := by
  filter_upwards [HartleySpace.toLp_ae order_ok hp4 v, Lp.coeFn_zero R3 3 volume]
  intro x hx hz
  rw [hx, hz, Pi.zero_apply, zero_add]

private lemma price_le (hd : 0 < d) {f g} (hs : Split v f g) :
    price d v ≤ ‖f‖ + d ^ α * ‖g‖ := by
  refine csInf_le ⟨0, ?_⟩ ⟨_, _, hs, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩
  positivity

lemma le_price {c : ℝ} (h : ∀ f g, Split v f g → c ≤ ‖f‖ + d ^ α * ‖g‖) :
    c ≤ price d v := by
  refine le_csInf ⟨_, _, _, split_left _, rfl⟩ ?_
  rintro _ ⟨_, _, hs, rfl⟩
  exact h _ _ hs

lemma price_nonneg (hd : 0 < d) (v : X) : 0 ≤ price d v :=
  le_price fun _ _ _ => by positivity

lemma price_le_min (hd : 0 < d) (v : X) :
    price d v ≤ min ‖v.toLp 3‖ (d ^ α * ‖v.toLp 4‖) :=
  le_min (by simpa using price_le hd (split_left v)) (by simpa using price_le hd (split_right v))

lemma price_continuous (hd : 0 < d) : Continuous (price d) := by
  let L : X →L[ℝ] Leb 3 R3 := HartleySpace.toLp 3
  have lip (u v : X) : price d u - price d v ≤ ‖L‖ * dist u v := by
    rw [sub_le_comm, dist_eq_norm]
    refine le_price fun f g hs => ?_
    have hs' : Split u (f + L (u - v)) g := by
      filter_upwards [hs, HartleySpace.toLp_ae order_ok hp3 (u - v), Lp.coeFn_add f (L (u - v))]
      intro x hx hL he
      change (L (u - v)) x = _ at hL
      rw [he, Pi.add_apply, hL, HartleySpace.sub_apply order_ok, hx]
      abel
    linarith only [price_le hd hs', norm_add_le f (L (u - v)), L.le_opNorm (u - v)]
  refine (LipschitzWith.of_dist_le_mul (K := ‖L‖₊) (f := price d) fun u v => ?_).continuous
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨lip u v, dist_comm u v ▸ lip v u⟩

end

namespace Plan
variable {d : ℝ} (k : Plan d)

lemma cost_le_budget (hd : 0 < d) : k.cost ≤ k.budget := by
  simp_rw [budget, Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le,
    show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num]
  refine add_le_add (Finset.sum_le_sum fun _ _ => price_le_min hd _)
    (intervalIntegral.integral_mono_on (by positivity)
      (((price_continuous hd).comp k.continuous).intervalIntegrable ..) ?_
      (fun _ _ => price_le_min hd _))
  apply Continuous.intervalIntegrable
  exact ((HartleySpace.toLp 3).continuous.comp k.continuous).norm.min
    (continuous_const.mul ((HartleySpace.toLp 4).continuous.comp k.continuous).norm)

lemma cost_nonneg (hd : 0 < d) : 0 ≤ k.cost :=
  add_nonneg (Finset.sum_nonneg fun _ _ => price_nonneg hd _)
    (intervalIntegral.integral_nonneg (by positivity)
      fun _ _ => price_nonneg hd _)

end Plan

/-! ## The smooth compact case -/

open scoped ContDiff

/-- Smooth compact jumps can be read literally. -/
lemma exists_jump {b : R3 → R3} (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ∃ x : X, (x : R3 → R3) = b :=
  HartleySpace.Test.exists_sob ⟨hs, hc⟩ 3

/-- Smooth compact spacetime forces can be read literally; smooth on
the closed window, with uniform compact spatial support. -/
lemma exists_force {T : ℝ} (hT : 0 < T) {h : ℝ → R3 → R3}
    (hs : ContDiffOn ℝ ∞ (Function.uncurry h) (Icc 0 T ×ˢ univ))
    {K} (hc : IsCompact K) (hk : ∀ t ∈ Icc 0 T, Function.support (h t) ⊆ K) :
    ∃ f : ℝ → X, Continuous f ∧ ∀ t ∈ Icc 0 T, (f t : R3 → R3) = h t := by
  -- Obtain a smooth test family on the whole line by reparametrization;
  -- then use a continuous inverse branch.
  let p s := (Real.cos s + 1) * T / 2
  have ht s : p s ∈ Icc 0 T := by
    unfold p; constructor <;> nlinarith [Real.cos_le_one s, Real.neg_one_le_cos s]
  have H : HartleySpace.TestFamily K (h ∘ p) :=
    ⟨hc, fun s => hk _ (ht s),
      hs.comp_contDiff (f := fun z : ℝ × R3 => (p z.1, z.2)) (by unfold p; fun_prop)
        (fun _ => ⟨ht _, mem_univ _⟩)⟩
  let r t := Real.arccos (2 * t / T - 1)
  have hr : Continuous r := by unfold r; fun_prop
  refine ⟨_, (H.family 3).cont.comp hr, fun t h => ?_⟩
  have he : p (r t) = t := by
    unfold p r
    rw [Real.cos_arccos]
    · field_simp; ring
    · have := h.1; exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (by positivity))
    · exact sub_le_iff_le_add.mpr ((div_le_iff₀ hT).mpr (by linarith [h.2]))
  simpa [he] using ((H.family 3).phys (r t)).coe_eq (H.smooth_x _).continuous

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

end

/-!
## Local theory through jumps

To use the Volterra API we subtract the pure step function (so trajectories
are continuous). We recover local uniqueness and the H³ continuation test.
-/

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

open Set _root_.MeasureTheory
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

/-! ## Continuity of the injection (less the jumps) -/

namespace Plan
variable {d : ℝ} (P : Plan d)

lemma flow_cont {f : ℝ → X} (hf : Continuous f) : Continuous (Function.uncurry
    (fun t s => HartleySpace.heat (max (t - s) 0) (HartleySpace.leray (f s)))) := by
  unfold Function.uncurry
  rw [← continuousOn_univ]
  refine HartleySpace.continuousOn_heat (by fun_prop) ?_ (fun _ _ => by positivity)
  exact (HartleySpace.leray.continuous.comp (hf.comp continuous_snd)).continuousOn

lemma flow_integrable (t l r : ℝ) :
    IntervalIntegrable (fun s => HartleySpace.heat (max (t - s) 0) (HartleySpace.leray (P.force s)))
      volume l r :=
  ((flow_cont P.continuous).comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..

lemma injection_cont : Continuous (P.injection - P.stepped) := by
  change Continuous (fun t => P.injection t - P.stepped t)
  simp_rw [injection, stepped, add_sub_right_comm, ← Finset.sum_sub_distrib]
  apply Continuous.add
  · refine continuous_finsetSum _ fun i _ => ?_
    let e := (P.event i).val
    let v := P.jump i
    have : Continuous fun t => HartleySpace.heat (max (t - e) 0) v := by
      rw [← continuousOn_univ]
      exact HartleySpace.continuousOn_heat (by fun_prop) continuousOn_const (fun _ _ => by positivity)
    refine (this.sub (continuous_const (y := v))).congr fun t => ?_
    change _ = (if e ≤ t then _ else _) - (if e ≤ t then _ else _)
    simp only [Pi.sub_apply]
    split_ifs with ht
    · rw [max_eq_left (sub_nonneg.mpr ht)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)), HartleySpace.heat_zero, sub_self, sub_self]
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (flow_cont P.continuous) (continuous_id.min continuous_const)

lemma leray_jump (i) : HartleySpace.leray (P.jump i) = P.jump i :=
  (HartleySpace.solenoidal_iff _).mp (P.solenoidal i)

lemma leray_injection (t) : HartleySpace.leray (P.injection t) = P.injection t := by
  rw [injection, map_add, map_sum, ← HartleySpace.leray.intervalIntegral_comp_comm (P.flow_integrable ..)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rw [HartleySpace.heat, HartleySpace.leray_heatTo (sub_nonneg.mpr h) (fun _ => le_rfl),
        P.leray_jump]
    · rw [map_zero]
  · apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [HartleySpace.heat, HartleySpace.leray_heatTo (by positivity) (fun _ => le_rfl), HartleySpace.leray_leray]

end Plan

/-! ## Volterra reduction -/
open Analysis.Volterra

/-- Positive-sign convention (to be subtracted in Duhamel). -/
@[expose] def response (τ : ℝ) (x : X) : X :=
  HartleySpace.stokes τ (HartleySpace.outer x x)

private lemma response_eq (t s : ℝ) (x : X) :
    SobolevSolution.kernel 1 t s (SobolevSolution.flux 1 0 s x) = -response (t - s) x := by
  rw [SobolevSolution.kernel_flux_zero, one_smul, one_mul]
  rfl

namespace Plan

@[expose] def feed {d : ℝ} (P : Plan d) (g : X) (t : ℝ) : X :=
  HartleySpace.heat t g + P.injection t

variable {d T t : ℝ} {P : Plan d} {g : X} {u v : ℝ → X}

lemma Solves.formula (hu : P.Solves g T u) (ht : t ∈ Icc 0 T) :
    u t = P.feed g t - ∫ s in (0 : ℝ)..t, response (t - s) (u s) :=
  hu.eqn t ht

lemma stepped_meas (P : Plan d) : StronglyMeasurable P.stepped :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ =>
    .ite measurableSet_Ici stronglyMeasurable_const stronglyMeasurable_const

lemma stepped_bound (P : Plan d) (T) : ∃ B, 0 ≤ B ∧ Bound 0 T B P.stepped := by
  refine ⟨∑ i, ‖P.jump i‖, by positivity, fun t _ => (norm_sum_le ..).trans ?_⟩
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

private lemma feed_cont (P : Plan d) (g : X) (T) :
    ContinuousOn (P.feed g - P.stepped) (Icc 0 T) := by
  change ContinuousOn (fun t => P.feed g t - P.stepped t) _
  simp_rw [feed, add_sub_assoc]
  exact (HartleySpace.continuousOn_heat continuousOn_id continuousOn_const (fun _ ht => ht.1)).add
    P.injection_cont.continuousOn

private lemma bdd (hc : ContinuousOn (u - P.stepped) (Icc 0 T)) :
    ∃ B, Bound 0 T B u := by
  obtain ⟨B, hB⟩ := (Traj.of_continuousOn hc).bdd
  obtain ⟨C, -, hC⟩ := P.stepped_bound T
  exact ⟨_, sub_add_cancel u P.stepped ▸ hB.add hC⟩

lemma feed_bound (P : Plan d) (g : X) (T) :
    ∃ B, Bound 0 T B (P.feed g) := bdd (P.feed_cont g T)

lemma Solves.bound (hu : P.Solves g T u) : ∃ B, Bound 0 T B u := bdd hu.cont

lemma injection_bounded (P : Plan d) (T) :
    ∃ B, Bound 0 T B P.injection := bdd P.injection_cont.continuousOn

lemma Solves.meas (hu : P.Solves g T u) :
    AEStronglyMeasurable u (volume.restrict (Ioo 0 T)) := by
  rw [← sub_add_cancel u P.stepped]
  exact ((hu.cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).add
    P.stepped_meas.aestronglyMeasurable

private def nonlinearity (P : Plan d) (t : ℝ) (x : X) :=
  SobolevSolution.flux 1 0 t (x + P.stepped t)

private lemma nonlin (P : Plan d) (T) :
    NonlinOn 0 T P.nonlinearity := by
  have h := SobolevSolution.lwp ℝ order_ok zero_lt_one 1
  obtain ⟨B, hb, hB⟩ := P.stepped_bound T
  intro R hR
  obtain ⟨L, hL⟩ := h.nonlinOn T (R + B) (add_nonneg hR hb)
  have hl : L ≤ L * (R + B) + L :=
    le_add_of_nonneg_left (mul_nonneg hL.nonneg (add_nonneg hR hb))
  have hr {t} (ht : t ∈ Icc 0 T) {x : X} (hx : ‖x‖ ≤ R) : ‖x + P.stepped t‖ ≤ R + B :=
    (norm_add_le ..).trans (add_le_add hx (hB ht))
  refine ⟨_, hL.nonneg.trans hl, ?_, fun _ ht => hL.bound ht (hr ht (by simpa)), ?_⟩
  · intro x
    exact h.continuous_flux.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk
        (aestronglyMeasurable_const.add P.stepped_meas.aestronglyMeasurable))
  · intro t ht x y hx hy
    refine (hL.lip ht (hr ht hx) (hr ht hy)).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

private lemma solves_iff :
    P.Solves g T u ↔
      Analysis.Volterra.Solves 0 T (SobolevSolution.kernel 1) P.nonlinearity
        (P.feed g - P.stepped) (u - P.stepped) := by
  have hp (t) :
      pic 0 (SobolevSolution.kernel 1) P.nonlinearity (P.feed g - P.stepped) (u - P.stepped) t =
        (P.feed g t - ∫ s in (0 : ℝ)..t, response (t - s) (u s)) - P.stepped t := by
    simp only [pic, duhamel, nonlinearity, Pi.sub_apply, sub_add_cancel, response_eq,
      intervalIntegral.integral_neg]
    abel
  constructor
  · intro hu
    refine ⟨.of_continuousOn hu.cont, fun t ht => ?_⟩
    rw [hp, Pi.sub_apply, hu.formula ht]
  · intro hu
    refine ⟨hu.continuousOn (SobolevSolution.kernelOn zero_lt_one le_rfl T) (P.nonlin T)
      (P.feed_cont g T), fun t ht => ?_⟩
    exact sub_left_inj.mp ((hu.eqn ht).trans (hp t))

lemma Solves.unique (hu : P.Solves g T u) (hv : P.Solves g T v) :
    EqOn u v (Icc 0 T) := by
  rw [solves_iff] at hu hv
  intro t ht
  exact sub_left_inj.mp (hu.unique (SobolevSolution.kernelOn zero_lt_one le_rfl T) (P.nonlin T) hv ht)

lemma Solves.integrable (hu : P.Solves g T u) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => response (t - s) (u s)) volume 0 t := by
  rw [solves_iff] at hu
  have := (SobolevSolution.kernelOn zero_lt_one le_rfl T).integrable_nonlin (P.nonlin T) hu.toTraj ht
  simp only [nonlinearity, Pi.sub_apply, sub_add_cancel, response_eq] at this
  change IntervalIntegrable (-(fun s => response (t - s) (u s))) volume 0 t at this
  simpa using this.neg

lemma Solves.solenoidal (hu : P.Solves g T u)
    (hg : Solenoidal g) (ht : t ∈ Icc 0 T) : Solenoidal (u t) := by
  rw [HartleySpace.solenoidal_iff] at hg ⊢
  rw [hu.formula ht, feed, map_sub, map_add, P.leray_injection,
    HartleySpace.heat, HartleySpace.leray_heatTo (ht.1) (fun _ => le_rfl), hg]
  congr 1
  refine map_integral ht.1 HartleySpace.leray (hu.integrable ht) fun s _ => ?_
  rw [response, HartleySpace.stokes, HartleySpace.stokesTo_eq, HartleySpace.leray_leray]

lemma exists_of_bound
    (h : ∃ B, ∀ t ∈ Icc 0 T, ∀ u, P.Solves g t u → ‖u t‖ ≤ B) :
    ∃ u, P.Solves g T u := by
  obtain ⟨C, -, hC⟩ := P.stepped_bound T
  obtain ⟨B, hB⟩ := h
  have of_volterra {t u} (hu : Analysis.Volterra.Solves 0 t (SobolevSolution.kernel 1)
      P.nonlinearity (P.feed g - P.stepped) u) : P.Solves g t (u + P.stepped) := by
    rwa [solves_iff, add_sub_cancel_right]
  refine ((SobolevSolution.kernelOn zero_lt_one le_rfl T).exists_of_prior (P.nonlin T)
    (.of_continuousOn (P.feed_cont g T)) ⟨B + C, ?_⟩).elim fun _ hu => ⟨_, of_volterra hu⟩
  intro t ht v hv
  have ht' := Ico_subset_Icc_self ht
  rw [← add_sub_cancel_right (v t) (P.stepped t)]
  exact (norm_sub_le ..).trans (add_le_add (hB t ht' _ (of_volterra hv)) (hC ht'))

lemma Solves.mono (hu : P.Solves g T u) (ht : t ≤ T) : P.Solves g t u :=
  ⟨hu.cont.mono (Icc_subset_Icc_right ht), fun _ hs => hu.eqn _ (Icc_subset_Icc_right ht hs)⟩

end Plan

/-!
## The piecewise strong convention

Restart formula including jumps in (restart time, current time]. Thus
also the local mild equation between jumps, with jump condition. For the
unforced tail after d/2 we directly recover the original strong solution
in physical variables.
-/

namespace Plan

@[expose] def quiet (d : ℝ) : Plan d where
  n := 0
  event := Fin.elim0
  jump := Fin.elim0
  solenoidal := fun i => Fin.elim0 i
  force := fun _ => 0
  continuous := continuous_const

variable {d T l t : ℝ} {P : Plan d} {u : ℝ → X} {g : X}

lemma stepped_quiet (d : ℝ) : (quiet d).stepped = 0 := by
  funext t
  exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

lemma injection_quiet (d t) : (quiet d).injection t = 0 := by
  simp [injection, quiet]
  exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

lemma quiet_iff : (quiet d).Solves g T u ↔ SobolevSolution.Solves 1 1 g T u := by
  have hs : (quiet d).stepped = 0 := stepped_quiet d
  have hn : (quiet d).nonlinearity = SobolevSolution.flux 1 0 := by
    funext; simp [nonlinearity, hs]
  have hf : (quiet d).feed g = SobolevSolution.free 1 g := by
    funext; simp [feed, injection_quiet, SobolevSolution.free]
  rw [solves_iff, hs, sub_zero, sub_zero, hn, hf]

/-! ## Restart through jumps -/

private lemma split_integral {f g : ℝ → X} {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    (hf : IntervalIntegrable f volume 0 b) (hg : IntervalIntegrable g volume 0 c)
    {L : X →L[ℝ] X} (h : ∀ s ∈ Ioo 0 b, L (f s) = g s) :
    ∫ s in (0 : ℝ)..c, g s = (L (∫ s in (0 : ℝ)..b, f s)) + ∫ s in b..c, g s := by
  have hm : b ∈ uIcc 0 c := mem_uIcc.mpr (.inl ⟨hb, hbc⟩)
  rw [Analysis.Volterra.map_integral hb L hf h]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hm))
    (hg.mono_set (uIcc_subset_uIcc hm right_mem_uIcc))).symm

@[expose] def received (P : Plan d) (l t : ℝ) : X :=
  (∑ i, if (P.event i).val ∈ Ioc l t then
    HartleySpace.heat (t - (P.event i).val) (P.jump i) else 0) +
  ∫ s in min l (d / 2)..min t (d / 2), HartleySpace.heat (max (t - s) 0) (HartleySpace.leray (P.force s))

private lemma split_injection (P : Plan d) (hd : 0 < d) (hl : 0 ≤ l) (hlt : l ≤ t) :
    P.injection t = HartleySpace.heat (t - l) (P.injection l) + P.received l t := by
  have hgap := (sub_nonneg.mpr hlt)
  rw [injection, injection, received, map_add, map_sum, add_add_add_comm,
    ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : (P.event i).val ≤ l
    · rw [ite_eq_left (h.trans hlt), ite_eq_left h, ite_eq_right (fun he => he.1.not_ge h), add_zero,
        ← HartleySpace.heat_add hgap (sub_nonneg.mpr h),
        sub_add_sub_cancel]
    · rw [ite_eq_right h, map_zero, zero_add]
      simp [lt_of_not_ge h]
  · refine split_integral (le_min hl (by positivity)) (min_le_min_right _ hlt)
      (P.flow_integrable ..) (P.flow_integrable ..) ?_
    intro s hs
    have hsl := (lt_min_iff.mp hs.2).1.le
    rw [max_eq_left (sub_nonneg.mpr hsl), max_eq_left (sub_nonneg.mpr (hsl.trans hlt)),
      ← HartleySpace.heat_add hgap (sub_nonneg.mpr hsl), sub_add_sub_cancel]

lemma Solves.restart (hd : 0 < d) (hu : P.Solves g T u)
    (hl : 0 ≤ l) (hlt : l ≤ t) (ht : t ≤ T) :
    u t = HartleySpace.heat (t - l) (u l) + P.received l t -
      ∫ s in l..t, response (t - s) (u s) := by
  have hgap := (sub_nonneg.mpr hlt)
  have hL (s) (hs : s ∈ Ioo 0 l) :
      HartleySpace.heat (t - l) (response (l - s) (u s)) = response (t - s) (u s) := by
    rw [response, response,
      ← HartleySpace.stokes_add hgap (sub_pos.mpr hs.2), sub_add_sub_cancel]
  have hl' : l ∈ Icc 0 T := ⟨hl, hlt.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hl.trans hlt, ht⟩
  rw [hu.formula ht', hu.formula hl', feed, feed,
    split_integral hl hlt (hu.integrable hl') (hu.integrable ht') hL,
    split_injection P hd hl hlt, map_sub, map_add,
    ← HartleySpace.heat_add hgap hl, sub_add_cancel]
  abel

lemma Solves.initial (hd : 0 < d) (hu : P.Solves g T u) (hT : 0 ≤ T) :
    u 0 = g + P.stepped 0 := by
  rw [hu.formula ⟨le_rfl, hT⟩, intervalIntegral.integral_same, sub_zero, feed,
    HartleySpace.heat_zero, injection, min_eq_left (by positivity), intervalIntegral.integral_same,
    add_zero, stepped]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [le_antisymm h (P.event i).property.1, sub_self, HartleySpace.heat_zero]
  · rfl

private lemma received_zero (P : Plan d) (hl : d / 2 ≤ l) (hlt : l ≤ t) :
    P.received l t = 0 := by
  rw [received, min_eq_right hl, min_eq_right (hl.trans hlt), intervalIntegral.integral_same,
    add_zero]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right
    (fun h => h.1.not_ge ((P.event i).property.2.trans hl))

lemma Solves.tail (hd : 0 < d) (hu : P.Solves g T u) (hl : d / 2 ≤ l) :
    SobolevSolution.Solves 1 1 (u l) (T - l) (fun s => u (l + s)) := by
  have hl0 : 0 ≤ l := by linarith
  have hm {s} (hs : s ∈ Icc 0 (T - l)) : l + s ∈ Icc 0 T :=
    ⟨add_nonneg hl0 hs.1, le_sub_iff_add_le'.mp hs.2⟩
  refine (quiet_iff (d := d)).mp ⟨?_, ?_⟩
  · have : (quiet d).stepped = 0 := stepped_quiet d
    rw [this, sub_zero]
    refine ((hu.cont.comp (continuousOn_const.add continuousOn_id) (fun _ => hm)).add
      (continuousOn_const (c := ∑ i, P.jump i))).congr fun s hs => ?_
    have he : P.stepped (l + s) = ∑ i, P.jump i := Finset.sum_congr rfl fun i _ =>
      ite_eq_left (((P.event i).property.2.trans hl).trans (le_add_of_nonneg_right hs.1))
    change u _ = u (l + s) - P.stepped (l + s) + _
    rw [he, sub_add_cancel]
  · intro t ht
    have hlt := show l ≤ l + t from le_add_of_nonneg_right ht.1
    change u (l + t) = _ + _ - ∫ s in (0 : ℝ)..t, response (t - s) (u (l + s))
    rw [injection_quiet, add_zero, hu.restart hd hl0 hlt (hm ht).2,
      received_zero P hl hlt, add_zero, add_sub_cancel_left]
    congr 1
    simpa using (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t)
      (fun s => response (l + t - s) (u s)) l).symm

end Plan
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick
