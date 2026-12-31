module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.Core
public import OAI.MathematicalPhysics.NewtonianGravity.Two.QA

import OAI.MathematicalPhysics.NewtonianGravity.Two.Watson.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The backward construction on sector and disk

The main results are `Patch.qa` (quasianalyticity assuming the disk
hypothesis `Model.Disk` isolated for W4) and `Patch.InSector.agrees` (matching solutions).

## Backward integration along a finite arc

Use the weighted norm from W3 (here implicit in the variable `y`; see `Model`).
We give the basic estimates, including comparison with approximate solutions.
Then do the holomorphic backward solve by Picard iteration.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.Patch

open scoped CB OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {M B : Type} [CB M] [CB B] {S : Model M B}

@[expose] public section

variable (P : Patch S)

/-- The error in unscaled variables. -/
def uns (x : ℂ × M) (y : ℝ → V B) (t : ℝ) := scale (P.d x t) (y t)

/-- Evolution with given RHS, at a point in a set of times. -/
def Step (x : ℂ × M) (y : ℝ → V B) (I : Set ℝ) (t : ℝ) (z : V B) : Prop :=
  HasDerivWithinAt (P.uns x y) (scale (P.d x t) (P.v x t • z)) I t

/-- The ball used for Picard iteration. -/
private structure Small (y : ℝ → V B) (I : Set ℝ) : Prop where
  cont : ContinuousOn y I
  bound : ∀ t ∈ I, ‖y t‖ ≤ P.r

/-- Approximate solution. -/
private structure Approx (x : ℂ × M) (y : ℝ → V B) (I : Set ℝ) (ε : ℝ) : Prop
    extends P.Small y I where
  step : ∀ t ∈ I, ∃ z, P.Step x y I t z ∧ dist z (P.g x t (y t)) ≤ ε

end

variable {P : Patch S} {x : ℂ × M} {s t T : ℝ}
  {I J : Set ℝ} {y y' : ℝ → V B} {z z' : V B} {C ε ε' : ℝ}

private lemma Step.mono (h : P.Step x y I t z) (hj : J ⊆ I) : P.Step x y J t z :=
  HasDerivWithinAt.mono h hj

private lemma Step.sub (h : P.Step x y I t z) (h' : P.Step x y' I t z') :
    P.Step x (y - y') I t (z - z') := by
  unfold Step
  have he : P.uns x (y - y') = P.uns x y - P.uns x y' := funext fun _ => map_sub _ _ _
  rw [he, smul_sub, map_sub]
  exact HasDerivWithinAt.sub h h'

private lemma step_const (b : B) : P.Step x (fun _ => (0, b)) I t 0 := by
  have he : P.uns x (fun _ => (0, b)) = fun _ => (0, b) := funext fun _ => scale_zero _ _
  rw [Step, he, smul_zero, map_zero]
  exact hasDerivWithinAt_const ..

private lemma Approx.mono (h : P.Approx x y I ε) (hj : J ⊆ I) : P.Approx x y J ε := by
  refine ⟨⟨h.cont.mono hj, fun _ ht => h.bound _ (hj ht)⟩, fun t ht => ?_⟩
  obtain ⟨z, hz, hε⟩ := h.step t (hj ht)
  exact ⟨z, hz.mono hj, hε⟩

private lemma Valid.p_re (h : P.Valid x t) : (P.p x t).re ∈ Ioc 0 P.c := h.re

/-! ### The weighted estimate -/

/-- A backward estimate on `[s, T]`. Freeze the scaling at `s`. Putting the
inverse scaling through the equation costs nothing (`scale_pair_norm`).
Then compare derivative to a multiple of the drift. -/
private lemma backward (hT : P.Valid x T) (hs : s ∈ Icc 0 T)
    (h : ∀ t ∈ Icc s T, ∃ z, P.Step x y (Icc s T) t z ∧ ‖z‖ ≤ C) :
    ‖y s‖ ≤ ‖y T‖ + 10 * C * ((P.p x s).re - (P.p x T).re) := by
  let A : V B →L[ℝ] V B := (scale (P.d x s)⁻¹).restrictScalars ℝ
  have mv : ‖A (P.uns x y T) - A (P.uns x y s)‖ ≤
      -(10 * C) * (P.p x T).re - -(10 * C) * (P.p x s).re := by
    refine variation (f := A ∘ P.uns x y) (g := fun t => -(10 * C) * (P.p x t).re) hs.2
      (fun t ht => ?_)
    obtain ⟨z, hz, hC⟩ := h t ht
    have vt := hT.mono (show t ∈ Icc 0 T from ⟨hs.1.trans ht.1, ht.2⟩)
    refine ⟨_, _, A.hasFDerivAt.comp_hasDerivWithinAt t hz,
      ((deriv_re vt.deriv_p).const_mul _).hasDerivWithinAt, ?_⟩
    refine (scale_pair_norm (vt.d_mono ⟨hs.1, ht.1⟩) _).trans ?_
    have hd : ‖P.v x t‖ ≤ 10 * -(P.v x t).re := vt.drift
    est [hd, hC]
  have h0 : A (P.uns x y s) = y s := (scale_inv (hT.mono hs).d_ne _).1
  have ht : ‖A (P.uns x y T)‖ ≤ ‖y T‖ := scale_pair_norm (hT.d_mono hs) _
  rw [h0] at mv
  est [ht, mv]

private lemma coarse (hT : P.Valid x T) (hs : s ∈ Icc 0 T) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc s T, ∃ z, P.Step x y (Icc s T) t z ∧ ‖z‖ ≤ P.L * C) :
    ‖y s‖ ≤ ‖y T‖ + P.r * C / 4 := by
  refine (backward hT hs h).trans ?_
  est [P.small, P.L_ge, hC, hT.p_re.1, (hT.mono hs).p_re.2]

private lemma compare (hT : P.Valid x T) (hs : s ∈ Icc 0 T) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc s T, ∃ z z', P.Step x y (Icc s T) t z ∧
      P.Step x y' (Icc s T) t z' ∧ dist z z' ≤ P.L * C) :
    dist (y s) (y' s) ≤ dist (y T) (y' T) + C / 4 := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (coarse (y := y - y') hT hs hC ?_).trans (by simp only [Pi.sub_apply]; est [P.r_le, hC])
  intro t ht
  obtain ⟨z, z', hz, hz', hC⟩ := h t ht
  exact ⟨_, hz.sub hz', by rwa [← dist_eq_norm]⟩

/-- Continuous dependence estimate. -/
private lemma Approx.compare (hT : P.Valid x T) (hs : s ∈ Icc 0 T)
    (h : P.Approx x y (Icc s T) ε) (h' : P.Approx x y' (Icc s T) ε') :
    dist (y s) (y' s) ≤ 2 * dist (y T) (y' T) + (ε + ε') / 3 := by
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.2)
    (continuous_dist.comp_continuousOn (h.cont.prodMk h'.cont))
  have he := (h.step r hr).choose_spec.2
  have he' := (h'.step r hr).choose_spec.2
  have hε : 0 ≤ ε := dist_nonneg.trans he
  have hε' : 0 ≤ ε' := dist_nonneg.trans he'
  suffices dist (y r) (y' r) ≤ dist (y T) (y' T) + (dist (y r) (y' r) + (ε + ε')) / 4 by
    refine (hmax (left_mem_Icc.mpr hs.2)).trans ?_
    change dist (y r) (y' r) ≤ _
    est [this]
  have sub := Icc_subset_Icc_left (b := T) hr.1
  refine Patch.compare hT ⟨hs.1.trans hr.1, hr.2⟩ (by positivity) (fun t ht => ?_)
  obtain ⟨z, hz, hd⟩ := h.step t (sub ht)
  obtain ⟨z', hz', hd'⟩ := h'.step t (sub ht)
  have vt := hT.mono (show t ∈ Icc 0 T from ⟨hs.1.trans (sub ht).1, ht.2⟩)
  have lip := vt.g_lip (h.bound t (sub ht)) (h'.bound t (sub ht))
  refine ⟨_, _, hz.mono sub, hz'.mono sub, ?_⟩
  have hm : dist (y t) (y' t) ≤ dist (y r) (y' r) := hmax (sub ht)
  est [lip, hm, hd, hd', P.L_ge,
    dist_triangle4 z (P.g x t (y t)) (P.g x t (y' t)) z', dist_comm (P.g x t (y' t)) z']

private lemma Approx.step_zero (h : P.Approx x y I 0) (t : ℝ) (ht : t ∈ I) :
    P.Step x y I t (P.g x t (y t)) := by
  obtain ⟨z, hz, hd⟩ := h.step t ht
  rwa [← dist_le_zero.mp hd]

/-- Tail bound with zero terminal action offset. -/
private lemma Approx.tail (hT : P.Valid x T) (hs : s ∈ Icc 0 T)
    (h : P.Approx x y (Icc s T) 0) {b : B} (hb : y T = (0, b)) :
    dist (y s) (0, b) ≤ 10 * P.L * ((P.p x s).re - (P.p x T).re) := by
  have bd := backward (y := y - fun _ => (0, b)) (C := P.L) hT hs (fun t ht => by
    refine ⟨_, (h.step_zero t ht).sub (step_const b), ?_⟩
    rw [sub_zero]
    exact (hT.mono ⟨hs.1.trans ht.1, ht.2⟩).g_bound (h.bound t ht))
  simpa only [dist_eq_norm, Pi.sub_apply, hb, sub_self, norm_zero, zero_add] using bd

private lemma boot_rev {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (ht : f t ≤ C)
    (h : ∀ r ∈ Icc s t, (∀ u ∈ Icc r t, f u ≤ C) → f r < C) :
    ∀ r ∈ Icc s t, f r ≤ C := by
  have hb : ∀ r ∈ Icc (-t) (-s), f (-r) ≤ C := by
    refine bootstrap (f := fun r => f (-r)) (hf.comp continuous_neg.continuousOn
      (fun _ hr => ⟨le_neg.mp hr.2, neg_le.mp hr.1⟩)) (by simpa) ?_
    intro r hr hi
    refine h _ ⟨le_neg.mp hr.2, neg_le.mp hr.1⟩ (fun u hu => ?_)
    simpa using hi (-u) ⟨neg_le_neg hu.2, neg_le.mp hu.1⟩
  intro r hr
  simpa using hb (-r) ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩

/-- Bootstrap a conditional equation backwards. -/
private lemma of_solution (hT : P.Valid x T) (hy : ContinuousOn y (Icc 0 T))
    (hb : ‖y T‖ ≤ P.r / 2)
    (h : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ P.r → P.Step x y (Icc 0 T) t (P.g x t (y t))) :
    P.Approx x y (Icc 0 T) 0 := by
  have bound : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ P.r := by
    refine boot_rev hy.norm (by est [hb]) (fun t ht hi => ?_)
    refine (coarse (y := y) hT ht zero_le_one ?_).trans_lt (by est [hb, P.r_pos])
    intro u hu
    have sub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
    exact ⟨_, (h u (sub hu) (hi u hu)).mono sub, by
      simpa using (hT.mono (sub hu)).g_bound (hi u hu)⟩
  exact ⟨⟨hy, bound⟩, fun t ht => ⟨_, h t ht (bound t ht), (dist_self _).le⟩⟩

/-! ### Picard iteration -/

private lemma subinterval (h : s ∈ Icc 0 T) : uIcc T s ⊆ Icc 0 T := by
  rw [uIcc_of_ge h.2]
  exact Icc_subset_Icc_left h.1

private lemma primitive {E : Type} [CB E] {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∫ t in T..u, f t) (f s) (Icc 0 T) s := by
  let g := IccExtend (hs.1.trans hs.2) ((Icc 0 T).domRestrict f)
  have hg : Continuous g := hf.domRestrict.comp continuous_projIcc
  have ge (u : ℝ) (hu : u ∈ Icc 0 T) : g u = f u := IccExtend_of_mem _ _ hu
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable T s)
    (hg.stronglyMeasurableAtFilter ..) hg.continuousAt
  rw [← ge s hs]
  refine hd.hasDerivWithinAt.congr_of_mem (fun u hu => ?_) hs
  exact intervalIntegral.integral_congr (fun t ht => (ge t (subinterval hu ht)).symm)

section

variable (P) (x) (T) (b : V B)

private def rhs (y : ℝ → V B) (t : ℝ) :=
  scale (P.d x t) (P.v x t • P.g x t (y t))

private def pic (y : ℝ → V B) (s : ℝ) :=
  scale (P.d x s)⁻¹ (scale (P.d x T) b + ∫ t in T..s, P.rhs x y t)

private def iter (n : ℕ) := (P.pic x T b)^[n] 0

/-- The backward solve with terminal value `b` at `T`. -/
private def solve (s : ℝ) := limUnder atTop fun n => P.iter x T b n s

end

private lemma scale_cont {f : ℝ → ℂ}
    (hf : ContinuousWithinAt f I t) (hy : ContinuousWithinAt y I t) :
    ContinuousWithinAt (fun t => scale (f t) (y t)) I t :=
  (hf.mul hy.fst).prodMk hy.snd

private lemma rhs_cont (h : P.Valid x T) (hy : P.Small y (Icc 0 T)) :
    ContinuousOn (P.rhs x y) (Icc 0 T) := by
  intro t ht
  have vt := h.mono ht
  unfold rhs
  exact scale_cont vt.d_cont.continuousWithinAt
    (vt.v_cont.continuousWithinAt.smul (vt.g_cont (hy.cont _ ht) (hy.bound _ ht)))

private lemma rhs_bound (h : P.Valid x t) (hy : ‖y t‖ ≤ P.r) :
    ‖P.rhs x y t‖ ≤ (2 * S.a) * P.L := by
  refine (scale_norm h.d_le _).trans ?_
  rw [norm_smul]
  exact mul_le_mul h.v_le (h.g_bound hy) (norm_nonneg _) (by est [S.pos])

variable {b : V B}

private lemma pic_step (h : P.Valid x T) (hy : P.Small y (Icc 0 T)) (hs : s ∈ Icc 0 T) :
    P.Step x (P.pic x T b y) (Icc 0 T) s (P.g x s (y s)) := by
  have hd := (primitive (rhs_cont h hy) hs).const_add (scale (P.d x T) b)
  exact hd.congr_of_mem (fun u hu => (scale_inv (h.mono hu).d_ne _).2) hs

private lemma pic_end (h : P.Valid x T) : P.pic x T b y T = b := by
  rw [pic, intervalIntegral.integral_same, add_zero]
  exact (scale_inv h.d_ne _).1

private lemma pic_small (h : P.Valid x T) (hb : ‖b‖ ≤ P.r / 2) (hy : P.Small y (Icc 0 T)) :
    P.Small (P.pic x T b y) (Icc 0 T) := by
  constructor
  · intro t ht
    have vt := h.mono ht
    exact scale_cont (vt.d_cont.inv₀ vt.d_ne).continuousWithinAt
      (continuousWithinAt_const.add (primitive (rhs_cont h hy) ht).continuousWithinAt)
  · intro t ht
    refine (coarse h ht zero_le_one ?_).trans ?_
    · intro u hu
      have sub := Icc_subset_Icc_left (b := T) ht.1
      have vu := h.mono (sub hu)
      exact ⟨_, (pic_step h hy (sub hu)).mono sub,
        (vu.g_bound (hy.bound _ (sub hu))).trans (mul_one _).ge⟩
    rw [pic_end h]
    est [hb]

private lemma contract (h : P.Valid x T)
    (hy : P.Small y (Icc 0 T)) (hy' : P.Small y' (Icc 0 T)) (hC : 0 ≤ C)
    (hd : ∀ t ∈ Icc 0 T, dist (y t) (y' t) ≤ C) :
    ∀ t ∈ Icc 0 T, dist (P.pic x T b y t) (P.pic x T b y' t) ≤ C / 4 := by
  intro t ht
  refine (compare h ht hC ?_).trans ?_
  · intro u hu
    have sub := Icc_subset_Icc_left (b := T) ht.1
    have h0 := sub hu
    exact ⟨_, _, (pic_step h hy h0).mono sub, (pic_step h hy' h0).mono sub,
      ((h.mono h0).g_lip (hy.bound u h0) (hy'.bound u h0)).trans
        (mul_le_mul_of_nonneg_left (hd u h0) P.L_pos.le)⟩
  rw [pic_end h, pic_end h, dist_self, zero_add]

private lemma iter_succ (n : ℕ) : P.iter x T b (n + 1) = P.pic x T b (P.iter x T b n) :=
  Function.iterate_succ_apply' ..

private lemma iter_small (h : P.Valid x T) (hb : ‖b‖ ≤ P.r / 2) (n : ℕ) :
    P.Small (P.iter x T b n) (Icc 0 T) := by
  induction n with
  | zero => exact ⟨continuousOn_const, fun _ _ => (norm_zero).trans_le P.r_pos.le⟩
  | succ n ih =>
    rw [iter_succ]
    exact pic_small h hb ih

private lemma rate : Tendsto (fun n : ℕ => (4⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma error (h : P.Valid x T) (hb : ‖b‖ ≤ P.r / 2) (ht : t ∈ Icc 0 T) (n : ℕ) :
    dist (P.solve x T b t) (P.iter x T b n t) ≤ (4⁻¹ : ℝ) ^ n := by
  have key {m n : ℕ} (hm : n ≤ m) :
      ∀ t ∈ Icc 0 T, dist (P.iter x T b m t) (P.iter x T b n t) ≤ (4⁻¹ : ℝ) ^ n := by
    induction n generalizing m with
    | zero =>
      intro s hs
      change dist _ 0 ≤ _
      rw [dist_zero_right, pow_zero]
      exact ((iter_small h hb m).bound _ hs).trans P.r_le
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [iter_succ, iter_succ, pow_succ, ← div_eq_mul_inv]
        exact contract h (iter_small h hb _) (iter_small h hb _) (by positivity)
          (ih (Nat.le_of_succ_le_succ hm))
  have hc : CauchySeq (fun n => P.iter x T b n t) := by
    refine Metric.cauchySeq_iff'.mpr (fun _ he => ?_)
    obtain ⟨N, hN⟩ := (rate.eventually (gt_mem_nhds he)).exists
    exact ⟨N, fun _ hm => (key hm t ht).trans_lt hN⟩
  have lim := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  refine le_of_tendsto (lim.dist tendsto_const_nhds) ?_
  exact (eventually_ge_atTop n).mono (fun _ hm => key hm t ht)

private lemma unif (h : P.Valid x T) (hb : ‖b‖ ≤ P.r / 2) :
    TendstoUniformlyOn (P.iter x T b) (P.solve x T b) atTop (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun _ he => ?_)
  filter_upwards [rate.eventually (gt_mem_nhds he)] with n hn t ht using
    (error h hb ht n).trans_lt hn

private lemma solve_small (h : P.Valid x T) (hb : ‖b‖ ≤ P.r / 2) :
    P.Small (P.solve x T b) (Icc 0 T) :=
  ⟨(unif h hb).continuousOn (Frequently.of_forall fun n => (iter_small h hb n).cont),
    fun _ ht => le_of_tendsto ((unif h hb).tendsto_at ht).norm
      (Eventually.of_forall fun n => (iter_small h hb n).bound _ ht)⟩

private lemma fixed (h : P.Valid x T) (hb : ‖b‖ ≤ P.r / 2) (ht : t ∈ Icc 0 T) :
    P.solve x T b t = P.pic x T b (P.solve x T b) t := by
  symm
  apply dist_le_zero.mp
  have lim := ((unif h hb).tendsto_at ht).comp (tendsto_add_atTop_nat 1)
  have rate' : Tendsto (fun n : ℕ => (4⁻¹ : ℝ) ^ n / 4) atTop (𝓝 0) := by
    simpa using rate.div_const 4
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.dist lim) rate'
    (Eventually.of_forall fun n => ?_)
  change dist _ (P.iter x T b (n + 1) t) ≤ _
  rw [iter_succ]
  exact contract h (solve_small h hb) (iter_small h hb n) (by positivity)
    (fun _ ht => error h hb ht n) _ ht

private lemma solves (h : P.Valid x T) (hb : ‖b‖ ≤ P.r / 2) :
    P.Approx x (P.solve x T b) (Icc 0 T) 0 ∧ P.solve x T b T = b := by
  have hy := solve_small h hb
  refine ⟨⟨hy, fun t ht => ⟨_, ?_, (dist_self _).le⟩⟩,
    (fixed h hb (right_mem_Icc.mpr h.time)).trans (pic_end h)⟩
  exact HasDerivWithinAt.congr_of_mem (pic_step (b := b) h hy ht)
    (fun s hs => congrArg (scale (P.d x s)) (fixed h hb hs)) ht

/-! ### Holomorphic dependence (allows an analytic terminal value) -/

-- Like `AnalyticOnNhd.intervalIntegral` but using separate continuity and a bound.
private lemma integral {E F : Type} [CB E] [CB F] {U : Set E} (hU : IsOpen U)
    {f : E → ℝ → F} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ x ∈ U, ContinuousOn (f x) (uIcc T s))
    (hb : ∀ x ∈ U, ∀ t ∈ uIcc T s, ‖f x t‖ ≤ C)
    (ha : ∀ x ∈ U, ∀ t ∈ uIcc T s, AnalyticAt ℂ (fun x => f x t) x) :
    AnalyticOnNhd ℂ (fun x => ∫ t in T..s, f x t) U := by
  have : CompactSpace (uIcc T s) := by unfold uIcc; infer_instance
  let g (x : E) := ContinuousMap.mkD ((uIcc T s).domRestrict (f x)) 0
  have ge x hx (t : uIcc T s) : g x t = f x t :=
    ContinuousMap.mkD_apply_of_continuous (hc x hx).domRestrict
  have hg : AnalyticOnNhd ℂ g U := by
    refine AnalyticOnNhd.of_eval hU ?_ ?_
    · intro x hx
      refine ⟨C, ?_⟩
      filter_upwards [hU.eventually_mem hx] with y hy
      refine (ContinuousMap.norm_le _ hC).mpr (fun t => ?_)
      rw [ge y hy]
      exact hb y hy t t.2
    · intro t
      exact DifferentiableOn.congr
        (fun x hx => (ha x hx t t.2).differentiableAt.differentiableWithinAt)
        (fun x hx => ge x hx t)
  obtain ⟨L, hL⟩ := OAI.MathematicalPhysics.NewtonianGravity.Gateaux.exists_intervalIntegral (F := F)
    ℂ T s
  exact AnalyticOnNhd.congr hU (f := L ∘ g) (fun x hx => (L.analyticAt _).comp (hg x hx))
    (fun x hx => hL _ _ (ge x hx))

variable {E : Type} [CB E]

private lemma rhs_hol (h : P.Valid x t) {y : V B} (hy : ‖y‖ ≤ P.r) :
    AnalyticAt ℂ (fun u => scale (P.d u.1 t) (P.v u.1 t • P.g u.1 t u.2)) (x, y) := by
  simp only [scale_apply]
  cd [h.hol_d, h.hol_v, h.hol_g hy]

private lemma sc_hol {d : E → ℂ} {z : E → V B} {u : E}
    (hd : AnalyticAt ℂ d u) (hz : AnalyticAt ℂ z u) :
    AnalyticAt ℂ (fun u => scale (d u) (z u)) u := by
  simp only [scale_apply]
  cd [hd, hz]

private lemma solve_analytic {X : E → ℂ × M} {b : E → V B} {ξ : E}
    (hX : AnalyticAt ℂ X ξ) (hb : AnalyticAt ℂ b ξ)
    (hv : ∀ᶠ u in 𝓝 ξ, P.Valid (X u) T ∧ ‖b u‖ ≤ P.r / 2) (ht : t ∈ Icc 0 T) :
    AnalyticAt ℂ (fun u => P.solve (X u) T (b u) t) ξ := by
  obtain ⟨U, h, hU, hξ⟩ := _root_.eventually_nhds_iff.mp
    (hv.and (hX.eventually_analyticAt.and hb.eventually_analyticAt))
  have v u hu := (h u hu).1.1
  let y n u := P.iter (X u) T (b u) n
  have hy n u (hu : u ∈ U) : P.Small (y n u) (Icc 0 T) :=
    iter_small (v u hu) (h u hu).1.2 n
  have ha (n : ℕ) : ∀ t ∈ Icc 0 T, AnalyticOnNhd ℂ (fun u => y n u t) U := by
    induction n with
    | zero => exact fun _ _ _ _ => analyticAt_const
    | succ n ih =>
      intro t ht u hu
      let f u := P.rhs (X u) (y n u)
      have hi : AnalyticAt ℂ (fun u => ∫ t' in T..t, f u t') u := by
        refine integral hU (C := (2 * S.a) * P.L) (by est [S.pos, P.L_pos]) ?_ ?_ ?_ u hu
        · exact fun r hr => (rhs_cont (v r hr) (hy n r hr)).mono (subinterval ht)
        · exact fun r hr _ hs => rhs_bound ((v r hr).mono (subinterval ht hs))
            ((hy n r hr).bound _ (subinterval ht hs))
        · intro r hr s hs
          have hs := subinterval ht hs
          have hh := (rhs_hol ((v r hr).mono hs) ((hy n r hr).bound _ hs)).fun_comp_of_eq
            ((h r hr).2.1.prod (ih s hs r hr)) rfl
          exact hh
      simp only [y, iter_succ]
      have hd s hs : AnalyticAt ℂ (fun u => P.d (X u) s) u :=
        ((v u hu).mono hs).hol_d.fun_comp (h u hu).2.1
      have hh := sc_hol ((hd t ht).inv ((v u hu).mono ht).d_ne)
        ((sc_hol (hd T ⟨(v u hu).time, le_rfl⟩) (h u hu).2.2).fun_add hi)
      exact hh
  have lim : TendstoUniformlyOn (fun n u => y n u t)
      (fun u => P.solve (X u) T (b u) t) atTop U := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun _ he => ?_)
    filter_upwards [rate.eventually (gt_mem_nhds he)] with n hn u hu using
      (error (v u hu) (h u hu).1.2 ht n).trans_lt hn
  exact TendstoLocallyUniformlyOn.analyticOnNhd lim.tendstoLocallyUniformlyOn
    (Eventually.of_forall fun n => (ha n t ht).differentiableOn) hU ξ hξ

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.Patch

end

/-!
## Quasianalyticity of the cut value: reduction to the disk problem

* On a sector, construct the cut value by finite backward solves in the limit
  as terminal time → ∞. (Not needing construction of a whole trajectory.)
* Reduce the disk estimates to an approximate solution near infinity:
  see `Model.Disk`. Splice at time comparable to `ρ^{-3}` as in W4.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

open scoped CB OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {M B : Type} [CB M] [CB B]

namespace Patch

variable {S : Model M B}

section
variable (P : Patch S)

private def endAt (x : ℂ × M) (b : B) (T : ℝ) : V B :=
  P.solve x T (0, b) 0

/-- Predicted value of `y` at the cut (`t=0`). -/
public def forecast (x : ℂ × M) (b : B) : V B := limUnder atTop (P.endAt x b)

public structure InSector (x : ℂ × M) (b : B) : Prop where
  speed : ‖x.1‖ ≤ P.c / 10
  cone : 5 / 6 * ‖x.1‖ ≤ x.1.re
  aux : ‖x.2‖ ≤ P.r
  target : ‖b‖ ≤ P.r / 2

end

variable {P : Patch S} {x : ℂ × M} {b : B} {s t T ε : ℝ}

private lemma norm (hw : ‖x.1‖ ≤ P.c / 10) (hm : ‖x.2‖ ≤ P.r) : ‖x‖ ≤ P.r :=
  max_le (by est [hw, P.L_ge, P.c_pos, P.small]) hm

namespace InSector

public lemma valid (h : P.InSector x b) (ht : 0 ≤ t) : P.Valid x t :=
  let hx := norm h.speed h.aux
  ⟨⟨S.pos, P.c_pos, P.near x hx, h.speed, ht, .inl h.cone⟩, hx⟩

private lemma bd (h : P.InSector x b) : ‖((0 : ℂ), b)‖ ≤ P.r / 2 := by
  simpa [Prod.norm_mk] using h.target

private lemma end_compare (h : P.InSector x b) (hs : s ∈ Icc 0 t) :
    dist (P.endAt x b t) (P.endAt x b s) ≤
      20 * P.L * ((P.p x s).re - (P.p x t).re) := by
  have vs := h.valid hs.1
  have vt := h.valid (hs.1.trans hs.2)
  obtain ⟨ys, es⟩ := solves vs h.bd
  obtain ⟨yt, et⟩ := solves vt h.bd
  have cmp := Approx.compare vs (left_mem_Icc.mpr hs.1)
    (yt.mono (Icc_subset_Icc_right hs.2)) ys
  rw [es] at cmp
  have tail := Approx.tail vt hs (yt.mono (Icc_subset_Icc_left hs.1)) et
  unfold endAt
  est [cmp, tail]

private lemma cauchy (P : Patch S) (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ {x b}, P.InSector x b → ∀ t ≥ s,
      dist (P.endAt x b t) (P.endAt x b s) < ε := by
  obtain ⟨t₀, h₀⟩ := Adm.eventual_tail S.pos (ε := ε / (100 * P.L)) (by est [he, P.L_pos])
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop 0] with s hs hs₀ x b h t ht
  refine (h.end_compare ⟨hs₀, ht⟩).trans_lt ?_
  have err (u) (hu : s ≤ u) : |(P.p x u).re - x.1.re| ≤ ε / (100 * P.L) := by
    refine le_trans ?_ (h₀ u (hs.trans hu) (h.valid (hs₀.trans hu)).toAdm)
    rw [← Complex.sub_re, dist_eq_norm]
    exact Complex.abs_re_le_norm _
  est [he, P.L_pos, err s le_rfl, err t ht]

private lemma tends (h : P.InSector x b) :
    Tendsto (P.endAt x b) atTop (𝓝 (P.forecast x b)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff'.mpr (fun _ he => ?_)))
  obtain ⟨s, hs⟩ := (cauchy P he).exists
  exact ⟨s, hs h⟩

private lemma bound (h : P.InSector x b) : ‖P.forecast x b‖ ≤ P.r := by
  refine le_of_tendsto h.tends.norm ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using
    (solves (h.valid ht) h.bd).1.bound _ (left_mem_Icc.mpr ht)

private lemma hol {E : Type} [CB E] {X : E → ℂ × M} {z : E → B} {u : E}
    (hX : AnalyticAt ℂ X u) (hz : AnalyticAt ℂ z u)
    (h : ∀ᶠ v in 𝓝 u, P.InSector (X v) (z v)) :
    AnalyticAt ℂ (fun v => P.forecast (X v) (z v)) u := by
  obtain ⟨U, h, hU, hu⟩ := _root_.eventually_nhds_iff.mp
    (h.and (hX.eventually_analyticAt.and hz.eventually_analyticAt))
  have hl : TendstoUniformlyOn (fun t v => P.endAt (X v) (z v) t)
      (fun v => P.forecast (X v) (z v)) atTop U := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun _ he => ?_)
    filter_upwards [cauchy P (half_pos he)] with t ht v hv
    have hv := (h v hv).1
    exact (le_of_tendsto (hv.tends.dist tendsto_const_nhds)
      ((eventually_ge_atTop t).mono fun _ h => (ht hv _ h).le)).trans_lt (half_lt_self he)
  refine TendstoLocallyUniformlyOn.analyticOnNhd hl.tendstoLocallyUniformlyOn ?_ hU u hu
  filter_upwards [eventually_ge_atTop 0] with t ht v hv
  have ha : AnalyticAt ℂ (fun v => P.endAt (X v) (z v) t) v := by
    refine solve_analytic (h v hv).2.1 (analyticAt_const.prod (h v hv).2.2) ?_
      (left_mem_Icc.mpr ht)
    filter_upwards [hU.eventually_mem hv] with w hw using
      ⟨(h w hw).1.valid ht, (h w hw).1.bd⟩
  exact ha.differentiableAt.differentiableWithinAt

/-- Agreement with any existing solution with the prescribed asymptote. The
equation need only be known conditionally, while the error is small. -/
public lemma agrees (h : P.InSector x b) (hb : ‖b‖ < P.r / 2)
    {y : ℝ → V B} (hc : ContinuousOn y (Ici 0))
    (ht : Tendsto y atTop (𝓝 (0, b)))
    (he : ∀ t ≥ 0, ‖y t‖ ≤ P.r → P.Step x y (Ici 0) t (P.g x t (y t))) :
    P.forecast x b = y 0 := by
  have h0 : ‖((0 : ℂ), b)‖ < P.r / 2 := by simpa using hb
  have bd : dist (P.forecast x b) (y 0) ≤
      2 * dist ((0 : ℂ), b) (0, b) + (0 + 0) / 3 := by
    refine le_of_tendsto_of_tendsto (h.tends.dist tendsto_const_nhds)
      (((tendsto_const_nhds.dist ht).const_mul _).add_const _) ?_
    filter_upwards [eventually_ge_atTop 0, ht.norm.eventually (ge_mem_nhds h0)] with T hv hT
    have v := h.valid hv
    have hy := of_solution v (hc.mono Icc_subset_Ici_self) hT
      (fun t ht hr => (he t ht.1 hr).mono Icc_subset_Ici_self)
    obtain ⟨f, e⟩ := solves v h.bd
    exact (Approx.compare v (left_mem_Icc.mpr hv) f hy).trans_eq (by rw [e])
  simpa using bd

/-- Splicing in an approximate solution at `s`. -/
private lemma splice (h : P.InSector x b) {y : ℝ → V B} (hs : 0 ≤ s)
    (hy : P.Approx x y (Ici s) ε) (he : 0 ≤ ε)
    (ht : Tendsto y atTop (𝓝 (0, b))) (hb : ‖y s‖ ≤ P.r / 2) :
    dist (P.forecast x b) (P.solve x s (y s) 0) ≤ ε := by
  suffices dist (P.forecast x b) (P.solve x s (y s) 0) ≤
      2 * (2 * dist ((0 : ℂ), b) (0, b) + (0 + ε) / 3) + (0 + 0) / 3 by
    rw [dist_self] at this
    est [this, he]
  refine le_of_tendsto_of_tendsto (h.tends.dist tendsto_const_nhds)
    (((((tendsto_const_nhds.dist ht).const_mul _).add_const _).const_mul _).add_const _) ?_
  filter_upwards [eventually_ge_atTop s] with T hT
  have vs := h.valid hs
  have vt := h.valid (hs.trans hT)
  obtain ⟨f, ef⟩ := solves vt h.bd
  obtain ⟨g, eg⟩ := solves vs hb
  refine (Approx.compare vs (left_mem_Icc.mpr hs) (f.mono (Icc_subset_Icc_right hT)) g).trans ?_
  have cmp := Approx.compare vt ⟨hs, hT⟩ (f.mono (Icc_subset_Icc_left hs))
    (hy.mono Icc_subset_Ici_self)
  rw [ef] at cmp
  rw [eg]
  est [cmp]

end InSector

/-! ### Disk approximations -/

private abbrev Family (M B : Type) [CB M] [CB B] :=
  (((ℂ × M) × B) × ℂ) → Loop (V B)

private def tail (P : Patch S) (Y : Family M B) (x : ℂ × M) (b : B) (t : ℝ) :=
  Y ((x, b), P.p x t) ((t + P.ψ : ℝ) : Phase)

variable {Y : Family M B} {ρ : ℝ}

private lemma tail_limit (h : P.InSector x b)
    (prof : S.Profile x b ρ ε (P.r / 2) Y) (hw : ‖x.1‖ < 8 * ρ) :
    Tendsto (P.tail Y x b) atTop (𝓝 (0, b)) := by
  have hp : Tendsto (P.p x) atTop (𝓝 x.1) :=
    Adm.tendsto S.pos (fun _ ht => (h.valid ht).toAdm)
  have ht := (prof.1 _ hw).1.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds hp)
  refine Metric.tendsto_nhds.mpr (fun _ he => ?_)
  filter_upwards [Metric.tendsto_nhds.mp ht _ he] with t ht
  rw [← prof.2.1 ((t + P.ψ : ℝ) : Phase)]
  exact (ContinuousMap.dist_apply_le_dist ..).trans_lt ht

private lemma tail_bd (prof : S.Profile x b ρ ε (P.r / 2) Y)
    (ht : ‖P.p x t‖ < 8 * ρ) : ‖P.tail Y x b t‖ ≤ P.r / 2 :=
  (ContinuousMap.norm_coe_le_norm ..).trans (prof.1 _ ht).2

private lemma tail_cont (h : P.Valid x t) (prof : S.Profile x b ρ ε (P.r / 2) Y)
    (ht : ‖P.p x t‖ < 8 * ρ) : ContinuousAt (P.tail Y x b) t := by
  have hc : ContinuousAt (fun t => Y ((x, b), P.p x t)) t :=
    (prof.1 _ ht).1.continuousAt.comp (f := fun t => ((x, b), P.p x t))
      (continuousAt_const.prodMk h.deriv_p.continuousAt)
  exact hc.eval (((AddCircle.continuous_mk' _).comp
    (continuous_id.add (continuous_const (y := P.ψ)))).continuousAt)

private lemma tail_approx (h : P.InSector x b) (prof : S.Profile x b ρ ε (P.r / 2) Y)
    (hr : 0 < ρ) (hw : ‖x.1‖ ≤ ρ / 100) :
    P.Approx x (P.tail Y x b) (Ici (horizon S.a ρ)) ε := by
  have v {t} (ht : horizon S.a ρ ≤ t) := h.valid ((horizon_pos S.pos hr).le.trans ht)
  have lt {t} (ht : horizon S.a ρ ≤ t) : ‖P.p x t‖ < 8 * ρ := (v ht).after hr ht hw
  refine ⟨⟨fun t ht => (tail_cont (v ht) prof (lt ht)).continuousWithinAt,
    fun t ht => (tail_bd prof (lt ht)).trans (by est [P.r_pos])⟩, fun t ht => ?_⟩
  obtain ⟨z, hz, he⟩ := prof.2.2 (P.p x) P.ψ t (lt ht) (v ht).nz (v ht).deriv_p
  exact ⟨z, hz.hasDerivWithinAt, he⟩

private def diskMap (P : Patch S) (Y : Family M B) (ρ : ℝ) (z : (ℂ × M) × B) :=
  P.solve z.1 (horizon S.a ρ) (P.tail Y z.1 z.2 (horizon S.a ρ)) 0

private structure DiskOK (P : Patch S) (Y : Family M B) (ρ ε : ℝ) (x : ℂ × M) (b : B) : Prop where
  prof : S.Profile x b ρ ε (P.r / 2) Y
  hw : ‖x.1‖ ≤ ρ / 100
  vm : ‖x.2‖ ≤ P.r

namespace DiskOK

private lemma valid (h : P.DiskOK Y ρ ε x b) (hr : 0 < ρ) (hs : ρ ≤ P.c) :
    P.Valid x (horizon S.a ρ) :=
  let hx := norm (by est [h.hw, hs]) h.vm
  ⟨Adm.disk S.pos P.c_pos (P.near x hx) hr hs h.hw, hx⟩

private lemma bd (h : P.DiskOK Y ρ ε x b) (hr : 0 < ρ) (hs : ρ ≤ P.c) :
    ‖P.tail Y x b (horizon S.a ρ)‖ ≤ P.r / 2 :=
  tail_bd h.prof ((h.valid hr hs).after hr le_rfl h.hw)

private lemma approx (h : P.DiskOK Y ρ ε x b) (hr : 0 < ρ) (hs : ρ ≤ P.c) (he : 0 ≤ ε) :
    ‖P.diskMap Y ρ (x, b)‖ ≤ P.r ∧
    (P.InSector x b → dist (P.forecast x b) (P.diskMap Y ρ (x, b)) ≤ ε) := by
  have v := h.valid hr hs
  exact ⟨(solves v (h.bd hr hs)).1.bound _ (left_mem_Icc.mpr v.time), fun hs' =>
    hs'.splice v.time (tail_approx hs' h.prof hr h.hw) he
      (tail_limit hs' h.prof (by est [hr, h.hw])) (h.bd hr hs)⟩

private lemma analytic (hr : 0 < ρ) (hs : ρ ≤ P.c)
    (h : ∀ᶠ z in 𝓝 (x, b), P.DiskOK Y ρ ε z.1 z.2) :
    AnalyticAt ℂ (P.diskMap Y ρ) (x, b) := by
  have h0 := h.self_of_nhds
  have v := h0.valid hr hs
  refine solve_analytic (b := fun z => P.tail Y z.1 z.2 (horizon S.a ρ)) (X := Prod.fst)
    analyticAt_fst ?_ (h.mono fun _ h => ⟨h.valid hr hs, h.bd hr hs⟩)
    (left_mem_Icc.mpr v.time)
  have ha := (h0.prof.1 _ (v.after hr le_rfl h0.hw)).1
  change AnalyticAt ℂ (fun z => ContinuousMap.evalCLM ℂ ((horizon S.a ρ + P.ψ : ℝ) : Phase)
    (Y (z, P.p z.1 (horizon S.a ρ)))) (x, b)
  cd [ha, v.hol_p]
  rfl

end DiskOK

/-! ### Sectorial criterion -/

open scoped Real

private lemma angle : ∃ α, Watson.Wide 3 α ∧ 5 / 6 < Real.cos α := by
  have c : 5 / 6 < Real.cos (π / 6) := by rw [Real.cos_pi_div_six]; est
  have h : ∀ᶠ a in 𝓝[>] (π / 6), π / 6 < a ∧ a < π ∧ 5 / 6 < Real.cos a :=
    (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds <|
      (eventually_lt_nhds (show π / 6 < π by est [Real.pi_pos])).and
        (Real.continuous_cos.continuousAt.eventually (lt_mem_nhds c)))
  obtain ⟨a, hl, hu, c⟩ := h.exists
  exact ⟨a, ⟨by decide, by norm_num; exact hl, hu⟩, c⟩

private lemma cone {α : ℝ} (h : Watson.Wide 3 α) (hc : 5 / 6 < Real.cos α)
    {w : ℂ} (hw : |w.arg| < α) :
    5 / 6 * ‖w‖ ≤ w.re ∧ (w ≠ 0 → ∀ᶠ z in 𝓝 w, 5 / 6 * ‖z‖ ≤ z.re) := by
  have hcos := hc.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h.upper.le hw.le)
  rw [Real.cos_abs] at hcos
  refine ⟨by est [hcos, Complex.norm_mul_cos_arg w], fun hn => ?_⟩
  exact ((isOpen_lt (continuous_const.mul continuous_norm) Complex.continuous_re).eventually_mem
    (show 5 / 6 * ‖w‖ < w.re by est [hcos, Complex.norm_mul_cos_arg w, norm_pos_iff.mpr hn])).mono
      (fun _ h => le_of_lt h)

/-- Quasianalyticity from the disk construction. -/
public theorem qa (P : Patch S) (hd : S.Disk) :
    QA 3 (fun t : ℝ × (M × B) => P.forecast (t.1, t.2.1) t.2.2) 0 := by
  obtain ⟨d, hD, r, hR, hd⟩ := hd (P.r / 2) (half_pos P.r_pos)
  obtain ⟨α, hα, hc⟩ := angle
  let U : Set (M × B) := ball 0 (min r (P.r / 2))
  have hu {y : M × B} (hy : y ∈ U) :
      (‖y.1‖ < r ∧ ‖y.2‖ < r) ∧ ‖y.1‖ < P.r ∧ ‖y.2‖ < P.r / 2 := by
    obtain ⟨h, h'⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hy)
    exact ⟨max_lt_iff.mp h, (max_lt_iff.mp h').1.trans (half_lt_self P.r_pos), (max_lt_iff.mp h').2⟩
  let q (w : ℂ) (y : M × B) := P.forecast (w, y.1) y.2
  have sec {w : ℂ} (hw : ‖w‖ ≤ P.c / 10) (hc : 5 / 6 * ‖w‖ ≤ w.re)
      {y : M × B} (hy : y ∈ U) : P.InSector (w, y.1) y.2 :=
    ⟨hw, hc, (hu hy).2.1.le, (hu hy).2.2.le⟩
  refine Watson.qa_of_sector (q := q) (U := U) hα isOpen_ball P.r_pos.le hD
    (show 0 < 1 / 100 by norm_num) ?_ ?_ (mem_ball_self (lt_min hR (half_pos P.r_pos)))
  · filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < P.c / 10 by est [P.c_pos])] with w hmem ha y hy
    obtain ⟨hw, hw'⟩ := cone hα hc ha
    have h1 := mem_ball_zero_iff.mp hmem
    refine ⟨?_, (sec h1.le hw hy).bound, ?_⟩
    · refine InSector.hol (X := fun y : M × B => (w, y.1)) (z := Prod.snd)
        (analyticAt_const.prod analyticAt_fst) analyticAt_snd ?_
      filter_upwards [isOpen_ball.eventually_mem hy] with z hz using sec h1.le hw hz
    · intro hn
      refine InSector.hol (X := fun z => (z, y.1)) (z := fun _ => y.2)
        (analyticAt_id.prod analyticAt_const) analyticAt_const ?_
      filter_upwards [hw' hn, isOpen_ball.eventually_mem hmem]
        with z hz hm using sec (mem_ball_zero_iff.mp hm).le hz hy
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ge_mem_nhds P.c_pos), hd] with ρ hr hs hprof
    change 0 < ρ at hr
    change ρ ≤ P.c at hs
    obtain ⟨Y, prof⟩ := hprof
    refine ⟨fun w y => P.diskMap Y ρ ((w, y.1), y.2), fun w hw y hy => ?_⟩
    have hok : ∀ᶠ z in 𝓝 ((w, y.1), y.2), P.DiskOK Y ρ (Watson.decay 3 d ρ) z.1 z.2 := by
      have tw : Tendsto (fun z => ‖z.1.1‖) (𝓝 ((w, y.1), y.2)) (𝓝 ‖w‖) :=
        continuous_fst.fst.norm.continuousAt
      have ty : Tendsto (fun z => (z.1.2, z.2)) (𝓝 ((w, y.1), y.2)) (𝓝 y) :=
        (continuous_fst.snd.prodMk continuous_snd).continuousAt
      filter_upwards [tw.eventually (ge_mem_nhds (show ‖w‖ < ρ / 100 by est [hw])),
        ty.eventually (isOpen_ball.eventually_mem hy)] with z hz hu'
      have hz' : ‖z.1.1‖ ≤ ρ / 100 := hz
      obtain ⟨⟨hm, hb⟩, hrm, _⟩ := hu hu'
      exact ⟨prof z.1 z.2 (by est [hz', hr]) hm hb, hz', hrm.le⟩
    have ha := DiskOK.analytic hr hs hok
    obtain ⟨bd, ap⟩ := hok.self_of_nhds.approx hr hs Watson.decay.pos.le
    exact ⟨ha.fun_comp_of_eq ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd) rfl, bd,
      ha.fun_comp_of_eq ((analyticAt_id.prod analyticAt_const).prod analyticAt_const) rfl,
      fun h => ap (sec (by est [hr, hs, hw]) (cone hα hc h).1 hy)⟩

end Patch
end OAI.MathematicalPhysics.NewtonianGravity.Two.Sector
