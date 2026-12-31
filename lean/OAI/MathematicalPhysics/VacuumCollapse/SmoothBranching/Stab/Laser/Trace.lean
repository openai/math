module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.P1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Orders and log-polynomial traces

An auxiliary signed real variable `b` shadows the positive inverse fourth
root of laser frequency, in identities as `b → 0`. We use strong
remainders, losing at most powers of logarithms.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

open Filter
open scoped Topology ContDiff

noncomputable section

open Asymptotics
open Finset

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Order `n` with possible log losses. -/
def Weak (n : ℕ) (f : ℝ → E) : Prop :=
  ∃ k : ℕ, f =O[𝓝[≠] 0] fun b => ‖b‖ ^ n * ‖Real.log b‖ ^ k

/-- Order `n` with the given log-polynomial leading coefficient. -/
structure Trace [NormedSpace ℝ E] (n : ℕ) (f c : ℝ → E) : Prop where
  poly : ∃ d, P1 d c
  err : Weak (n+1) (fun b => f b - b ^ n • c (Real.log b))

namespace Weak

variable {f g : ℝ → E} {n m : ℕ}

private def weight (n k : ℕ) (b : ℝ) := ‖b‖ ^ n * ‖Real.log b‖ ^ k

private lemma weight_mono (hm : m ≤ n) {j k : ℕ} (hk : j ≤ k) :
    weight n j =O[𝓝[≠] 0] weight m k := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Real.tendsto_log_nhdsNE_zero.eventually (eventually_le_atBot (-1)),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with b hl hb
  have hl' : 1 ≤ ‖Real.log b‖ := le_trans (by simpa using neg_le_neg hl) (neg_le_abs _)
  have hb' : ‖b‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hb).le
  simp only [weight, Real.norm_eq_abs, one_mul, abs_mul, abs_pow, abs_abs]
  exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hb' hm)
    (pow_le_pow_right₀ hl' hk) (by positivity) (by positivity)

lemma mono (hf : Weak n f) (hm : m ≤ n) : Weak m f := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, hk.trans (weight_mono hm le_rfl)⟩

lemma congr (hf : Weak n f) (h : f =ᶠ[𝓝[≠] 0] g) : Weak n g := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, hk.congr' h .rfl⟩

lemma congr' (hf : Weak n f) (h : ∀ b, f b = g b) : Weak n g := (funext h : f = g) ▸ hf

lemma of_isBigO (hf : Weak n f) {g : ℝ → F} (hg : g =O[𝓝[≠] 0] f) : Weak n g := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, hg.trans hk⟩

lemma norm (hf : Weak n f) : Weak n (fun b => ‖f b‖) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, hk.norm_left⟩

lemma zero : Weak n (fun _ => (0 : E)) := ⟨0, isBigO_zero _ _⟩

lemma neg (hf : Weak n f) : Weak n (fun b => -f b) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, hk.neg_left⟩

lemma add (hf : Weak n f) (hg : Weak n g) : Weak n (fun b => f b + g b) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  exact ⟨max k l, (hk.trans (weight_mono le_rfl (le_max_left ..))).add
    (hl.trans (weight_mono le_rfl (le_max_right ..)))⟩

lemma prodMk (hf : Weak n f) {g : ℝ → F} (hg : Weak n g) : Weak n (fun b => (f b, g b)) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  exact ⟨max k l, (hk.trans (weight_mono le_rfl (le_max_left ..))).prod_left
    (hl.trans (weight_mono le_rfl (le_max_right ..)))⟩

lemma sub (hf : Weak n f) (hg : Weak n g) : Weak n (fun b => f b - g b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → E} (h : ∀ i ∈ s, Weak n (f i)) :
    Weak n (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma of_bound (C : ℝ) (h : ∀ᶠ b in 𝓝[≠] 0, ‖f b‖ ≤ C) : Weak 0 f := by
  refine ⟨0, IsBigO.of_bound C ?_⟩
  simpa using h

lemma of_tendsto {x : E} (h : Tendsto f (𝓝[≠] 0) (𝓝 x)) : Weak 0 f :=
  of_bound (‖x‖+1) (h.norm.eventually (ge_mem_nhds (lt_add_one _)))

lemma const (x : E) : Weak 0 (fun _ => x) := of_tendsto tendsto_const_nhds

lemma log : Weak 0 Real.log :=
  ⟨1, by simpa using (isBigO_refl Real.log (𝓝[≠] 0)).norm_right⟩

lemma mon (n : ℕ) : Weak n (fun b => b ^ n) :=
  ⟨0, by simpa using (isBigO_refl (fun b : ℝ => b ^ n) (𝓝[≠] 0)).norm_right⟩

lemma id : Weak 1 (fun b => b) := by simpa using mon 1

lemma tendsto (hf : Weak 1 f) : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨k, hk⟩ := hf
  refine hk.trans_tendsto (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsNE_zero.eventually
    (eventually_le_atBot 0)] with b hb hl
  simp only [Function.comp_apply, neg_neg, Real.exp_log_eq_abs hb, pow_one,
    Real.norm_eq_abs, abs_of_nonpos hl]
  rw [mul_comm]

lemma tendsto_of_sub {x : E} (hf : Weak 1 (fun b => f b - x)) :
    Tendsto f (𝓝[≠] 0) (𝓝 x) := by simpa using hf.tendsto.add_const x

lemma mul {f g : ℝ → ℝ} (hf : Weak n f) (hg : Weak m g) :
    Weak (n+m) (fun b => f b * g b) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  exact ⟨k+l, (hk.mul hl).congr_right fun b => by rw [pow_add, pow_add]; exact mul_mul_mul_comm ..⟩

lemma pow {f : ℝ → ℝ} (hf : Weak n f) (d : ℕ) : Weak (d*n) (fun b => f b ^ d) := by
  induction d with
  | zero => simp only [pow_zero, Nat.zero_mul]; exact const _
  | succ d ih => simp only [pow_succ, Nat.succ_mul]; exact ih.mul hf

lemma comp_neg (hf : Weak n f) : Weak n (fun b => f (-b)) := by
  obtain ⟨k, hk⟩ := hf
  have ht : Tendsto (fun b : ℝ => -b) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by simpa using
      (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))),
      by filter_upwards [self_mem_nhdsWithin] with b hb using neg_ne_zero.mpr hb⟩
  exact ⟨k, by simpa only [Function.comp_def, norm_neg, Real.log_neg_eq_log] using hk.comp_tendsto ht⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma clm (hf : Weak n f) (L : E →L[ℝ] F) : Weak n (fun b => L (f b)) :=
  hf.of_isBigO (IsBigO.of_bound ‖L‖ (Eventually.of_forall fun _ => L.le_opNorm _))

lemma bilinear (hf : Weak n f) {g : ℝ → F} (hg : Weak m g) (B : E →L[ℝ] F →L[ℝ] G) :
    Weak (n+m) (fun b => B (f b) (g b)) :=
  (hf.norm.mul hg.norm).of_isBigO (IsBigO.of_bound ‖B‖ (Eventually.of_forall fun b => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
    exact B.le_opNorm₂ ..))

lemma smul {f : ℝ → ℝ} (hf : Weak n f) (hg : Weak m g) : Weak (n+m) (fun b => f b • g b) :=
  hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

lemma const_smul (hf : Weak n f) (r : ℝ) : Weak n (fun b => r • f b) :=
  hf.clm (r • ContinuousLinearMap.id ℝ E)

lemma cancel (hf : Weak (m+n) (fun b => b ^ m • f b)) : Weak n f := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨C, hC⟩ := hk.bound
  refine ⟨k, IsBigO.of_bound C ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with b h hb
  change b ≠ 0 at hb
  rw [norm_smul, norm_pow, pow_add, mul_assoc, norm_mul, norm_pow, norm_norm,
    mul_left_comm C] at h
  exact le_of_mul_le_mul_left h (by positivity)

variable {x : E} {p : E → F}

lemma comp_sub_remainder (h : Weak n (fun b => f b - g b)) (hp : ContDiffAt ℝ ∞ p x)
    (hf : Weak 1 (fun b => f b - x)) (hg : Weak 1 (fun b => g b - x)) :
    Weak (n+1) (fun b => p (f b) - p (g b) - fderiv ℝ p x (f b - g b)) := by
  let R b := ‖f b - x‖ + ‖g b - x‖
  have hR : Weak 1 R := hf.norm.add hg.norm
  have hd := hp.fderiv_right (m := ∞) (by simp)
  obtain ⟨C, hC, hC'⟩ := (hd.differentiableAt (by simp)).hasFDerivAt.isBigO_sub.exists_pos
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (((hp.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually
    (by simp)).and hC'.bound)
  refine (h.norm.mul hR).of_isBigO (IsBigO.of_bound C ?_)
  filter_upwards [hR.tendsto.eventually (gt_mem_nhds hr)] with b hb
  have sub : Metric.closedBall x (R b) ⊆ Metric.ball x r :=
    Metric.closedBall_subset_ball hb
  have hf' : f b ∈ Metric.closedBall x (R b) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hg' : g b ∈ Metric.closedBall x (R b) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold R; positivity), mul_comm _ (R b), ← mul_assoc]
  refine (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ hy => (hr' (sub hy)).1.differentiableAt one_ne_zero) ?_ hg' hf'
  intro y hy
  refine (hr' (sub hy)).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rwa [← dist_eq_norm]

lemma comp_sub (h : Weak n (fun b => f b - g b)) (hp : ContDiffAt ℝ ∞ p x)
    (hf : Weak 1 (fun b => f b - x)) (hg : Weak 1 (fun b => g b - x)) :
    Weak n (fun b => p (f b) - p (g b)) := by
  simpa only [sub_add_cancel] using ((h.comp_sub_remainder hp hf hg).mono
    (Nat.le_succ n)).add (h.clm (fderiv ℝ p x))

lemma comp (h : Weak 1 (fun b => f b - x)) (hp : ContDiffAt ℝ ∞ p x) :
    Weak 1 (fun b => p (f b) - p x) :=
  h.of_isBigO ((hp.differentiableAt (by simp)).hasFDerivAt.isBigO_sub.comp_tendsto h.tendsto_of_sub)

end Weak

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

namespace P1

variable {f : ℝ → E} {d : ℕ}

lemma weak_log (hf : P1 d f) : Weak 0 (fun b => f (Real.log b)) := by
  obtain ⟨c, hc⟩ := hf
  simp only [hc]
  exact Weak.sum fun i _ => (show Weak 0 _ by simpa using Weak.log.pow i).smul (.const _)

lemma eq_zero_of_tendsto_atBot (hf : P1 d f) (h : Tendsto f atBot (𝓝 0)) (r : ℝ) :
    f r = 0 := by
  have eq (s : ℝ) :
      f r = ∑ i ∈ range (d+1), pw d i (-1) • f (r + (i + 1)*s) := by
    have hlin : P1 1 (fun t => r + (t+1)*s) :=
      (const r).add ((id.add (const _)).mul (const (d := 0) _))
    simpa using (hf.comp hlin).interp (-1)
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (f := atBot))
    ?_ (Eventually.of_forall eq)
  have ht (i : ℕ) : Tendsto (fun s => pw d i (-1) • f (r + (i + 1)*s)) atBot (𝓝 0) := by
    have ha : Tendsto (fun s : ℝ => r + (i + 1)*s) atBot atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot (by positivity))
    simpa using (h.comp ha).const_smul (pw d i (-1))
  simpa using tendsto_finsetSum (range (d+1)) (fun i _ => ht i)

lemma eq_zero_of_weak_log (hf : P1 d f) (h : Weak 1 (fun b => f (Real.log b))) :
    f = fun _ => 0 := by
  funext r
  have ht : Tendsto Real.exp atBot (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨Real.tendsto_exp_atBot, Eventually.of_forall fun _ => Real.exp_ne_zero _⟩
  exact hf.eq_zero_of_tendsto_atBot (by
    simpa only [Function.comp_def, Real.log_exp] using h.tendsto.comp ht) r

end P1

namespace Trace

variable {f g c d : ℝ → E} {n m : ℕ}

lemma congr (hf : Trace n f c) (h : f =ᶠ[𝓝[≠] 0] g) : Trace n g c where
  poly := hf.poly
  err := hf.err.congr (h.sub .rfl)

lemma congr' (hf : Trace n f c) (h : ∀ b, f b = g b) (k : ∀ r, c r = d r) : Trace n g d := by
  rwa [← funext h, ← funext k]

lemma weak (hf : Trace n f c) : Weak n f := by
  obtain ⟨k, hk⟩ := hf.poly
  simpa using (hf.err.mono (Nat.le_succ n)).add ((Weak.mon n).smul hk.weak_log)

lemma trace_zero_iff : Trace n f (fun _ => 0) ↔ Weak (n+1) f := by
  constructor
  · intro h; simpa using h.err
  · intro h; exact ⟨⟨0, .zero⟩, by simpa using h⟩

lemma zero : Trace n (fun _ => (0 : E)) (fun _ => 0) := trace_zero_iff.mpr Weak.zero

lemma of_sub (hf : Trace n f c) (h : Weak (n+1) (fun b => g b - f b)) : Trace n g c where
  poly := hf.poly
  err := (h.add hf.err).congr' fun _ => by abel

lemma add (hf : Trace n f c) (hg : Trace n g d) :
    Trace n (fun b => f b + g b) (fun r => c r + d r) where
  poly := by
    obtain ⟨k, hk⟩ := hf.poly
    obtain ⟨l, hl⟩ := hg.poly
    exact ⟨max k l, (hk.mono (le_max_left ..)).add (hl.mono (le_max_right ..))⟩
  err := (hf.err.add hg.err).congr' fun _ => by rw [smul_add]; abel

lemma neg (hf : Trace n f c) : Trace n (fun b => -f b) (fun r => -c r) where
  poly := hf.poly.imp fun _ h => h.neg
  err := hf.err.neg.congr' fun _ => by rw [smul_neg]; abel

lemma sub (hf : Trace n f c) (hg : Trace n g d) :
    Trace n (fun b => f b - g b) (fun r => c r - d r) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma unique (hf : Trace n f c) (hg : Trace n f d) : c = d := by
  have h := hf.sub hg
  obtain ⟨k, hk⟩ := h.poly
  have hz := hk.eq_zero_of_weak_log (Weak.cancel (m := n) (by simpa using h.err.neg))
  exact funext fun r => sub_eq_zero.mp (congrFun hz r)

lemma eq_zero_iff (hf : Trace n f c) : c = (fun _ => 0) ↔ Weak (n+1) f :=
  ⟨fun h => trace_zero_iff.mp (h ▸ hf), fun h => hf.unique (trace_zero_iff.mpr h)⟩

lemma sum {ι : Type*} {s : Finset ι} {f c : ι → ℝ → E} (h : ∀ i ∈ s, Trace n (f i) (c i)) :
    Trace n (fun b => ∑ i ∈ s, f i b) (fun r => ∑ i ∈ s, c i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma monomial (n : ℕ) {k : ℕ} (hc : P1 k c) :
    Trace n (fun b => b ^ n • c (Real.log b)) c where
  poly := ⟨_, hc⟩
  err := by simp only [sub_self]; exact Weak.zero

lemma const (x : E) : Trace 0 (fun _ => x) (fun _ => x) := by
  simpa using monomial 0 (P1.const (d := 0) x)

lemma mon (n : ℕ) : Trace n (fun b => b ^ n) (fun _ => 1) := by
  simpa using monomial n (P1.const (d := 0) (1 : ℝ))

lemma log : Trace 0 Real.log (fun r => r) := by simpa using monomial 0 P1.id

lemma clm (hf : Trace n f c) (L : E →L[ℝ] F) :
    Trace n (fun b => L (f b)) (fun r => L (c r)) where
  poly := hf.poly.imp fun _ h => h.clm L
  err := by simpa only [map_sub, map_smul] using hf.err.clm L

lemma const_smul (hf : Trace n f c) (r : ℝ) :
    Trace n (fun b => r • f b) (fun t => r • c t) := hf.clm (r • ContinuousLinearMap.id ℝ E)

lemma prodMk (hf : Trace n f c) {g d : ℝ → F} (hg : Trace n g d) :
    Trace n (fun b => (f b, g b)) (fun r => (c r, d r)) where
  poly := by
    obtain ⟨k, hk⟩ := hf.poly
    obtain ⟨l, hl⟩ := hg.poly
    exact ⟨max k l, (hk.mono (le_max_left ..)).prodMk (hl.mono (le_max_right ..))⟩
  err := hf.err.prodMk hg.err

lemma bilinear (hf : Trace n f c) {g d : ℝ → F} (hg : Trace m g d) (B : E →L[ℝ] F →L[ℝ] G) :
    Trace (n+m) (fun b => B (f b) (g b)) (fun r => B (c r) (d r)) := by
  obtain ⟨k, hk⟩ := hf.poly
  obtain ⟨l, hl⟩ := hg.poly
  refine ⟨⟨_, hk.bilinear hl ((ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap)⟩, ?_⟩
  have h₁ := (hf.err.bilinear hg.weak B).mono (show n+m+1 ≤ n+1+m by omega)
  have h₂ := (monomial n hk).weak.bilinear hg.err B
  refine (h₁.add h₂).congr' fun b => ?_
  rw [map_sub, sub_apply, map_sub, sub_add_sub_cancel, map_smul, map_smul,
    smul_apply, smul_smul, pow_add, mul_comm]

lemma smul {f c : ℝ → ℝ} (hf : Trace n f c) (hg : Trace m g d) :
    Trace (n+m) (fun b => f b • g b) (fun r => c r • d r) :=
  hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

lemma comp_neg (hf : Trace n f c) :
    Trace n (fun b => f (-b)) (fun r => ((-1 : ℝ)^n) • c r) where
  poly := hf.poly.imp fun _ h => h.const_smul _
  err := hf.err.comp_neg.congr' fun b => by
    rw [Real.log_neg_eq_log, smul_smul, ← mul_pow, mul_neg_one]

lemma comp_sub (h : Trace n (fun b => f b - g b) c) {x : E} {p : E → F}
    (hp : ContDiffAt ℝ ∞ p x) (hf : Weak 1 (fun b => f b - x))
    (hg : Weak 1 (fun b => g b - x)) :
    Trace n (fun b => p (f b) - p (g b)) (fun r => fderiv ℝ p x (c r)) :=
  (h.clm _).of_sub (h.weak.comp_sub_remainder hp hf hg)

end Trace

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
