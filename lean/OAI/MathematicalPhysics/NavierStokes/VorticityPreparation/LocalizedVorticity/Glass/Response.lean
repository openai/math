module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.Meters
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.Analysis.Calculus.RightDerivative.Calculus
import OAI.Analysis.VectorCalculus.Pullback

/-!
# Response (instantaneous and cumulative)

Bound the second Lie derivative of the meter field, the local
ingredient in the pairing calculation. With frozen noise,
the calculation is exact: it outputs a multiple of the horizontal
field. The label noise is

* very nearly constant on an aperture of mesoscopic (virtual) radius
  during heat;
* small in shear (virtual lens), so we can use zero as the freeze.

The estimates, including for the noise, use two-jet bounds at that
mesoscopic length.

Then accumulate: follow a passenger, paying rate errors and seam
errors; this gives the key consistency relation (`signal`) on three
readings, allowing even small errors on each.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Glass

open Meter Lens Passive
open scoped Finance StrokePay ContDiff Topology

/-! ## Instantaneous -/

namespace Program

variable {v : Venue} (P : Program v)

/-! ### Noise jets -/

abbrev noiseField (n : ℕ) (t : ℝ) := noise v.c.V (P.F n) t

/-- Frozen noise, used for the main term for a passenger at y. -/
def freeze (n : ℕ) (t : ℝ) (y : R3) :=
  if n = 3 then P.noiseField n t y else 0

private lemma heat (t : ℝ) : Nonempty (Stroke.Still v.p .heat v.gate (P.F 3) t) :=
  Stroke.still_of_frame (P.core 3).cost ((P.core 3).frame t)

lemma cold {n} (hn : n ≠ 3) (t : ℝ) {x} (hx : x ∈ v.gate) :
    JetBoundAt 2 2 v.H (P.noiseField n t) x (v.h * v.E ^ (-4.49 : ℝ)) := by
  have : Stroke.Engine v.star := v.coarse.engine
  obtain ⟨q⟩ := Stroke.still_of_frame ⟨by pay, by pay⟩ (((P.cue n).cold hn).frame t)
  have j : JetBoundAt 2 1 v.H (P.noiseField n t) x _ :=
    ⟨((smooth_noise_at ..).of_le (by decide)).contDiffAt, q.noise_shear hx⟩
  exact (j.mono le_rfl (by norm_num) le_rfl).weaken (by pay)

variable {x y : R3}

lemma freeze_small (n t) (hy : v.Site y) :
    ‖P.freeze n t y‖ ≤ v.h * v.E ^ (0.001 : ℝ) := by
  unfold freeze
  split
  · subst n
    obtain ⟨q⟩ := P.heat t
    exact (q.noise_active hy.gate).trans (by pay)
  · rw [norm_zero]; pay

private lemma freeze_jets (n t) (hy : v.Site y) (hx : x ∈ v.inner y) :
    ∃ A B, (A + B) * B / v.H ^ 2 ≤ v.E ^ (-20.9 : ℝ) ∧
      JetBoundAt 2 2 v.H (fun _ => P.freeze n t y) x A ∧
      JetBoundAt 2 2 v.H (fun z => P.noiseField n t z - P.freeze n t y) x B := by
  by_cases h : n = 3
  · subst n
    obtain ⟨q⟩ := P.heat t
    have jet := q.plume.frozen 2 (convex_closedBall _ _) .rfl hy.gate (hy.inner hx)
      (by rw [dist_comm]; exact (mem_closedBall.mp hx).trans (by pay))
    have frozen := (JetBoundAt.const _).weaken (P.freeze_small 3 t hy)
      (x := x) (r := v.H) (k := 2) (σ := 2)
    have both := frozen.mul (jet.shrink (by pay))
    exact ⟨_, _, by pay, frozen, both.congr (.of_forall fun z => by
      dsimp only
      rw [freeze, ite_eq_left rfl, mul_sub, ← mul_assoc, noise_mul_inverse (by pay),
        one_mul, mul_one])⟩
  · have j := P.cold h t (hy.inner hx)
    rw [freeze, ite_eq_right h]
    simp only [sub_zero]
    exact ⟨_, _, by pay, JetBoundAt.zero, j⟩

private def axis (i : Fin 3) (N : Mat 3 3) := ofRealVec ℂ (N (unitVec i))

private lemma column (i : Fin 3) {N : R3 → Mat 3 3} {r A}
    (j : JetBoundAt 2 2 r N x A) :
    JetBoundAt 2 2 r (fun z => axis i (N z)) x A :=
  ((j.clm_apply (.const (unitVec i))).weaken (by rw [norm_unitVec, mul_one])).map_of_le_one _
    norm_ofRealVec_le_one

/-! ### Replacing the current noise field -/

private lemma replace_noise {a b f : VF} {A B : ℝ}
    (sa : Differentiable ℝ a) (sb : Differentiable ℝ b)
    (jb : JetBoundAt 2 2 v.H b x A)
    (jd : JetBoundAt 2 2 v.H (a - b) x B)
    (jf : JetBoundAt 2 2 v.H f x 100)
    (budget : (A + B) * B / v.H ^ 2 ≤ v.E ^ (-20.9 : ℝ)) :
    ‖lieBracket a (lieBracket a f) x - lieBracket b (lieBracket b f) x‖ ≤ v.E ^ (-20.8 : ℝ) := by
  have hr : 0 < v.H := by pay
  have ja : JetBoundAt 2 2 v.H a x (A + B) := by
    rw [add_comm]; exact sub_add_cancel a b ▸ jd.add jb
  -- Difference is sum of terms with the noise difference in outer
  -- resp. inner bracket. Use one derivative per bracket.
  have u := ja.lieBracket jf hr
  have r := jb.lieBracket jf hr
  have d := jd.lieBracket jf hr
  rw [← sub_add_sub_cancel _ (lieBracket b (lieBracket a f) x),
    ← lieBracket_op.sub_left_pi (sa x) (sb x),
    ← lieBracket_op.sub_right_pi b (u.smooth.differentiableAt (by decide))
      (r.smooth.differentiableAt (by decide)),
    show lieBracket a f - lieBracket b f = lieBracket (a - b) f from
      (funext fun z => lieBracket_op.sub_left_pi (sa z) (sb z) f).symm]
  refine (norm_add_le _ _).trans ((add_le_add
    ((jd.mono (by decide : 0 + 1 ≤ 2) le_rfl le_rfl).lieBracket u hr).norm_le
    ((jb.mono (by decide : 0 + 1 ≤ 2) le_rfl le_rfl).lieBracket d hr).norm_le).trans ?_)
  norm_num [pdCost]
  pay [budget, jb.norm_le, jd.norm_le]

/-- One contribution to the response rate. -/
def rate (n : ℕ) (y : R3) (t : ℝ) (i : Fin 3) :=
  6 / v.H ^ 2 * ((P.freeze n t y (unitVec i)) 2) ^ 2

lemma rate_le (n t i) (hy : v.Site y) :
    |P.rate n y t i| ≤ v.E ^ (-11 : ℝ) := by
  have z : |(P.freeze n t y (unitVec i)) 2| ≤ ‖P.freeze n t y‖ :=
    (PiLp.norm_apply_le _ _).trans (((P.freeze n t y).le_opNorm _).trans (by simp))
  unfold rate
  pay [z, P.freeze_small n t hy]

private lemma frozen (n t y i) (m : Meter) (x) :
    let b : VF := fun _ => axis i (P.freeze n t y)
    lieBracket b (lieBracket b (fun z => ofRealVec ℂ (m.field v y n z))) x =
      ((m.bit * P.rate n y t i : ℝ) : ℂ) • unitVec 0 := by
  dsimp only [axis]
  let z : R3 := P.freeze n t y (unitVec i)
  have twist : 6 * m.coef v n * (z 2) ^ 2 = m.bit * P.rate n y t i := by
    by_cases heat : n = 3
    · subst n
      change 6 * (m.bit * 1 / v.H ^ 2) * (z 2) ^ 2 =
        m.bit * (6 / v.H ^ 2 * (z 2) ^ 2)
      ring
    · simp [rate, z, freeze, heat]
  rw [funext (lieBracket_ofRealVec ℂ (fun _ => z) (m.field v y n)),
      lieBracket_ofRealVec ℂ (fun _ => z), curvature, twist, map_smul,
      ofRealVec_unitVec, Complex.coe_smul]

private lemma exterior {Y f b : VF}
    (wy : WellField v.c.L Y) (sf : Silk v f) (h : curl f =ᶠ[𝓝 x] b) :
    curl (lieOne Y (lieOne Y f)) x = lieBracket Y (lieBracket Y b) x := by
  have sy : Silk v Y := wy.perX
  have d {g : VF} (sg : Silk v g) : curl (lieOne Y g) = lieBracket Y (curl g) := by
    funext z
    rw [curl_lieOne (sy.smooth.of_le (by decide)).contDiffAt
        (sg.smooth.of_le (by decide)).contDiffAt, lieTwo_of_coordDivergence_zero (congrFun wy.div z)]
  rw [d (sy.form sf), d sf]
  exact lieBracket_op.congr .rfl (h.eventuallyEq_nhds.mono fun _ h' =>
    lieBracket_op.congr .rfl h')

private lemma residual (m : Meter) {n t i} (hy : v.Site y) (hx : x ∈ v.inner y)
    (wy : WellField v.c.L (P.Y n t i)) :
    ‖curl (lieOne (P.Y n t i) (lieOne (P.Y n t i) (m.test v y n))) x -
      ((m.bit * P.rate n y t i : ℝ) : ℂ) • unitVec 0‖ ≤ v.E ^ (-20.8 : ℝ) := by
  obtain ⟨A, B, budget, jb, jd⟩ := P.freeze_jets n t hy hx
  rw [exterior wy (m.silk v y n) (m.model v y n hx), ← P.frozen n t y i m x]
  apply replace_noise wy.diff (differentiable_const _) (A := A) (B := B)
  · exact column i jb
  · exact (column i jd).congr (.of_forall (fun _ => (map_sub (ofRealVec ℂ) _ _).symm))
  · exact (m.field_jet v y n hx _).map_of_le_one _ norm_ofRealVec_le_one
  · exact budget

private lemma envelope (m : Meter) {n t} (ht : t ∈ interval n) (i) :
    SupLe (lieOne (P.Y n t i) (lieOne (P.Y n t i) (m.test v y n))) (v.c.V ^ (1000 : ℝ)) := by
  intro x
  have njet : JetBoundAt 2 1 1 (P.noiseField n t) x (v.c.V ^ 20) :=
    ⟨((smooth_noise_at ..).of_le (by decide)).contDiffAt, (P.core n).framed.frameOK.crude t ht x⟩
  have j : JetBoundAt 2 2 v.H (P.Y n t i) x (v.c.V ^ 20) :=
    column i (njet.mono le_rfl (by norm_num) (by pay))
  have hr : 0 < v.H := by pay
  have d := j.lieOne (m.jet v y n 2 x trivial) hr
  exact ((j.mono (by decide : 0 + 1 ≤ 2) le_rfl le_rfl).lieOne d hr).norm_le.trans
    (by norm_num [pdCost]; pay)

/-! ### Pairing estimate -/

section

variable [ImpulseTheory]

lemma response (m : Meter) {n t i} (ht : t ∈ interval n)
    (wy : WellField v.c.L (P.Y n t i))
    {w} (s : Sample v y w) :
    ‖pair v w (lieOne (P.Y n t i) (lieOne (P.Y n t i) (m.test v y n))) -
      ((m.bit * P.rate n y t i : ℝ) : ℂ) * pair v w (horizontal.test v y n)‖ ≤
      v.E ^ (-20.75 : ℝ) := by
  have sy : Silk v _ := wy.perX
  let a := ((m.bit * P.rate n y t i : ℝ) : ℂ)
  rw [← pair_smul]
  refine (s.compare (D := v.E ^ (-20.8 : ℝ)) (sy.form (sy.form (m.silk v y n)))
    (show Silk v (a • horizontal.test v y n) from (horizontal.silk v y n).smul a)
    (P.envelope m ht i) (fun x => ?_) (fun x hx => ?_)).trans (by pay)
  · rw [Pi.smul_apply, norm_smul]
    pay [m.bit_le, P.rate_le n t i s.site, horizontal.sup v y n x]
  · have base : horizontal.field v y n x = unitVec 0 := by simp [field, Meter.axis, coef, bit]
    rw [curl_op.const_smul_pi, Pi.smul_apply, horizontal.identity v y n (interior hx),
        base, ofRealVec_unitVec]
    exact P.residual m s.site hx wy

end

/-! ### Response clock

The cumulative rate integral. Only one stroke advances the
clock. Continue it with its exact value, close to nominal.
-/

def total (n y t) := ∑ i, P.rate n y t i

def dial (y : R3) (t : ℝ) :=
  6 / v.H ^ 2 * mentry (covariance v.c.V (P.F 3) (tick 3) t y) 2 2

def clock (n : ℕ) (y : R3) (t : ℝ) :=
  if n < 3 then 0 else if n = 3 then P.dial y t else P.dial y (tick 4)

lemma clock_join (n y) : P.clock n y (tick (n+1)) = P.clock (n+1) y (tick (n+1)) := by
  rcases lt_trichotomy n 2 with h|rfl|h
  · rw [clock, ite_eq_left (by omega), clock, ite_eq_left (by omega)]
  · simp [clock, dial]
  by_cases e : n = 3
  · subst n; rfl
  rw [clock, ite_eq_right
    (by omega), ite_eq_right e, clock, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma dial_deriv (y t) : HasDerivAt (P.dial y) (P.total 3 y t) t := by
  have h := (mentryCLM ℝ 2 2).hasFDerivAt.comp_hasDerivAt t
    (covariance_hasDerivAt v.c.V (P.F 3) (tick 3) t y)
  rw [mentryCLM_apply, mentry_mul] at h
  simp only [mentry_transp, ← sq] at h
  unfold total rate
  simp only [freeze, ite_true, ← Finset.mul_sum]
  exact h.const_mul _

lemma clock_deriv (n y t) : HasDerivAt (P.clock n y) (P.total n y t) t := by
  unfold clock
  by_cases h : n = 3
  · subst n; exact P.dial_deriv y t
  rw [show P.total n y t = 0 by simp [total, rate, freeze, h]]
  by_cases h' : n < 3 <;> simp only [h', h, ite_true, ite_false] <;> exact hasDerivAt_const _ _

lemma calibrated (hy : v.Site y) :
    |v.E ^ 12 / 6 * P.dial y (tick 4) - 1| ≤ v.E ^ (-40 : ℝ) := by
  have ec := ((P.cue 3).hot rfl).calibrated y hy.gate
  have m := (norm_mentry_le _ 2 2).trans ec
  rw [mentry_sub, mentry_smul, mentry_one, ite_eq_left rfl, mul_one] at m
  change |mentry (covariance v.c.V (P.F 3) (tick 3) (tick 4) y) 2 2 - v.h ^ 2| ≤ _ at m
  have ne : v.E ≠ 0 := by pay
  have ne' : v.h ≠ 0 := by pay
  rw [dial, ← mul_assoc, v.pitch, show v.E ^ 12 / 6 * (6 / (v.h * v.E ^ 6) ^ 2)
      = (v.h ^ 2)⁻¹ by field_simp, ← inv_mul_cancel₀ (pow_ne_zero 2 ne'), ← mul_sub]
  pay [m]

/-! ## Following a passenger through the program -/

abbrev label (w : ℝ → VF) (n : ℕ) (t : ℝ) := pullVec (P.F n t) (w t)

/-- The passenger bounds and equation needed for the pure-diffusion reading. -/
structure Quiet (y : R3) (w : ℝ → VF) (c : ℂ) : Prop where
  sample (n) : n < 6 → ∀ t ∈ interval n, Sample v y (P.label w n t)
  diff (n) : n < 6 → P.Diffuses n (P.label w n) c

lemma label_start (w n) : P.label w n (tick n) = w (tick n) := by
  rw [label, (P.play n).start _ le_rfl, pullVec_id]

end Program

def initial (v : Venue) (y) (f : VF) (m : Meter) := pair v f (m.test v y 0)

def forecast (z : Meter → ℂ) (m : Meter) (c : ℂ) (r : ℝ) : ℂ :=
  z m + c * (((m.bit * r : ℝ) : ℂ) * z horizontal)

namespace Program

variable {v : Venue} (P : Program v) (y : R3) (w : ℝ → VF) (c : ℂ)

def error (m : Meter) (n : ℕ) (t : ℝ) : ℂ :=
  pair v (P.label w n t) (m.test v y n) -
    forecast (initial v y (w (tick 0))) m c (P.clock n y t)

lemma hor (n t) : P.error y w c horizontal n t =
    pair v (P.label w n t) (horizontal.test v y n) - initial v y (w (tick 0)) horizontal := by
  simp [error, forecast, bit]

lemma error_start (m) : P.error y w c m 0 (tick 0) = 0 := by
  simp [error, forecast, label_start, clock, initial]

lemma forecast_deriv (z m n) :
    HasDerivR (fun t => forecast z m c (P.clock n y t))
      (fun t => c * (((m.bit * P.total n y t : ℝ) : ℂ) * z horizontal)) (interval n) := by
  have h (t) := (((P.clock_deriv n y t).const_mul m.bit).ofReal_comp.mul_const
      (z horizontal)).const_mul c |>.const_add (z m)
  exact ⟨fun t _ => (h t).continuousAt.continuousWithinAt,
    fun t _ => (h t).hasDerivWithinAt⟩

variable [ImpulseTheory]
variable {P y w c}

namespace Quiet

lemma seam (h : P.Quiet y w c) (m) {n} (hn : n < 6) :
    ‖P.error y w c m (n+1) (tick (n+1)) - P.error y w c m n (tick (n+1))‖ ≤
      v.E ^ (-1000 : ℝ) := by
  have ht : tick (n+1) ∈ interval n := ⟨tick_mono (Nat.le_succ n), le_rfl⟩
  rw [error, error, label_start, clock_join, sub_sub_sub_cancel_right]
  exact P.endpoint_read m n (h.sample n hn _ ht)

variable (h : P.Quiet y w c) (m : Meter)
include h

private lemma slope {n} (hn : n < 6)
    (hs : ∀ t ∈ interval n, ‖(m.bit : ℂ) * P.error y w c horizontal n t‖ ≤ v.E ^ (-20 : ℝ)) :
    ∀ t ∈ interval n, ‖P.error y w c m n t - P.error y w c m n (tick n)‖ ≤
      v.E ^ (-20.7 : ℝ) := by
  intro u hu
  have d := h.diff n hn
  have deriv := d.rule (m.silk v y n)
  refine ((deriv.sub (P.forecast_deriv y c (initial v y (w (tick 0))) m n)).norm_sub_left
    (C := v.E ^ (-20.7 : ℝ)) ?_ hu).trans
    (mul_le_of_le_one_right (by pay) ((sub_le_sub_right hu.2 _).trans (step_range n).2))
  intro t ht'
  have ht := Ico_subset_Icc_self ht'
  have s := h.sample n hn t ht
  rw [Pi.sub_apply, total, ← mul_sub, norm_mul, Finset.mul_sum, Complex.ofReal_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (Finset.sum_le_sum (g := fun _ => v.E ^ (-20.72 : ℝ)) ?_)) (norm_nonneg _)).trans
    (by simp; pay [d.viscosity])
  intro i _
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add
    (P.response m ht (d.fields t i) s) le_rfl).trans ?_)
  rw [← mul_sub, Complex.ofReal_mul, mul_comm (m.bit : ℂ), mul_assoc, norm_mul, ← P.hor y w c]
  pay [hs t ht, P.rate_le n t i s.site]

private lemma track_of
    (hs : ∀ n < 6, ∀ t ∈ interval n,
      ‖(m.bit : ℂ) * P.error y w c horizontal n t‖ ≤ v.E ^ (-20 : ℝ)) :
    ∀ n < 6, ∀ t ∈ interval n, ‖P.error y w c m n t‖ ≤ v.E ^ (-20.5 : ℝ) := by
  intro n hn t ht
  let x j := P.error y w c m j (tick j)
  have step {j} (hj : j < n) : dist (x j) (x (j+1)) ≤ v.E ^ (-20.6 : ℝ) := by
    have ji := hj.trans hn
    rw [dist_comm, dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add (h.seam m ji)
      (h.slope m ji (hs j ji) _ ⟨tick_mono (Nat.le_succ j), le_rfl⟩)).trans (by pay))
  have steps := dist_le_range_sum_of_dist_le n (d := fun _ => _) step
  simp [x, error_start] at steps
  exact (norm_le_norm_sub_add ..).trans ((add_le_add (h.slope m hn (hs n hn) t ht) steps).trans
    (by pay [show (n : ℝ) ≤ 6 by exact_mod_cast hn.le]))

/-- First track horizontal by its initial value — then vertical
needs this estimate because we predicted a rate based on that *initial*
horizontal value, not the current horizontal reading. -/
lemma track : ∀ n < 6, ∀ t ∈ interval n, ‖P.error y w c m n t‖ ≤ v.E ^ (-20.5 : ℝ) := by
  have safe := h.track_of horizontal (fun n hn t ht => by simp [bit]; pay)
  exact h.track_of m (fun n hn t ht => by pay [m.bit_le, safe n hn t ht])

/-! ### The three readings -/

variable {φ : VF} {r : ℝ → ℂ} (test : ProbeForm v φ)
  (near : ∀ j, ∀ t ∈ tips j, ‖r t - P.reading (w t) φ‖ ≤ v.E ^ (-30 : ℝ))
include test near

lemma tips_track (j) {t} (ht : t ∈ tips j) :
    ‖r t - forecast (initial v y (w (tick 0))) (meter (atTip j)) c
      (P.clock (atTip j) y t)‖ ≤ v.E ^ (-20 : ℝ) := by
  have hn := atTip_lt j
  have hi := tips_interval j ht
  have tip := P.tip_read test j ht (h.sample _ hn _ hi)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (near j t ht)
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add tip (h.track (meter (atTip j)) _ hn _ hi)))).trans (by pay))

lemma first {t} (ht : t ∈ tips 0) :
    ‖r t - initial v y (w (tick 0)) horizontal‖ ≤ v.E ^ (-20 : ℝ) := by
  simpa [meter, forecast, bit] using h.tips_track test near _ ht

lemma signal {t u t'} (ht : t ∈ tips 0) (hu : u ∈ tips 1) (ht' : t' ∈ tips 2) :
    ‖(v.E : ℂ) ^ 12 / 6 * (r t' - r u) - c * r t‖ ≤ v.E ^ (-7 : ℝ) := by
  let z := initial v y (w (tick 0))
  let d := P.dial y (tick 4)
  let g := (v.E : ℂ) ^ 12 / 6
  have e₀ := h.first test near ht
  have e₁ := h.tips_track test near _ hu
  have e₂ := h.tips_track test near _ ht'
  change ‖r t - z horizontal‖ ≤ _ at e₀
  change ‖r u - forecast z vertical c 0‖ ≤ _ at e₁
  change ‖r t' - forecast z vertical c d‖ ≤ _ at e₂
  simp only [forecast, bit, one_mul, Complex.ofReal_zero, zero_mul, mul_zero, add_zero] at e₁ e₂

  have s₀ := h.sample 0 (by decide) _ ⟨le_rfl, tick_mono (Nat.le_succ 0)⟩
  rw [label_start] at s₀
  have sz : ‖z horizontal‖ ≤ v.E ^ (0.02 : ℝ) := s₀.read horizontal 0
  have small : ‖g * d - 1‖ ≤ v.E ^ (-40 : ℝ) := by
    have h' := P.calibrated s₀.site
    rwa [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one] at h'
  change ‖g * _ - _‖ ≤ _
  rw [show g * (r t' - r u) - c * r t =
      g * ((r t' - (z vertical + c * (d * z horizontal))) - (r u - z vertical)) -
      c * (r t - z horizontal) + (g * d - 1) * c * z horizontal by ring]
  pay [e₀, e₁, e₂, sz, small, (h.diff 0 (by decide)).viscosity]

end Quiet
end Program

end VorticityPreparation.LocalizedVorticity.Glass

end

end OAI.MathematicalPhysics.NavierStokes
