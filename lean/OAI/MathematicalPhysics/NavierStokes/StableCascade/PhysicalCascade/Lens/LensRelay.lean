module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.Harmonic.SolidHarmonic.Recenter

/-!
# Relay

The two velocity transfers of GH.e1. We price inward and outward
truncation on balls/shells, then apply them to snapshot predictions.
The resulting one-edge charges (`Exposure.inbound`, `.outbound`)
are used across different films for the full display.
Additionally we verify the inner prediction profile (`Profiled`).
-/

open OAI.Analysis.VectorCalculus

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.PhysicalCascade.Lens

open Analysis.AsymptoticField Set Metric Filter
open scoped FastVector ContDiff

/-!
## Through the incoming aperture

Taylor tail estimate of GH.e1, in a form using the aperture
reading (itself exact on potential flows), and not requiring
the curl to vanish exactly.

Working with the combined older incident polynomial and emitting
site's own Biot-Savart field, rather than estimating just the
latter's truncation, will have the same power savings.
-/

section
open VJet

/-- Subtract the velocity of the locally trimmed curl. -/
private theorem gradient_part [KernelTheory] :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : R3 → R3} {r ε : ℝ}, 0 < r →
      ContDiff ℝ ∞ v → coordDivergence v = 0 →
      (∀ x ∈ closedBall 0 (2 * r), ‖curl v x‖ ≤ ε) →
      ∃ w, Continuous w ∧ IsPotentialOn w (ball 0 r) ∧
        ∀ x, ‖v x - w x‖ ≤ C * r * ε := by
  have hp := Bog.one_le_totalCost
  have hn := kernelCost_pos (C := newtonC)
  refine ⟨kernelCost newtonC * 2 * (Bog.totalCost * 2 ^ 2), by positivity, ?_⟩
  intro v r ε hr hv hd he
  have h : r < 2 * r := by linarith
  have hcurl : ContDiff ℝ ∞ (curl v) := contDiff_curl hv (by decide)
  have e := Bog.trim_full ℝ 0 hr h
  let q := trim 0 r (2 * r) (curl v)
  have hq : ContDiff ℝ ∞ q :=
    contDiff_iff_contDiffAt.mpr fun x =>
      e.smooth le_rfl (fun _ _ => hcurl.contDiffAt) x trivial
  have hqd : coordDivergence q = 0 := Bog.trim_solution hr h
    (fun _ _ => (hcurl.of_le (by decide)).contDiffAt)
    (fun _ _ => coordDivergence_curl (hv.of_le (by decide)).contDiffAt)
  have hsupp : Function.support q ⊆ closedBall 0 (2 * r) := Bog.trim_support hr h
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hsupp
  have hb := contDiff_biotSavart (L := 0) hq (.inr hc)
  refine ⟨fun x => v x - biotSavart 0 q x, (hv.sub hb).continuous, ?_, ?_⟩
  · intro x hx
    have a := hv.differentiable (by decide)
    have b := hb.differentiable (by decide)
    refine ⟨((hv.sub hb).of_le (by decide)).contDiffAt, .of_forall fun y => ?_, ?_⟩
    · rw [coordDivergence_op.sub (a y) (b y), hd,
        coordDivergence_biotSavart (hq.of_le (by decide)) (.inr hc), sub_self]
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [curl_op.sub (a y) (b y), curl_biotSavart_solenoidal (hq.of_le (by decide)) hc hqd]
      exact sub_eq_zero.mpr (Bog.trim_inside hr h (ball_subset_closedBall hy)).symm
  · intro x
    rw [sub_sub_cancel, biotSavart_eq_conv]
    refine (bsKernel_bound.ball_norm hq.continuous hsupp (by positivity)
      (fun y => e.norm_le hcurl.continuous.continuousOn he y trivial) x).trans ?_
    rw [Bog.trimCost, show 2 * r - r = r by ring, mul_div_cancel_right₀ _ hr.ne']
    exact le_of_eq (by ring)

variable [HarmTheory] [HarmFrame]

private theorem perturb (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v w : R3 → R3} {r A : ℝ} {x}, 0 < r →
      Continuous v → Continuous w → (∀ y, ‖v y - w y‖ ≤ A) →
      ‖x‖ ≤ r →
      ‖(inAt d r v).eval (r⁻¹ • x) - (inAt d r w).eval (r⁻¹ • x)‖ ≤ C * A := by
  obtain ⟨C₀, h⟩ := (isCompact_closedBall (0:R3) 1).exists_bound_of_continuousOn
    (contDiff_evalL d).continuous.continuousOn
  let C := max C₀ 1
  have hC : 0 < C := by positivity
  refine ⟨C * readC d, mul_pos hC (readC_pos d), ?_⟩
  intro v w r A x hr hv hw he hx
  have h' : ‖r⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ hr, mul_one]
    exact hx
  have hc := (h _ (mem_closedBall_zero_iff.mpr h')).trans (le_max_left _ 1)
  have z : Continuous (fun y : R3 => r • y) := by fun_prop
  rw [eval, eval, ← map_sub, mul_assoc]
  refine ((evalL _).le_of_opNorm_le hc _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [inAt, inAt, ← fit_sub d (hv.comp' z).continuousOn (hw.comp' z).continuousOn]
  exact norm_fit_le d fun _ _ => he _

/-- Value accuracy of the inward reading in terms of aperture
ratio and local leakage. Uniform in the normalization radius. -/
theorem ball_quote [KernelTheory] (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : R3 → R3} {s r t A ε : ℝ} {x},
      0 < s → s ≤ r / 2 → 0 < t → ContDiff ℝ ∞ v → coordDivergence v = 0 →
      (∀ y ∈ ball 0 r, ‖v y‖ ≤ A) → (∀ y ∈ closedBall 0 (2 * r), ‖curl v y‖ ≤ ε) →
      ‖x‖ ≤ s →
      ‖v x - (readInAt d r t v).eval (t⁻¹ • x)‖ ≤ C * (A * (s / r) ^ (d + 1) + r * ε) := by
  obtain ⟨B, hB, b⟩ := gradient_part
  obtain ⟨P, hP, p⟩ := perturb d
  obtain ⟨T, hT, tail⟩ := taylor_tail d
  refine ⟨16 * (1 + T + P) * (1 + B), by positivity, ?_⟩
  intro v s r t A ε x hs hsr ht hv hd ha he hx
  have h : s < r := by linarith
  have hr := hs.trans h
  have hx' := hx.trans h.le
  obtain ⟨w, hw, hpot, hwv⟩ := b hr hv hd he
  have ha' y (hy : y ∈ ball 0 r) : ‖w y‖ ≤ A + B * r * ε := by
    have hh := hwv y
    rw [norm_sub_rev] at hh
    rw [add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hh (ha y hy))
  have t0 := tail hs hsr hpot ha' x (mem_closedBall_zero_iff.mpr hx)
  rw [zero_add] at t0
  have t1 := p hr hv.continuous hw hwv hx'
  rw [inAt_taylor d hr hpot, eval_scale, smul_inv_smul₀ hr.ne', norm_sub_rev] at t1
  rw [readInAt, eval_scale, smul_smul, show t / r * t⁻¹ = r⁻¹ by field_simp]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w x) _).trans ?_
  refine (add_le_add (hwv x)
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add t0 t1))).trans ?_
  have ratio := div_pos hs hr
  pay [pow_pos ratio (d + 1), pow_le_one₀ ratio.le ((div_le_one hr).mpr h.le) (n := d + 1),
    hr, hT, hB, hP, ha 0 (mem_ball_self hr), he 0 (mem_closedBall_self (by positivity))]

end

section

variable [Scale] [p : Params]

/-!
## Relay

One edge parent-child. We express signals, tails and the lag
(instantaneous vs secant boost correction) all in child coordinates.
-/

@[expose] section

/-- Scope for aperture readings in *both* directions. -/
def scope (i : ℕ) : Set R3 := closedBall 0 (2 * acr 1170 i)

def inSignal (i : ℕ) (s : Spot) : Flow :=
  {s.arm with u := s.flash}.vel (s.reg i + s.body)

def outSignal (i a : ℕ) (t : Spot) : Flow :=
  t.body + t.sing i a

def inTail (i : ℕ) (v : Flow) : Flow :=
  regular i (inward i v) - v

def outTail (i : ℕ) (v : Flow) : Flow :=
  singular i (outward i v) - v

def lagBoost (s : Spot) : R3 :=
  s.arm.l • transp s.arm.R (s.flash - s.arm.u)
end

theorem ahead (i) (s : Spot) (x) :
    s.forward i x = inSignal i s x + lagBoost s := by
  simp only [Spot.forward, inSignal, Frame.vel, Frame.space, lagBoost]
  rw [← smul_add, ← map_add, sub_add_sub_cancel]

section
open Calendar
variable [Calendar] {i a j : ℕ} {s t : Spot}

theorem receipt_in (he : Joined i a j s t) (hp : Positive i j) (x) :
    t.reg i x - s.forward i x = inTail i (inSignal i s) x - lagBoost s := by
  rw [ahead, ← sub_sub, Spot.reg, he.inward hp]
  rfl

theorem receipt_out (he : Joined i a j s t) (hp : Positive i j) (x) :
    s.sing i (a + 1) x - s.arm.symm.pull (t.body + t.sing i a) x =
    s.arm.symm.pull (outTail i (outSignal i a t)) x := by
  rw [Spot.sing, arriving, ite_eq_right (Nat.succ_ne_zero a), he.outward hp, outTail,
    Frame.pull_sub, Pi.sub_apply]
  rfl
end

/-!
### Degree choice

Uniform quotes; with an arbitrary price factor, for reuse in
normalized differences. The relevant aperture ratio is an inverse
power, even allowing some margin for interpolation over the cabin.
With the payload degree fixed by the ABI, we have room even measured
in viscosity powers. For the shell we keep an extra order of decay
out of this reckoning to earn the weight.
-/

class ReadPrices (i : ℕ) : Prop where
  ball {σ : ℝ} {v : Flow} {x} : 0 < σ →
    ContDiff ℝ ∞ v → coordDivergence v = 0 →
    (∀ y ∈ scope i, ‖v y‖ ≤ σ * high 954 i) →
    (∀ y ∈ scope i, ‖curl v y‖ ≤ σ / high 962 i) →
    ‖x‖ ≤ acr 1069 i →
    ‖inTail i v x‖ ≤ σ / high 961 i
  shell {σ : ℝ} {v : Flow} {x} : 0 < σ →
    VJet.Decays v (acr 1068 i) →
    (∀ y ∈ scope i, ‖v y‖ ≤ σ * high 954 i) →
    acr 1170 i ≤ ‖x‖ →
    ‖outTail i v x‖ ≤ σ / high 961 i / (1 + ‖x‖)

section
variable [Separated p]

private theorem truncation {i : ℕ} [Funded i] {r u : ℝ}
    (hr : 0 < r) (hr' : r ≤ acr 1069 i) (hu : acr 1170 i ≤ u) :
    let e := (r / u) ^ (p.K 1070 + 1)
    0 < e ∧ e ≤ (high 962 i)⁻¹ := by
  refine ⟨pow_pos (by bank [hu, hr]) _, ?_⟩
  have h : r / u ≤ acr 1069 i / acr 1170 i := by bank [hr, hr', hu]
  apply (pow_le_pow_left₀ (by bank [hu, hr]) h _).trans
  rw [← Pi.div_apply, ← scalePower_sub, ← Pi.pow_apply, ← scalePower_mul_natCast,
    Nat.cast_add, Nat.cast_one]
  bank []

theorem read_prices [HarmTheory] [HarmFrame] [HarmShift] [KernelTheory] :
    Ev i, ReadPrices i := by
  obtain ⟨B, hB, b⟩ := ball_quote (p.K 1070)
  obtain ⟨S, hS, s⟩ := VJet.exterior_tail (p.K 1070)
  have late := holds_le_scalePower (p.S_pos 67)
  filter_upwards [eventually_funded, late B, late S] with i _ b' s'
  constructor
  · intro σ v x hσ hv hd ha he hx
    rw [inTail, Pi.sub_apply, norm_sub_rev]
    have H : ball 0 (acr 1170 i) ⊆ scope i :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by bank []))
    apply (b (scalePower_pos ..) (by bank []) (scalePower_pos ..) hv hd
      (fun y hy => ha y (H hy)) he hx).trans
    bank [truncation (i := i) (scalePower_pos ..) le_rfl le_rfl, hB, b', hσ]
  · intro σ v x hσ hv ha hx
    rw [outTail, Pi.sub_apply, norm_sub_rev, singular_outer _ hx]
    obtain ⟨y, hy, cost⟩ := s (r := acr 1170 i) (t := rc i)
      (scalePower_pos ..) (by bank []) (scalePower_pos ..) hv
    apply (cost x (by bank [hx])).trans
    rw [show p.K 1070 + 4 = p.K 1070 + 1 + 3 from rfl, pow_add]
    bank [truncation (show 0 < acr 1068 i by bank []) (by bank []) hx, hx, hS, s', hσ,
      ha y (mem_closedBall_zero_iff.mpr (by bank [hy]))]

/-!
## Reader scope prices

The charges incurred even when prediction is tested away from the
support of the display source. All the terms have a cheap gradient
price on their evaluation domains. For regular and body terms used
across an aperture we use the stamp (not pose-dependent depletion of
the domain).
-/

variable {i : ℕ}

theorem room_rc {x : R3} (hx : x ∈ cabin i) : ‖x‖ ≤ rc i :=
  (show ‖x‖ ≤ acr 1068 i from hx).trans (scalePower_mono (by separate) i)

end

open Calendar

variable [Calendar] [Cinema]

/-- Lit snapshot. -/
structure Exposure (i a j : ℕ) (s : Spot) : Prop where
  seen : Seen i a j s
  pos : Positive i j

namespace Exposure

variable {i a j : ℕ} {s : Spot} (hs : Exposure i a j s)

include hs

variable [Almanac] [Markers] [Snapshots i]

theorem store : Stored i s.q := Snapshots.store hs.seen

theorem armed : Armed i a j s := Snapshots.armed hs.seen

theorem duration : 0 < s.duration := hs.armed.duration_pos.mpr hs.pos

theorem k : ‖s.K‖ ≤ vpow 0.00001 i := hs.armed.regular hs.pos

theorem claim (ha : 0 < a) : ‖s.J‖ ≤ vpow 0.00001 i :=
  hs.armed.singular hs.pos ha

theorem place (ha : 0 < a) : Position i (time i a j) s.arm :=
  hs.armed.place (.inl ha)

theorem angle (ha : 0 < a) : Bearing i (time i a j) s.arm :=
  hs.armed.bearing ha hs.pos

variable [Separated p] [Funded i]

theorem inv (ha : 0 < a) : s.arm.l⁻¹ ≤ big 260 i := by
  bank [s.arm.pos, (Eyelet.length (hs.place ha)).1]

theorem shrink (ha : 0 < a) : s.arm.l ≤ 1 := by
  bank [s.arm.pos, (Eyelet.length (hs.place ha)).2]

theorem un (ha : 0 < a) : ‖s.arm.u‖ ≤ big 261 i :=
  Eyelet.u (hs.angle ha)

variable [Stamped i] {x : R3}

theorem center (ha : 0 < a) : ‖s.arm.c‖ ≤ acr 1062 i :=
  Eyelet.center_small (time_pockets ha.ne') (hs.place ha)

/-- Reading from the parent probes the pocket. -/
theorem probe_scope (ha : 0 < a) (hx : x ∈ scope i) :
    ‖s.arm.space x‖ ≤ rc i ∧ 0.009 ≤ E i (time i a j) (s.arm.space x) := by
  cases a with
  | zero => exact absurd ha (lt_irrefl _)
  | succ a =>
    have g : x ∈ inside i a j :=
      le_trans (by norm_num) (Stamped.inscribed (time_season ..)
        ((mem_closedBall_zero_iff.mp hx).trans (by bank [])))
    exact ⟨room_rc (inward_map (hs.place ha) g), through (hs.place ha) g⟩

theorem distal (ha : 0 < a) (hx : x ∈ outside i a j) :
    8 * acr 1170 i ≤ ‖s.arm.symm.space x‖ ∧ ‖x‖ ≤ 4 * ‖s.arm.symm.space x‖ := by
  have h := Eyelet.inverse_far (hs.place ha) (hx ha)
  have d := Eyelet.inverse_gap (f := s.arm) x
  rw [dist_eq_norm] at d
  refine ⟨by bank [h], ?_⟩
  bank [h, d, s.arm.pos, hs.center ha, hs.shrink ha, norm_le_norm_sub_add x s.arm.c]

/-! Pricing. Keep a common scope for billing below. -/
variable [Valve i] [KernelTheory] [Purse i]


omit [Stamped i] [Valve i] in
theorem body : Body i s.q := receipt hs.store

omit [Funded i] [Stamped i] [KernelTheory] [Purse i] in
theorem reg (hx : ‖x‖ ≤ rc i) :
    JetBoundAt (m + 2) 1 1 (s.reg i) x (vpow 0.00002 i) :=
  (Valve.tend s.K hx).weaken (by bank [hs.k])

omit [Stamped i] [KernelTheory] [Purse i] in
theorem sing (x) : JetBoundAt (m + 2) 1 1 (s.sing i a) x (vpow 0.00002 i) := by
  rcases a.eq_zero_or_pos with rfl | ha
  · rw [Spot.sing, arriving, ite_eq_left rfl]
    exact JetBoundAt.zero.weaken (by bank [])
  rw [Spot.sing, arriving, ite_eq_right ha.ne']
  exact (pull_jet s.J ((hs.inv ha).trans (by bank [])) x).weaken (by bank [hs.claim ha])

section

omit [Stamped i]

theorem low (hx : ‖x‖ ≤ rc i) :
    JetBoundAt 1 1 1 (s.reg i + s.body) x (vpow 0.00003 i) :=
  (((hs.reg hx).order (by decide)).add
    (hs.body.cheap x trivial)).weaken (by bank [])

theorem high_bill (hx : ‖x‖ ≤ rc i) :
    JetBoundAt m 1 1 (s.reg i + s.body) x (high 948.3 i) :=
  (((hs.reg hx).order (by decide)).add
    (hs.body.jet _ trivial)).weaken (by bank [])

theorem forward (ha : 0 < a) (hx : ‖s.arm.space x‖ ≤ rc i) :
    JetBoundAt 1 1 1 (s.forward i) x (vpow 0.00004 i) := by
  refine (Frame.jet_vel s.arm
    ((hs.low hx).shrink ((mul_one _).le.trans (hs.shrink ha)))).weaken ?_
  bank [s.arm.pos, hs.shrink ha, hs.un ha]

theorem forward_high (ha : 0 < a) (hx : ‖s.arm.space x‖ ≤ rc i) :
    JetBoundAt m 1 1 (s.forward i) x (high 948.4 i) := by
  refine (Frame.jet_vel s.arm
    ((hs.high_bill hx).shrink ((mul_one _).le.trans (hs.shrink ha)))).weaken ?_
  bank [s.arm.pos, hs.shrink ha, hs.un ha]

end

omit [KernelTheory] [Purse i] in
/-- Compare arriving fields through coefficient and frame changes; the
frame fee can afford a larger loss than the coefficient fee here. -/
theorem shift {f : Frame} {k : Aperture} {δ ε : ℝ}
    (hd : 0 ≤ δ) (hk : 0 < a → ‖k - s.J‖ ≤ δ)
    (h : 0 < a → Aligned f s.arm ε) (he : ε ≤ (big 288 i)⁻¹)
    (hx : ‖x‖ ≤ big 285 i) :
    JetBoundAt 1 1 1 (arriving i a f k - s.sing i a) x
      (big 262 i * δ + vpow 0.003 i * √ε) := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simp only [Spot.sing, arriving, ite_true, sub_self]
    exact JetBoundAt.zero.weaken (by bank [hd, Real.sqrt_nonneg ε])
  simp only [Spot.sing, arriving, ite_eq_right ha.ne']
  have hg := hs.inv ha
  have al := h ha
  have hf : f.l⁻¹ ≤ big 261 i := by
    have r : ε ≤ s.arm.l / 2 := by bank [he, hg, s.arm.pos, al.scale]
    have : s.arm.l / 2 ≤ f.l := by linarith only [r, (abs_le.mp al.scale).1]
    bank [this, f.pos, s.arm.pos, hg]
  rw [← sub_add_sub_cancel _ (f.symm.pull (singular i s.J)),
    ← Frame.pull_sub, ← singular_sub]
  refine (((pull_jet _ hf _).order (by decide)).weaken (by bank [hk ha])).add ?_
  rw [← Frame.vel_still, ← Frame.vel_still]
  have hf' : f.l⁻¹ ≤ big 286 i := hf.trans (by bank [])
  have hg' : s.arm.l⁻¹ ≤ big 286 i := hg.trans (by bank [])
  have tr : Tracking f.symm.still s.arm.symm.still (big 287 i * ε) :=
    ⟨(inverse al hf' hg' ((hs.center ha).trans (by bank []))).same rfl rfl,
      by simp; bank [al.scale]⟩
  have hu : JetBoundOn 2 1 1 (singular i s.J) univ (vpow 0.0001 i) :=
    fun _ _ => ((Valve.fill s.J _).order (by decide)).weaken (by bank [hs.claim ha])
  exact (displacement tr (by bank [al.scale, he]) hf' hg' (by simp; bank []) hx hu
    convex_univ (mapsTo_univ ..) (mapsTo_univ ..)).weaken (by bank [al.scale])

variable [HarmTheory]

omit [Stamped i] [Valve i] in
private theorem net :
    ContDiff ℝ ∞ (s.reg i + s.body) ∧
    coordDivergence (s.reg i + s.body) = 0 ∧ curl (s.reg i + s.body) = s.q := by
  have hr : ContDiff ℝ ∞ (s.reg i) := regular_smooth s.K
  have hb : ContDiff ℝ ∞ s.body := hs.body.higher.smooth
  have er := hr.differentiable (by decide)
  have eb := hb.differentiable (by decide)
  refine ⟨hr.add hb, funext fun x => (coordDivergence_op.add (er x) (eb x)).trans ?_,
    funext fun x => (curl_op.add (er x) (eb x)).trans ?_⟩
  · have zr : coordDivergence (s.reg i) x = 0 := (regular_pot s.K).coordDivergence_zero
    have zb : coordDivergence s.body = 0 := hs.body.sol
    rw [zr, zb, zero_add]
  · have zr : curl (s.reg i) x = 0 := (regular_pot s.K).curl_zero
    have zb : curl s.body = s.q := hs.body.curl
    rw [zr, zb, zero_add]

/-!
## Earning the profile

Uses the body and signal bills, not any comparisons or observation
charges across the walk.
-/

private theorem focus [HarmFrame] : Focused i a j s := by
  obtain ⟨hr, hd, hc⟩ := net hs
  have ht : ContDiff ℝ ∞ (s.sing i a) := arriving_smooth ..
  have er := hr.differentiable (by decide)
  have et := ht.differentiable (by decide)
  have rx {x} (hx : x ∈ work i a j) : ‖x‖ ≤ rc i :=
    room_rc hx.1
  refine ⟨hr.add ht, ?_, ?_, ?_, ?_⟩
  · have zt : coordDivergence (s.sing i a) = 0 := arriving_sol ..
    funext x
    refine (coordDivergence_op.add (er x) (et x)).trans ?_
    rw [hd, zt, Pi.zero_apply, zero_add]
  · intro x hx
    refine (curl_op.add (er x) (et x)).trans ?_
    rw [hc, add_eq_left]
    refine arriving_curl s.J (fun ha => ?_)
    apply lt_of_lt_of_le _ (Eyelet.inverse_far (hs.place ha)
      ((arena_zone (work_arena hx)).2 ha))
    bank []
  · intro x hx
    exact ((hs.low (rx hx)).add ((hs.sing x).order (by decide))).weaken (by bank [])
  · intro A k j' x hk hj hA hx
    rw [add_sub_add_comm, Spot.reg, ← regular_sub]
    have hx' := rx (fit_work hx)
    exact (((Valve.tend _ hx').order (by decide)).add
      (hs.shift (by bank []) hj hA (by bank []) (hx'.trans (by bank [])))).weaken (by bank [hk])

/-!
## Receiving older light

One regular transfer of GH.e1. In addition to cabin-plane truncation
with leakage, we account for boosts.
-/

omit [Stamped i] [Valve i] in
theorem regularity :
    ContDiff ℝ ∞ (inSignal i s) ∧
    coordDivergence (inSignal i s) = 0 ∧ curl (inSignal i s) = s.arm.vort s.q := by
  obtain ⟨hr, hd, hc⟩ := net hs
  have h := hr.differentiable (by decide)
  refine ⟨Frame.smooth_vel _ hr, ?_, ?_⟩
  · funext y; rw [inSignal, Frame.divg_vel _ h, hd, Pi.zero_apply, mul_zero]; rfl
  · rw [inSignal, Frame.curl_vel _ h, hc]; rfl

omit [Stamped i] [Valve i] [KernelTheory] [Purse i] [HarmTheory] in
private theorem lag (ha : 0 < a) : ‖lagBoost s‖ ≤ chilly 0.05 i := by
  rw [lagBoost, norm_smul_of_nonneg s.arm.pos.le, s.arm.rot.transpose.norm]
  bank [s.arm.pos, hs.shrink ha, hs.armed.flash]

variable [ReadPrices i]

theorem receive (ha : 0 < a) (hx : ‖x‖ ≤ acr 1069 i) :
    ‖inTail i (inSignal i s) x‖ ≤ 1 / high 961 i := by
  obtain ⟨hr, hd, hc⟩ := hs.regularity
  refine ReadPrices.ball one_pos hr hd ?_ ?_ hx
  · intro y hy
    rw [eq_sub_iff_add_eq.mpr (ahead i s y).symm]
    bank [(hs.forward ha (hs.probe_scope ha hy).1).norm_le, hs.lag ha]
  · intro y hy
    have b := Snapshots.tail hs.seen ha (le_trans (by norm_num) (hs.probe_scope ha hy).2)
    rw [hc, Frame.norm_vort]
    bank [b, s.arm.pos, hs.shrink ha]

omit hs

/-- Inward truncation charge. -/
theorem inbound (hs : Exposure i (a + 1) j s) {t} (he : Joined i a j s t)
    (hx : x ∈ cabin i) :
    ‖t.reg i x - s.forward i x‖ ≤ (high 958.8 i)⁻¹ := by
  rw [receipt_in he hs.pos]
  have ha := Nat.succ_pos a
  bank [hs.receive ha (le_trans hx (by bank [])), hs.lag ha]

/-!
## Receiving younger light

One singular transfer of GH.e1. Unlike reading *all* younger contributions
at once, we truncate only the child's field and its own incoming singular
term, and use convergence down the panel with a spatial weight; see the
geometry comparison.

The key to working one step at a time is that in child coordinates
*both* emitting terms enjoy cubic decay and small amplitude already
on a neighborhood of the cabin boundary. For the singular term
the pole is safely inside that cabin; at the boundary we're
actually already far out in grandchild units.
-/

variable [HarmFrame]

open Asymptotics Bornology

variable [HarmShift]

omit [Valve i] [KernelTheory] [Purse i] [ReadPrices i] in
private theorem sing_tail (hs : Exposure i a j s) :
    VJet.Decays (s.sing i a) (acr 1068 i) := by
  have far (ha : 0 < a) (x) (hx : acr 1068 i < ‖x‖) :
      ‖x‖ ≤ (rc i)⁻¹ * ‖s.arm.symm.space x‖ := by
    rw [Eyelet.inverse_gap, dist_eq_norm]
    bank [hx, s.arm.pos, hs.center ha, (Eyelet.length (hs.place ha)).2,
      norm_le_norm_sub_add x s.arm.c]
  have far' (ha : 0 < a) (x) (hx : acr 1068 i < ‖x‖) :
      acr 1170 i < ‖s.arm.symm.space x‖ := by bank [far ha x hx, hx]
  constructor
  · intro x hx
    have sm : ContDiff ℝ ∞ (s.sing i a) := arriving_smooth ..
    refine ⟨(sm.of_le (by decide)).contDiffAt, .of_forall fun y => ?_, ?_⟩
    · exact congrFun (arriving_sol ..) y
    · have hx' : acr 1068 i < ‖x‖ := hx
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx')] with y hy
      exact arriving_curl s.J (fun ha => far' ha y hy)
  · rcases a.eq_zero_or_pos with rfl | ha
    · rw [Spot.sing, arriving, ite_eq_left rfl]
      exact isBigO_zero _ _
    let y (x) := (rc i)⁻¹ • s.arm.symm.space x
    have late : ∀ᶠ x in cobounded R3, acr 1068 i < ‖x‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (acr 1068 i))
    have dist : ∀ᶠ x in cobounded R3, ‖x‖ ≤ ‖y x‖ := by
      filter_upwards [late] with x hx
      rw [norm_smul_of_nonneg (by bank [])]
      exact far ha x hx
    have hy : Tendsto y (cobounded R3) (cobounded R3) :=
      tendsto_norm_atTop_iff_cobounded.mp
        (tendsto_atTop_mono' _ dist tendsto_norm_cobounded_atTop)
    obtain ⟨C, hC, b⟩ := ((VJet.decays_outer s.J).decay.comp_tendsto hy).exists_pos
    refine isBigO_iff.mpr ⟨s.arm.symm.l * C, ?_⟩
    filter_upwards [late, dist, b.bound] with x hx hxy hb
    rw [Spot.sing, arriving, ite_eq_right ha.ne', Frame.norm_pull,
      singular_outer _ (far' ha x hx).le]
    refine (mul_le_mul_of_nonneg_left hb s.arm.symm.pos.le).trans ?_
    simp only [Function.comp_apply]
    bank [hx, hxy, hC, s.arm.symm.pos]

include hs

omit [Valve i] [ReadPrices i] in
theorem transmit :
    Continuous (outSignal i a s) ∧ VJet.Decays (outSignal i a s) (acr 1068 i) := by
  have b : VJet.Decays s.body (acr 1068 i) :=
    VJet.biotSavart_decays (scalePower_pos ..) hs.store.smooth
      (hs.store.support_ball.trans (closedBall_subset_closedBall (by bank [])))
      hs.store.sol
  exact ⟨hs.body.higher.smooth.continuous.add (arriving_smooth ..).continuous, b.add (sing_tail hs)⟩

theorem emit (hx : acr 1170 i ≤ ‖x‖) :
    ‖outTail i (outSignal i a s) x‖ ≤ 1 / high 961 i / (1 + ‖x‖) :=
  ReadPrices.shell one_pos hs.transmit.2 (fun y _ =>
    (norm_add_le_of_le (hs.body.jet y trivial).norm_le (hs.sing y).norm_le).trans
      (by bank [])) hx

omit hs

/-- Outward truncation charge. -/
theorem outbound (hs : Exposure i (a + 1) j s) {t} (ht : Exposure i a j t)
    (he : Joined i a j s t)
    (hx : x ∈ outside i (a + 1) j) :
    ‖s.sing i (a + 1) x - s.arm.symm.pull (t.body + t.sing i a) x‖ ≤
      (high 958.8 i)⁻¹ / (1 + ‖x‖) := by
  rw [receipt_out he hs.pos, Frame.norm_pull, Frame.l_symm]
  have ha := Nat.succ_pos a
  have h := hs.distal ha hx
  bank [ht.emit (le_trans (by bank []) h.1), s.arm.pos, hs.inv ha, h]

end Exposure
end

theorem profileStep [HarmFrame] [HarmTheory] [KernelTheory] :
    WStep (Classic Recorded) (: Profiled) := by
  filter_upwards [eventually_isSeparated]
  intros
  constructor
  filter_upwards [eventually_funded, Classic.good, Recorded.good,
    valves, purse] with i _ _ _ _ _
  exact ⟨fun hs hp => Exposure.focus ⟨hs, hp⟩,
    fun h => receipt_change h, local_price⟩

end StableCascade.PhysicalCascade.Lens

end

end OAI.MathematicalPhysics.NavierStokes
