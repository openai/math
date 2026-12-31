module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ReturnTheory
import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Limits
import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Zoom
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Limiting frames and common epoch state

Paper V §§9.1, 9.2 and ancient extraction part of §9.3.
-/

open OAI.Analysis.LorentzSpace OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp
  Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Filter Set Topology
open Real (sqrt exp log)

variable {ν n P : ℝ} {p q : Plume ν} {σ : ℕ} {A : Set (Plume ν)}

/-!
## Phase and orientation of a history

Paper V §9.1, Lemma 9.1: `Locks.exists_frames`. Here we need locking of
child center and duration only at the granularity of whole epochs, and
use a recursion for normalized remaining time parallel to that for the
offset.
-/

namespace Plume.Good

variable (g : p.Good n P)

include g

theorem L_rec (i : ℕ) :
    p.L i ^ 2 = 2 * p.duration i + p.μ i ^ 2 * p.L (i+1) ^ 2 := by
  rw [L, duration, μ, L, div_pow, g.r_sq, div_pow, div_pow, g.r_sq]
  have := g.pos i
  have := g.pos (i+1)
  field_simp
  ring

theorem b_rec (i : ℕ) :
    p.b i = p.step i + p.μ i • p.R i (p.b (i+1)) := by
  rw [step, b, R, b, map_smul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  simp only [LinearIsometryEquiv.inv_def, LinearIsometryEquiv.apply_symm_apply]
  have : p.μ i * (p.ℓ (i+1))⁻¹ = (p.ℓ i)⁻¹ := by
    have := g.pos (i+1)
    unfold μ
    field_simp
  rw [smul_smul, this, ← smul_add, ← map_add]
  rw [add_comm (_ - _), sub_add_sub_cancel]

end Plume.Good

/-- A bounded backward recurrence with decaying source. -/
theorem Decays.of_half {u e : ℕ → ℝ} (he : Decays e) {B : ℝ} (hu : ∀ i, u i ≤ B)
    (step : ∀ i, u i ≤ e i + 1/2 * u (i+1)) : Decays u := by
  obtain ⟨r, hr, C, hC, h⟩ := Decays.geometric_iff.mp he
  refine Decays.geometric_iff.mpr ⟨r, hr, 2*C, by positivity, fun i => ?_⟩
  have hr0 := hr.1
  let v i := u i - 2*C * r^i
  have hb : BddAbove (range v) := ⟨B, by
    rintro _ ⟨k, rfl⟩; exact (sub_le_self _ (by positivity)).trans (hu k)⟩
  have hb' : (⨆ k, v k) ≤ 1/2 * ⨆ k, v k := by
    refine ciSup_le fun k => le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_ciSup hb (k+1)) (by norm_num))
    have : C * r^(k+1) ≤ C * r^k := by
      rw [pow_succ]
      gcongr
      exact mul_le_of_le_one_right (by positivity) hr.2.le
    dsimp [v]
    linarith [h k, step k]
  exact sub_nonpos.mp ((le_ciSup hb i).trans (by linarith))

theorem dist_scaled_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} {x y : X} {A B : ℝ} (ha : ‖a‖ ≤ A) (hy : ‖y‖ ≤ B) :
    dist (a • x) (b • y) ≤ B * dist a b + A * dist x y := by
  refine (dist_triangle _ (a • y) _).trans ?_
  rw [dist_smul₀, add_comm, dist_eq_norm (a • y), ← sub_smul, norm_smul, mul_comm _ ‖y‖,
    ← dist_eq_norm]
  gcongr

theorem dist_rot_le (U V : O3) (x : R3) {y : R3} (hy : ‖y‖ ≤ P) :
    dist (U x) (V y) ≤ P * dist U V + dist x y := by
  refine (dist_triangle _ (U y) _).trans ?_
  rw [U.dist_map, add_comm, dist_eq_norm (U y), O3.dist_eq, mul_comm P]
  exact add_le_add_left (((O3.op U - O3.op V).le_opNorm y).trans (by gcongr)) _

namespace Plume.LocksWith

variable (hl : LocksWith p q σ) (hn : 4 ≤ n) (gp : p.Good n P) (gq : q.Good n P)
include hl hn gp gq

theorem center (hP : 0 ≤ P) : Decays fun i => dist (p.b i) (q.b (i+σ)) := by
  apply (hl.step.add ((hl.ratio.const_mul hP).add
    ((hl.rot.const_mul hP).const_mul (by norm_num : (0:ℝ) ≤ 1/2)))).of_half (B := P + P)
  · exact fun i => (dist_le_norm_add_norm ..).trans (add_le_add (gp.b_le i) (gq.b_le _))
  intro i
  rw [gp.b_rec i, gq.b_rec (i+σ), add_right_comm i 1 σ]
  apply (dist_add_add_le ..).trans
  rw [add_assoc (dist ..), add_assoc (P * _), ← mul_add]
  apply add_le_add le_rfl
  have hμ : ‖p.μ i‖ ≤ 1/2 := by
    rw [Real.norm_of_nonneg (gp.μ_pos i).le]
    exact gp.μ_le hn i
  refine (dist_scaled_le hμ (B := P) ?_).trans ?_
  · rw [LinearIsometryEquiv.norm_map]; exact gq.b_le _
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (dist_rot_le _ _ _ (gq.b_le _)) (by norm_num))

theorem length_sq : Decays fun i => dist (p.L i ^ 2) (q.L (i+σ) ^ 2) := by
  apply ((hl.duration.const_mul (by norm_num : (0:ℝ) ≤ 2)).add
    (hl.ratio.const_mul (by norm_num : (0:ℝ) ≤ 6))).of_half (B := 6)
  · intro i
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (sq_nonneg _)).trans (gp.L_sq_le _),
      (sub_le_self _ (sq_nonneg _)).trans (gq.L_sq_le _)⟩
  intro i
  rw [gp.L_rec i, gq.L_rec (i+σ), add_right_comm i 1 σ, add_assoc (2 * _)]
  apply (dist_add_add_le ..).trans
  apply add_le_add
  · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : ‖p.μ i ^ 2‖ ≤ 1/2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [gp.μ_le hn i, gp.μ_pos i]
  have hy : ‖q.L (i+σ+1) ^ 2‖ ≤ 6 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact gq.L_sq_le _
  refine (dist_scaled_le (x := p.L (i+1)^2) ha hy).trans ?_
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul, abs_of_pos (add_pos
    (gp.μ_pos i) (gq.μ_pos (i+σ)))]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [gp.μ_le hn i, gq.μ_le hn (i+σ)])

theorem length : Decays fun i => dist (p.L i) (q.L (i+σ)) := by
  refine (hl.length_sq hn gp gq).mono (Eventually.of_forall fun i => ?_)
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  apply le_mul_of_one_le_left (abs_nonneg _)
  exact ((gp.one_le_L i).trans (le_add_of_nonneg_right (gq.L_pos _).le)).trans (le_abs_self _)

end Plume.LocksWith

theorem common {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hne : A.Nonempty) (f : Plume ν → ℕ → X)
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ σ ≤ 1, Decays fun i => dist (f p i) (f q (i+σ))) :
    ∃ x, ∀ p ∈ A, Decays fun i => dist (f p i) x := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨x, hx⟩ := (h q hq q hq 1 le_rfl).converges
  exact ⟨x, fun p hp => (h p hp q hq 0 (by decide)).dist_trans hx⟩

theorem Decays.logDist {x : ℕ → ℝ} {a : ℝ} (hx : Decays fun i => dist (x i) a)
    (ha : 0 < a) : Decays fun i => dist (log (x i)) (log a) := by
  obtain ⟨c, hc, h⟩ := (Real.hasDerivAt_log ha.ne').isBigO_sub.exists_pos
  apply (hx.const_mul hc.le).mono
  filter_upwards [hx.limit.eventually h.bound] with i hi
  rw [dist_eq_norm, dist_eq_norm]
  exact hi

theorem phase {μ L : ℝ} (g : p.Good n P) (hμ : 0 < μ)
    (h : Decays fun i => dist (p.μ i) μ) (hl : Decays fun i => dist (p.L i) L) :
    ∃ t, Decays fun i => dist (p.s i) (t + i * (-log μ)) := by
  -- Separate the two logs: summable increments for the first; the
  -- second log converges directly by differentiability at the limit.
  let u i := log (p.ℓ i) - i * log μ
  have hu : Decays fun i => dist (u i) (u (i+1)) := by
    refine (h.logDist hμ).mono (Eventually.of_forall fun i => ?_)
    rw [dist_comm, Real.dist_eq, Real.dist_eq, Plume.μ, Real.log_div (g.pos _).ne' (g.pos i).ne']
    dsimp [u]; push_cast; exact le_of_eq (by ring_nf)
  obtain ⟨a, ha⟩ := hu.converges
  have hL : 0 < L := one_pos.trans_le (ge_of_tendsto' hl.limit g.one_le_L)
  refine ⟨-(log L + a), ((hl.logDist hL).add ha).mono (Eventually.of_forall fun i => ?_)⟩
  refine le_trans ?_ (dist_add_add_le ..)
  rw [Plume.s, ← g.L_mul, Real.log_mul (g.L_pos i).ne' (g.pos i).ne', dist_comm,
    Real.dist_eq, Real.dist_eq]
  dsimp [u]; exact le_of_eq (by ring_nf)

theorem pose {R : O3} (g : p.Good n P) (hR : O3.det R = 1)
    (h : Decays fun i => dist (p.R i) R) :
    ∃ Q : O3, O3.det Q = 1 ∧ Decays fun i => dist (p.U i) (Q * R^i) := by
  let u i := p.U i * (R^i)⁻¹
  have hu : Decays fun i => dist (u i) (u (i+1)) := by
    refine h.mono (Eventually.of_forall fun i => ?_)
    rw [← dist_mul_right _ _ (R^(i+1))]
    dsimp [u]
    rw [inv_mul_cancel_right, pow_succ, mul_assoc, inv_mul_cancel_left, dist_comm,
      ← dist_mul_left (p.U i)⁻¹, inv_mul_cancel_left]
    exact le_rfl
  obtain ⟨Q, hQ⟩ := hu.converges
  refine ⟨Q, ?_, hQ.mono (Eventually.of_forall fun i => ?_)⟩
  · exact (isClosed_eq O3.continuous_det (continuous_const (y := (1:ℝ)))).mem_of_tendsto
      hQ.limit (Eventually.of_forall fun i => by simp [u, g.orientation, hR])
  · rw [← dist_mul_right _ _ (R^i)⁻¹, mul_inv_cancel_right]

/-- Lemma 9.1. -/
public theorem Locks.exists_frames (h : Locks A) (hne : A.Nonempty) (hn : 4 ≤ n) (hP : 0 ≤ P)
    (g : ∀ p ∈ A, Plume.Good p n P) : Nonempty (Frames A n) := by
  obtain ⟨μ, hμ⟩ := common hne Plume.μ fun p hp q hq σ hσ => (h p hp q hq σ hσ).ratio
  obtain ⟨R, hR⟩ := common hne Plume.R fun p hp q hq σ hσ => (h p hp q hq σ hσ).rot
  obtain ⟨L, hL⟩ := common hne Plume.L fun p hp q hq σ hσ =>
    (h p hp q hq σ hσ).length hn (g p hp) (g q hq)
  obtain ⟨b, hb⟩ := common hne Plume.b fun p hp q hq σ hσ =>
    (h p hp q hq σ hσ).center hn (g p hp) (g q hq) hP
  obtain ⟨p, hp⟩ := hne
  have range := isClosed_Icc.mem_of_tendsto (hμ p hp).limit
    (Eventually.of_forall (g p hp).ratio)
  have : 0 < n := by linarith
  have pos : 0 < μ := lt_of_lt_of_le (by positivity) range.1
  have lt : μ < 1 := range.2.trans_lt ((div_lt_iff₀ this).mpr (by linarith))
  have det : O3.det R = 1 := (isClosed_eq O3.continuous_det
    (continuous_const (y := (1:ℝ)))).mem_of_tendsto (hR p hp).limit
    (Eventually.of_forall fun i => by simp [Plume.R, (g p hp).orientation])
  choose! t ht using fun q hq => phase (g q hq) pos (hμ q hq) (hL q hq)
  choose! Q hQ' hQ using fun q hq => pose (g q hq) det (hR q hq)
  exact ⟨⟨μ, R, L, b, -log μ, rfl, neg_pos.mpr (Real.log_neg pos lt), range, det, t, Q,
    hQ', hμ, hR, hL, hb, ht, hQ⟩⟩

/-!
## Agreement of velocity fields at epoch starts

Paper V §9.2. Compare globally in sup norm with exponential accuracy.
Since our locking controls the velocity throughout the whole space
in the raw epoch units (at epoch starts), we need not change coordinates
to earlier shells. Still, moving between the samples defining `w_i`
costs a factor growing with the spatial argument, so we need a tail
bound; we directly interpolate the bounds.

The upgrade to L⁴ follows by interpolation with uniform weak-L³
bounds.
-/

namespace Plume.Good

variable (g : p.Good n P)

include g

theorem speed_scaled {a t : ℝ} (ha : 0 < a)
    (ht : p.T + a^2*t ∈ Ico 0 p.T) (y : R3) :
    ‖a • p.vel (p.T + a^2*t) (p.z + a • y)‖ ≤
    P*a + P / (sqrt (-t) + ‖y‖) := by
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left (g.speed _ ht _) ha.le).trans ?_
  rw [show p.T - (p.T + a^2*t) = a^2 * (-t) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le, ← mul_add, mul_add,
    ← mul_div_assoc, mul_div_mul_left _ _ ha.ne', mul_comm _ P]

theorem w_eq (i : ℕ) (y : R3) :
    p.w i y = p.L i • p.raw i (p.b i + p.L i • y) := by
  rw [w, Z, g.clock, g.at_start, raw, smul_smul, g.L_mul, map_smul,
    map_add, map_smul, b, map_smul,
    LinearIsometryEquiv.inv_def, LinearIsometryEquiv.apply_symm_apply,
    smul_add, smul_inv_smul₀ (g.pos i).ne', smul_smul, mul_comm _ (p.L i), g.L_mul,
    ← add_assoc, add_sub_cancel]

theorem w_le (i : ℕ) (y : R3) :
    ‖p.w i y‖ ≤ P*p.r i + P / (sqrt (1/2) + ‖y‖) := by
  have ht : p.T + p.r i ^ 2 * (-(1/2)) = p.T - p.r i ^ 2 / 2 := by ring
  have hv : p.T + p.r i ^ 2 * (-(1/2)) ∈ Ico 0 p.T := by rw [ht, g.at_start]; exact g.time i
  rw [w, Z, g.clock, ← ht, LinearIsometryEquiv.norm_map]
  refine (g.speed_scaled (g.r_pos _) hv _).trans ?_
  rw [neg_neg, LinearIsometryEquiv.norm_map]

theorem raw_le {i : ℕ} (hP : 0 ≤ P) (hi : p.r i ≤ 1) (y : R3) :
    ‖p.raw i (p.b i + p.L i • y)‖ ≤ P + P / sqrt (1/2) := by
  refine (le_mul_of_one_le_left (norm_nonneg _) (g.one_le_L i)).trans ?_
  nth_rw 1 [← Real.norm_of_nonneg (g.L_pos i).le]
  rw [← norm_smul, ← g.w_eq]
  apply (g.w_le i y).trans
  exact add_le_add (mul_le_of_le_one_right hP hi)
    (div_le_div_of_nonneg_left hP (by positivity) (by simp))

theorem raw_lip (i : ℕ) (x y : R3) :
    dist (p.raw i x) (p.raw i y) ≤ P * dist x y := by
  have hi := g.pos i
  rw [raw, raw, dist_smul₀, Real.norm_of_nonneg hi.le, LinearIsometryEquiv.dist_map]
  refine (mul_le_mul_of_nonneg_left (g.lip i _ _) hi.le).trans (le_of_eq ?_)
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hi.le, LinearIsometryEquiv.dist_map]
  field_simp

theorem near (g' : q.Good n P) (hP : 0 ≤ P) {i j : ℕ} (hj : q.r j ≤ 1)
    {δ : ℝ} (hv : ∀ x, dist (p.raw i x) (q.raw j x) ≤ δ) (y : R3) :
    dist (p.w i y) (q.w j y) ≤
    ((P + P / sqrt (1/2)) * dist (p.L i) (q.L j) +
     3 * (δ + P * dist (p.b i) (q.b j))) +
    (3*P * dist (p.L i) (q.L j)) * ‖y‖ := by
  have hL : ‖p.L i‖ ≤ 3 := by rw [Real.norm_of_nonneg (g.L_pos i).le]; exact g.L_le i
  rw [g.w_eq, g'.w_eq]
  refine (dist_scaled_le hL (g'.raw_le hP hj y)).trans ?_
  rw [add_assoc, mul_assoc 3 P, mul_assoc (3:ℝ) _ ‖y‖, ← mul_add, add_assoc,
    mul_assoc P _ ‖y‖, ← mul_add]
  gcongr
  refine (dist_triangle ..).trans (add_le_add (hv _) ?_)
  refine (g'.raw_lip ..).trans (mul_le_mul_of_nonneg_left ?_ hP)
  refine (dist_add_add_le ..).trans (add_le_add le_rfl ?_)
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]

end Plume.Good

theorem interpolate {d a b c r k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (h : d ≤ a + b*r) (h' : d ≤ c + k / (sqrt (1/2) + r)) :
    d ≤ (a+c) + sqrt (k*b) := by
  rw [← sub_le_iff_le_add']
  set z := d - (a+c)
  rcases le_total z 0 with h0|h0
  · exact h0.trans (Real.sqrt_nonneg _)
  rw [Real.le_sqrt h0 (by positivity), sq]
  have hz : z ≤ b * (sqrt (1/2) + r) :=
    le_trans (show z ≤ b*r by unfold z; linarith) (by gcongr; simp)
  have hz' : z ≤ k / (sqrt (1/2) + r) := by unfold z; linarith
  refine (mul_le_mul hz' hz h0 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Uniform comparison on the whole space. -/
theorem Plume.LocksWith.starts (hl : p.LocksWith q σ) (hn : 4 ≤ n) (hP : 0 ≤ P)
    (gp : p.Good n P) (gq : q.Good n P) :
    ∃ e : ℕ → ℝ, Decays e ∧ ∀ᶠ i in atTop, ∀ y,
      dist (p.w i y) (q.w (i+σ) y) ≤ e i := by
  obtain ⟨δ, hδ, hv⟩ := hl.velocity
  let a i := (P + P / sqrt (1/2)) * dist (p.L i) (q.L (i+σ)) +
    3 * (δ i + P * dist (p.b i) (q.b (i+σ)))
  let b i := 3*P * dist (p.L i) (q.L (i+σ))
  let c i := P*p.r i + P*q.r (i+σ)
  have ha : Decays a :=
    ((hl.length hn gp gq).const_mul (by positivity)).add
      ((hδ.add ((hl.center hn gp gq hP).const_mul hP)).const_mul (by norm_num))
  have hb : Decays b := (hl.length hn gp gq).const_mul (by positivity)
  have hc : Decays c := ((gp.r_decay hn).const_mul hP).add
    (((gq.r_decay hn).shift_nat σ).const_mul hP)
  refine ⟨fun i => (a i+c i) + sqrt (2*P*b i), (ha.add hc).add ?_, ?_⟩
  · simp only [Real.sqrt_eq_rpow]
    exact (hb.const_mul (by positivity)).rpow
      (Eventually.of_forall fun i => by dsimp [b]; positivity) (by norm_num)
  filter_upwards [hv, ((gq.r_limit hn).comp (tendsto_add_atTop_nat σ)).eventually_le_const
    one_pos] with i hi hi' y
  have : 0 ≤ δ i := dist_nonneg.trans (hi 0)
  refine interpolate (by dsimp [a]; positivity) (by dsimp [b]; positivity)
    (add_nonneg (mul_nonneg hP (gp.r_pos _).le) (mul_nonneg hP (gq.r_pos _).le))
    (norm_nonneg y) (by positivity) (gp.near gq hP hi' hi y) ?_
  refine (dist_le_norm_add_norm ..).trans ((add_le_add (gp.w_le ..) (gq.w_le ..)).trans ?_)
  unfold c
  rw [add_add_add_comm, ← add_div, two_mul]

/-!
## Ancient realization of the epoch limit

Paper V §§9.2–3. Use the extraction of Paper IV
(`AncientLimits.extracts`), with one convenience: rotate each sample's
launch by that epoch's inverse rotation; then the snapshot of the
zoom is exactly `w_i`. Also pass the sharp envelope to the limit.
We get exponential convergence of epoch states in sup norm by
summable comparisons, and then also in L⁴ by interpolation with
weak L³ (using results in `AncientLimits.Zoom`; here we also get a rate).

`Locks.exists_ancient` includes Lemma 9.2.
-/

open AncientLimits _root_.MeasureTheory

theorem Plume.Good.zooms (g : p.Good n P) (hn : 4 ≤ n) (hν : 0 < ν) :
    ∃ B > 0, ∃ z : ℕ → Zoom ν B, Shrinks z ∧
      (∀ i, ((z i).W : R3 → R3) = p.w i) ∧
      (∀ i, ∀ t ∈ Ico (z i).start 0, ∀ x, ‖(z i).v t x‖ ≤
        P * (z i).r + P / (sqrt (-t) + ‖x‖)) := by
  obtain ⟨B, bP, bT, bl, bz, bf⟩ :
      ∃ B, P ≤ B ∧ p.T ≤ B ∧ p.T⁻¹ ≤ B ∧ ‖p.z‖ ≤ B ∧ ‖p.f‖ ≤ B :=
    Eventually.exists (f := atTop) (by simp only [eventually_and]; exact
      ⟨eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
        eventually_ge_atTop _, eventually_ge_atTop _⟩)
  have hB : 0 < B := g.T_pos.trans_le bT
  let s : TerminalTrace.Sample ν B := ⟨p.f, p.T, p.z, bf, g.sol, g.life, by
    refine ⟨hB, (inv_le_comm₀ hB g.T_pos).mpr bl, bT, bz, fun t ht x => ?_⟩
    apply (g.speed t ⟨ht.1.le, ht.2⟩ x).trans
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
    gcongr⟩
  let z (i : ℕ) : Zoom ν B := ⟨s, p.r i, g.r_pos i⟩
  choose y r start eval using fun i =>
    (z i).exists_rotated hν (p.U i)⁻¹ (show O3.det (p.U i)⁻¹ = 1 by simp [g.orientation])
  have shrink : Shrinks y := (g.r_limit hn).congr fun i => (r i).symm
  have half : (-1/2:ℝ) < 0 := by norm_num
  refine ⟨B, hB, y, shrink, fun i => ?_, fun i t ht x => ?_⟩
  · have hm : (z i).start ≤ -1/2 := by
      change -p.T / p.r i ^ 2 ≤ _
      rw [div_le_iff₀ (sq_pos_of_pos (g.r_pos i)), g.r_sq]
      linarith [(g.time i).1]
    funext x
    rw [Zoom.W, eval i _ ⟨hm, half⟩, Zoom.eval]
    change (p.U i)⁻¹ (p.r i • p.vel (p.T + p.r i ^ 2 * _)
      (p.z + p.r i • (p.U i) x)) = _
    rw [Plume.w, Plume.Z, g.clock,
      show p.T + p.r i ^ 2 * (-1/2) = p.T - p.r i^2/2 by ring]
  · rw [start i] at ht
    rw [eval i t ht, Zoom.eval, LinearIsometryEquiv.norm_map]
    rw [r i]
    apply (g.speed_scaled (g.r_pos i) ((z i).valid ht) _).trans
    rw [LinearIsometryEquiv.norm_map]

theorem Plume.LocksWith.starts_bcf (hl : p.LocksWith q σ) (hn : 4 ≤ n) (hP : 0 ≤ P)
    (gp : p.Good n P) (gq : q.Good n P) {B C : ℝ}
    {z : ℕ → Zoom ν B} {z' : ℕ → Zoom ν C}
    (hz : ∀ i, ((z i).W : R3 → R3) = p.w i)
    (hz' : ∀ i, ((z' i).W : R3 → R3) = q.w i) :
    Decays fun i => dist (z i).W (z' (i+σ)).W := by
  obtain ⟨e, he, hu⟩ := hl.starts hn hP gp gq
  apply he.mono
  filter_upwards [hu] with i hi
  refine (BoundedContinuousFunction.dist_le (dist_nonneg.trans (hi 0))).mpr ?_
  rw [hz, hz']
  exact hi

theorem upgrade_four {B : ℝ} {z : ℕ → Zoom ν B} {v : Profile} (hν : 0 < ν)
    (hB : 0 < B) (hz : Shrinks z) (hd : Decays fun i => dist (z i).W v) :
    DecaysFour fun i => ⇑((z i).W - v) := by
  obtain ⟨L, weak⟩ := Zoom.weak hν hB
  have hw : ∀ᶠ i in atTop, WeakThree (z i).W L := by
    filter_upwards [hz.start.eventually (eventually_le_atBot (-1/2))] with i hi
    exact weak _ _ ⟨hi, by norm_num⟩
  obtain ⟨mv, C, hC, a, ha, h⟩ := lp_limit_bound 4 (by norm_num) hd.limit hw
  refine ⟨?_, ((hd.rpow (.of_forall fun _ => dist_nonneg) ha).const_mul hC).mono ?_⟩
  · filter_upwards [h] with i hi using hi.1.sub mv
  · filter_upwards [h] with i hi using hi.2

public theorem Locks.exists_ancient (h : Locks A) (hne : A.Nonempty)
    (hν : 0 < ν) (hn : 4 ≤ n) (hP : 0 ≤ P) (g : ∀ p ∈ A, Plume.Good p n P) :
    ∃ v : ℝ → AncientLimits.Profile,
      (∃ (B c : ℝ) (seq : ℕ → AncientLimits.Zoom ν B), AncientLimits.Shrinks seq ∧
        0 < c ∧ AncientLimits.AncientLimit c seq v) ∧
      (∀ t < 0, ∀ x, ‖v t x‖ ≤ P / (sqrt (-t) + ‖x‖)) ∧
      ∀ p ∈ A, DecaysFour fun i => p.w i - rawState v 0 := by
  -- Exponential limit on one plume.
  obtain ⟨p, hp⟩ := hne
  obtain ⟨B, hB, z, hz, hw, env⟩ := (g p hp).zooms hn hν
  obtain ⟨w, dec⟩ := ((h p hp p hp 1 le_rfl).starts_bcf hn hP (g p hp) (g p hp) hw hw).converges
  -- Ancient realization by subsequential limit.
  obtain ⟨c, hc, ext⟩ := extracts hν
  obtain ⟨φ, hφ, v, hv⟩ := ext B hB z hz
  have eq : w = v (-1/2) := tendsto_nhds_unique (dec.limit.comp hφ.tendsto_atTop) hv.profile
  subst w
  have shrink : Shrinks (z ∘ φ) := hz.comp hφ.tendsto_atTop
  refine ⟨v, ⟨_, _, _, shrink, hc, hv⟩, ?_, ?_⟩
  · -- Pass the sharp envelope.
    intro t ht x
    have hl := ((continuous_eval_const x).continuousAt.tendsto.comp (hv.sup ht)).norm
    have hr := (shrink.const_mul P).add_const (P / (sqrt (-t) + ‖x‖))
    rw [mul_zero, zero_add] at hr
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [shrink.start.eventually (eventually_le_atBot t)] with i hi
    exact env (φ i) t ⟨hi, ht⟩ x
  · -- Agreement with every other plume.
    intro q hq
    obtain ⟨C, hC, z', hz', hw', _⟩ := (g q hq).zooms hn hν
    have dec' : Decays fun i => dist (z' i).W (v (-1/2)) :=
      ((h q hq p hp 0 (by decide)).starts_bcf hn hP (g q hq) (g p hp) hw' hw).dist_trans dec
    have : rawState v 0 = v (-1/2) := by ext x; simp [rawState, neg_div]
    simp_rw [this, ← hw']
    exact upgrade_four hν hC hz' dec'

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
