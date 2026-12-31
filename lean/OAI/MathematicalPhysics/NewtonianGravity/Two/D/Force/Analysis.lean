module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Score
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Analysis.Timing
import OAI.MathematicalPhysics.NewtonianGravity.Chains
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Analysis

open Set hiding pi
open Metric
open Real (pi)
open scoped ContDiff ComplexConjugate OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

open Filter
open Finset (range)
open scoped Topology

namespace Trial

variable (x : Trial)

/-- Coefficient recording on an idealized trajectory, one period.
The weighted sum matches the engine's one-period Hamiltonian. -/
def packet (q : ℝ) (u : Frame) (z : Space) : ℂ :=
  ∑ t ∈ range x.m.T, x.m.read t (u.put z.1) • x.weight q t

def record (q : ℝ) (f : ℕ → Frame) (n : ℕ) (z : Space) : ℂ :=
  ∑ i ∈ range n, x.packet (x.tick q i) (f i) z

/-- Wire realizing a target profile, with budget for coefficient error. -/
def Records (n : ℕ) (q : ℝ) (u v : Frame) (p : Space → ℂ) (d : ℝ) : Prop :=
  ∃ f, IsWire x.E x.E.mask (fun _ => True) n u v f ∧
    ∀ z, ‖z‖ ≤ x.p.radius → CBound (x.r + 1) (x.record q f n - p) z d

variable {x} {m n : ℕ} {q d d' : ℝ} {u v w : Frame} {f g : ℕ → Frame}
  {p p' : Space → ℂ} {z : Space}

lemma Records.mono (h : x.Records n q u v p d) (hd : d ≤ d') :
    x.Records n q u v p d' := by
  obtain ⟨f, hf, hr⟩ := h
  exact ⟨f, hf, fun z hz => (hr z hz).mono hd⟩

lemma Records.trans (h : x.Records m q u v p d)
    (h' : x.Records n (x.tick q m) v w p' d') :
    x.Records (m + n) q u w (p + p') (d + d') := by
  obtain ⟨f, hf, hr⟩ := h
  obtain ⟨g, hg, hs⟩ := h'
  refine ⟨_, hf.trans hg, fun z hz =>
    ((hr z hz).add (hs z hz)).congr (Eventually.of_forall fun a => ?_)⟩
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [← add_sub_add_comm]
  congr 1
  unfold record
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [splice_left (Finset.mem_range.mp hi).le]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [splice_right (hf.finish.trans hg.start.symm), tick_add]

lemma records_series {R : ℕ → Frame → Frame → Prop} {p : ℕ → Space → ℂ}
    (hn : 0 < n) (h : Series n R u v)
    (step : ∀ i < n, ∀ u' v', R i u' v' → x.Records m (x.tick q (i * m)) u' v' (p i) d) :
    x.Records (n * m) q u v (fun z => ∑ i ∈ range n, p i z) (n * d) := by
  induction n generalizing v with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    obtain ⟨w, h, h'⟩ := series_succ.mp h
    have S := step n (Nat.lt_succ_self _) w v h'
    rcases Nat.eq_zero_or_pos n with e | pos
    · subst n
      obtain rfl := series_zero.mp h
      rw [zero_mul, tick_zero] at S
      simpa only [Nat.succ_eq_add_one, zero_add, Nat.cast_one, one_mul,
        Finset.sum_range_one] using S
    · rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      simp_rw [Finset.sum_range_succ]
      exact (ih pos h (fun i hi => step i (Nat.lt_succ_of_lt hi))).trans S

lemma cb_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {p : ℕ → Space → F}
    (h : ∀ i < n, CBound k (p i) z d) :
    CBound k (fun w => ∑ i ∈ range n, p i w) z (n * d) := by
  refine (CBound.sum (fun i hi => h i (Finset.mem_range.mp hi))).mono ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

section
variable {K : Set Plane} {P : Frame → Prop}

lemma read_bound (hf : IsWire x.E K P n u v f) {i t : ℕ}
    (hi : i < n) (ht : t < x.m.T) (hz : z.1 ∈ K) :
    CBound (x.r + 2) (fun w => x.m.read t ((f i).put w.1)) z (x.s.N ^ (2 : ℕ)) := by
  obtain ⟨a, ha, -, hm⟩ := hf.step i hi
  exact Lab.read_cb (hf.valid i hi.le) ha (hm hz) ht

lemma packet_bound (hf : IsWire x.E K P n u v f) {i : ℕ}
    (hi : i < n) (hz : z.1 ∈ K) :
    CBound (x.r + 2) (x.packet q (f i)) z (x.s.N ^ (4 : ℕ)) := by
  refine (cb_sum (d := x.s.N ^ (3 : ℕ)) (fun t ht =>
    ((read_bound hf hi ht hz).smul (CBound.const (x.weight q t))).mono ?_)).mono ?_
  · trop [x.weight_norm q t, x.wide.two, x.s.N_pos]
  · trop [x.works.size, x.s.N_pos]

lemma records_short (hw : Plain x.E n u v) (hn : n ≤ x.s.N ^ (3 : ℕ)) :
    x.Records n q u v 0 (x.s.N ^ (7 : ℕ)) := by
  obtain ⟨f, hf⟩ := hw
  refine ⟨f, hf, fun z hz => ?_⟩
  rw [sub_zero]
  have hm : z.1 ∈ x.E.mask := (norm_fst_le _).trans hz
  refine (cb_sum fun i hi => (packet_bound hf hi hm).of_le (Nat.le_succ _)).mono ?_
  trop [hn, x.s.N_pos]

end

lemma records_pulse {i j l : ℕ} {neg : Bool}
    (hi : i ≤ x.s.M) (hj : j < 8) (hl : l < x.s.m) (hp : Pulse x.E x.b neg l u v) :
    x.Records x.s.beat (x.pulsePhase i j l) u v (x.prediction neg j l) (x.s.N ^ (180 : ℕ))⁻¹ := by
  obtain ⟨f, rfl, rfl, h⟩ := Lab.sample_pulse hp
  refine ⟨f, h.path.weaken Subset.rfl (fun _ _ => trivial), fun z hz => ?_⟩
  have hm : z.1 ∈ x.E.mask := (norm_fst_le _).trans hz
  have htwo : 0 < (2 : ℝ) ^ (x.r + 1) ∧ 2 ^ (x.r + 1) ≤ x.s.N :=
    ⟨pow_pos (by est) _, (pow_le_pow_right₀ (by est) (Nat.le_succ _)).trans x.wide.two⟩
  change CBound _ (fun w => x.record _ _ _ w - x.prediction _ _ _ w) _ _
  simp only [record, packet, prediction, ← Finset.sum_sub_distrib, weight_tick]
  refine (cb_sum fun n hn => cb_sum (d := (x.s.N ^ (185 : ℕ))⁻¹) fun t ht => ?_).mono ?_
  · have hw := x.phase_approx hi hj hl (x.offset_lt hn ht)
    have hw' := x.ideal_norm j l (n * x.m.T + t)
    have hr := (read_bound (show IsWire x.E _ _ _ _ _ _ from h.path) hn ht hm).of_le
      (Nat.le_succ _)
    refine (((hr.smul ((CBound.const _).mono hw)).add ((h.reading hl hn ht hz).smul
      ((CBound.const _).mono hw'.le))).mono ?_).congr (Eventually.of_forall fun w => ?_)
    · trop [htwo, x.wide.big]
    · dsimp only
      rw [smul_sub, sub_smul, sub_add_sub_cancel]
  · trop [x.beat_le, x.works.size, x.wide.big, Nat.cast_nonneg (α := ℝ) x.m.T]

lemma records_burst {i j : ℕ} {neg : Bool}
    (hi : i ≤ x.s.M) (hj : j < 8) (hb : Burst x.E x.b neg u v) :
    x.Records ((x.s.m + 2) * x.s.beat)
      (x.tick (x.phase i) (j * ((x.s.m + 2) * x.s.beat)))
      u v (x.predictionBurst neg j) (x.s.N ^ (122 : ℕ)) := by
  obtain ⟨a, b, ha, h, hb⟩ := hb
  let q := x.tick (x.phase i) (j * ((x.s.m + 2) * x.s.beat))
  have hs : x.Records (x.s.m * x.s.beat) (x.tick q x.s.beat) a b
      (x.predictionBurst neg j) (x.s.m * (x.s.N ^ (180 : ℕ))⁻¹) := by
    refine records_series (m_pos _) h (fun l hl u v hp => ?_)
    have hp' := records_pulse hi hj hl hp
    rw [pulsePhase, pulseStart, Nat.add_mul, Nat.succ_mul, Nat.mul_assoc, tick_add, tick_add] at hp'
    exact hp'
  have hn : x.s.beat ≤ x.s.N ^ (3 : ℕ) := by trop [x.beat_le, x.wide.big]
  have h := ((records_short ha hn).trans hs).trans (records_short hb hn)
  rw [zero_add, add_zero] at h
  change x.Records _ q ..
  rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm (_ * _)]
  exact h.mono (by trop [cast_m x.s, x.wide.big])

lemma records_octet {i : ℕ} {a : Axis} {t : ℝ}
    (hi : i ≤ x.s.M) (h : Octet x.E x.b x.demand a t i u v) :
    x.Records (x.octLen i) (x.phase i) u v (x.objective a t) (x.s.N ^ (124 : ℕ)) := by
  obtain ⟨w, hs, h⟩ := h
  have hs := records_series (x := x) (q := x.phase i)
    (p := fun j => x.predictionBurst (burstSign a t j) j)
    (by decide : 0 < 8) hs (fun _ hj _ _ => records_burst hi hj)
  rw [show (fun z => ∑ j ∈ range 8, x.predictionBurst (burstSign a t j) j z)
      = x.objective a t from funext (x.cancel a t), Nat.cast_ofNat] at hs
  have hd : (x.s.delay x.demand.add i : ℝ) ≤ 1 := by exact_mod_cast x.delay_le i
  have hn : ((2 + 2 * x.s.delay x.demand.add i) * x.s.beat : ℕ) ≤ x.s.N ^ (3 : ℕ) := by
    push_cast
    trop [hd, x.beat_le, x.wide.big, Nat.cast_nonneg (α := ℝ) x.s.beat]
  have h := hs.trans (records_short h hn)
  rw [add_zero] at h
  rw [octLen, Lab.S, Nat.add_assoc, Nat.add_mul, Nat.mul_assoc]
  exact h.mono (by trop [x.wide.big])

/-! ## Coefficients into kicks -/

end Trial

lemma compact_cb {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} {k : ℕ} {f : E → F} (hf : ContDiff ℝ k f) (h : IsCompact K) :
    ∃ M, ∀ x ∈ K, CBound k f x M :=
  (eventually_cBound_compact h (fun _ _ => hf.contDiffAt)).exists

def quadratic (z : Space) : ℂ →L[ℝ] ℝ :=
  ((2 : ℝ)⁻¹ • Complex.imCLM) ∘L
    ((ContinuousLinearMap.mul ℝ ℂ).flip (z.2 ^ 2)) ∘L Complex.conjCLE.toContinuousLinearMap

lemma quadratic_eq (z : Space) (a : ℂ) : quadratic z a = Q a z.2 := by
  rw [Q, div_eq_inv_mul]
  rfl

def sharp : (Space →L[ℝ] ℝ) →L[ℝ] Space := form.inverse

lemma vh_sharp (H : Space → ℝ) : vh H = fun z => sharp (fderiv ℝ H z) := rfl

structure Tuned (r : ℕ) (p : Program) (s : Setting) : Prop where
  quadratic : ∀ z, ‖z‖ ≤ p.radius → CBound (r + 2) quadratic z s.N
  inverse : ‖sharp‖ ≤ s.N
  chain : chainCoeff r ≤ s.N

lemma eventually_tuned (r : ℕ) (p : Program) :
    ∀ᶠ s in refining, Tuned r p s := by
  have hq : ContDiff ℝ (↑(r + 2 : ℕ) : ℕ∞ω) quadratic := by
    unfold quadratic
    exact contDiff_const.clm_comp ((((ContinuousLinearMap.mul ℝ ℂ).flip).contDiff.comp
      (contDiff_snd.pow _)).clm_comp contDiff_const)
  obtain ⟨M, hM⟩ := compact_cb hq (isCompact_closedBall 0 p.radius)
  filter_upwards [large M, large ‖sharp‖, large (chainCoeff r)] with s h hi hc
  exact ⟨fun _ hz => (hM _ (mem_closedBall_zero_iff.mpr hz)).mono h, hi, hc⟩

namespace Trial

variable {x : Trial} {q : ℝ} {n : ℕ} {u v : Frame}
  {f : ℕ → Frame} {z : Space} {K : Set Plane} {P : Frame → Prop}

lemma packet_potential (x : Trial) (q : ℝ) (u : Frame) (z : Space) :
    leading x.m x.e u q z = quadratic z (x.packet q u z) := by
  rw [leading, packet, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, quadratic_eq]; rfl

def potential (x : Trial) (q : ℝ) (f : ℕ → Frame) (i : ℕ) :=
  leading x.m x.e (f i) (x.tick q i)

variable (H : Tuned x.r x.p x.s)
include H

lemma potential_bound (hf : IsWire x.E K P n u v f) {i : ℕ} (hi : i < n)
    (hz : z.1 ∈ K) (hb : ‖z‖ ≤ x.p.radius) :
    CBound (x.r + 2) (x.potential q f i) z (x.s.N ^ (6 : ℕ)) := by
  refine (((H.quadratic _ hb).clm_apply (packet_bound hf hi hz)).mono ?_).congr
    (Eventually.of_forall fun w => x.packet_potential _ _ w)
  trop [x.wide.two, x.s.N_pos]

def kick (x : Trial) (q : ℝ) (f : ℕ → Frame) (i : ℕ) (z : Space) :=
  x.e.ε • vh (x.potential q f i) z

lemma kick_bound (hf : IsWire x.E K P n u v f) {i : ℕ} (hi : i < n)
    (hz : z.1 ∈ K) (hb : ‖z‖ ≤ x.p.radius) :
    CBound (x.r + 1) (x.kick q f i) z (x.e.ε * x.s.N ^ (7 : ℕ)) := by
  refine (((potential_bound (q := q) H hf hi hz hb).fderiv.clm sharp).const_smul _).mono ?_
  trop [H.inverse, x.s.N_pos, x.ε_pos]

omit H in
lemma kick_identity {a : Axis} (t : ℝ) (z : Space)
    (h : ∀ i ∈ range n, DifferentiableAt ℝ (x.potential q f i) z) :
    (∑ i ∈ range n, x.kick q f i z) -
      x.stepTime t • (Cmd.mixed a).X z =
    x.e.ε • vh (fun w => (∑ i ∈ range n, x.potential q f i w) -
      (sign t * x.gain) • (Cmd.mixed a).H w) z := by
  have hg : DifferentiableAt ℝ (Cmd.mixed a).H z :=
    (((Cmd.mixed a).contDiff_H (r := 1)).differentiable (by simp)) z
  rw [← (Cmd.mixed a).vh_H]
  simp only [kick, vh_sharp]
  rw [fderiv_fun_sub (DifferentiableAt.fun_sum h) (hg.fun_const_smul _),
      fderiv_fun_sum h, fderiv_fun_const_smul hg]
  have he : x.stepTime t = x.e.ε * (sign t * x.gain) := by unfold stepTime μ; est
  rw [he, map_sub, map_sum, map_smul, smul_sub, smul_smul, Finset.smul_sum]

omit H in
lemma record_identity (a : Axis) (t : ℝ) (z : Space) :
    (∑ i ∈ range n, x.potential q f i z) - (sign t * x.gain) • (Cmd.mixed a).H z =
    quadratic z (x.record q f n z - x.objective a t z) := by
  rw [map_sub, record, map_sum, objective, map_smul, map_smul, quadratic_eq]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ => x.packet_potential ..)

lemma kick_sum (hf : IsWire x.E K P n u v f) (hz : z.1 ∈ K) (hb : ‖z‖ ≤ x.p.radius)
    {a : Axis} {t : ℝ}
    (hr : CBound (x.r + 1) (x.record q f n - x.objective a t) z (x.s.N ^ (124 : ℕ))) :
    CBound x.r (fun w => (∑ i ∈ range n, x.kick q f i w) -
      x.stepTime t • (Cmd.mixed a).X w) z (x.e.ε * x.s.N ^ (127 : ℕ)) := by
  have h : ∀ᶠ w in 𝓝 z, ∀ i ∈ range n, DifferentiableAt ℝ (x.potential q f i) w := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact ((potential_bound (q := q) H hf (Finset.mem_range.mp hi) hz hb).1.eventually
      (by generalize x.r + 2 = k; simp)).mono fun w hw => hw.differentiableAt (by simp)
  have g := (((H.quadratic _ hb).of_le (Nat.le_succ _)).clm_apply hr).congr
    (Eventually.of_forall (record_identity a t))
  refine (((g.fderiv.clm sharp).const_smul x.e.ε).mono ?_).congr
    (h.mono fun w hw => kick_identity t w hw)
  have p : (2 : ℝ) ^ (x.r + 1) ≤ x.s.N :=
    (pow_le_pow_right₀ (by est) (Nat.le_succ _)).trans x.wide.two
  trop [H.inverse, p, pow_pos (by est : (0 : ℝ) < 2) (x.r + 1), x.s.N_pos, x.ε_pos]

end Trial

namespace Trial

/-! ## Running the engine -/

def CanRun (x : Trial) (n : ℕ) (z : Space) : Prop :=
  ∀ i < n, x.e.through^[i] z ∈ x.e.dom

/-- Pointwise stage accuracy. -/
def Accurate (x : Trial) (u v : Frame) (q s : ℝ) (n : ℕ) (g : Space → Space)
    (z : Space) (d : ℝ) : Prop :=
  x.CanRun n (u.send q z) ∧ ∃ a : Space → Space,
    (∀ w, x.e.through^[n] (u.send q w) = v.send s (a w)) ∧
    CBound x.r (a - g) z d

variable {x : Trial} {m n : ℕ} {z : Space} {u v : Frame} {q s d d' : ℝ}
  {g g' : Space → Space}

lemma CanRun.trans (h : x.CanRun m z) (h' : x.CanRun n (x.e.through^[m] z)) :
    x.CanRun (m + n) z := by
  intro i hi
  rcases lt_or_ge i m with hil | hig
  · exact h _ hil
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hig
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact h' _ (Nat.lt_of_add_lt_add_left hi)

lemma Accurate.mono (h : x.Accurate u v q s n g z d) (hd : d ≤ d') :
    x.Accurate u v q s n g z d' := by
  obtain ⟨h, a, he, ha⟩ := h
  exact ⟨h, a, he, ha.mono hd⟩

lemma Accurate.change (h : x.Accurate u v q s n g z d)
    (hg : CBound x.r (g - g') z d') :
    x.Accurate u v q s n g' z (d + d') := by
  obtain ⟨h, a, he, ha⟩ := h
  exact ⟨h, a, he, (ha.add hg).congr
    (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)⟩

lemma accurate_zero (h : CBound x.r (id - g) z d) :
    x.Accurate u u q q 0 g z d :=
  ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, id, fun _ => rfl, h⟩

lemma through (hv : v.Valid x.E.σ) (z : Space) :
    x.e.through (u.send q z) =
    v.send (x.tick q 1) (onePeriod x.m x.e u v q z) := by
  rw [tick_one]
  exact (hv.send_recv (x.p.sigma_pos x.s).ne' _ _).symm

lemma can_step {a : Gate} (ha : a ∈ x.p.gates) (hz : u.put z.1 ∈ a.dom)
    (hb : ‖z‖ ≤ x.p.radius) :
    u.send q z ∈ x.e.dom := by
  apply x.worksE.canStep _ ha _ hz
  change ‖cis _ * _‖ ≤ _
  rw [norm_cis_mul]
  exact (norm_snd_le _).trans hb

lemma accurate_planar {h : Shear} {t : ℝ} (ht : (Cmd.planar h, t) ∈ x.l)
    (hop : Hop x.E x.E.mask (h.step t) u v) (hu : u.Valid x.E.σ) (hv : v.Valid x.E.σ)
    (hb : ‖z‖ ≤ x.p.radius) :
    x.Accurate u v q (x.tick q 1) 1 ((Cmd.planar h).step t) z (x.s.N ^ (1000 : ℕ))⁻¹ := by
  obtain ⟨a, ha, he, hm⟩ := hop
  have hz := hm (show z.1 ∈ x.E.mask from (norm_fst_le _).trans hb)
  refine ⟨fun i hi => ?_, onePeriod x.m x.e u v q, through hv,
    (x.worksE.planar _ ha _ _ hu hv _ _ ht he q _ hb hz).of_le (Nat.le_succ _)⟩
  obtain rfl : i = 0 := by omega
  exact can_step ha hz hb

lemma accurate_reset (h : ‖cis (q - s) - 1‖ ≤ (x.s.N ^ (297 : ℕ))⁻¹)
    (hb : ‖z‖ ≤ x.p.radius) :
    x.Accurate u u q s 0 id z (x.s.N ^ (296 : ℕ))⁻¹ := by
  refine ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,
    fun w => (w.1, cis (q - s) * w.2), fun w => Prod.ext rfl ?_, ?_⟩
  · change cis q * w.2 = cis s * (cis (q - s) * w.2)
    rw [← mul_assoc, ← cis_add, add_sub_cancel]
  · let A := blockL 0 (cis (q - s) - 1)
    have hA : ‖A‖ ≤ (x.s.N ^ (297 : ℕ))⁻¹ :=
      norm_blockL_le (by rw [norm_zero]; exact (norm_nonneg _).trans h) h
    refine ((CBound.id.clm A).mono ?_).congr (Eventually.of_forall fun w => ?_)
    · have : max 1 ‖z‖ ≤ x.s.N := by est [hb, x.wide.rad, x.wide.big]
      trop [hA, this, norm_nonneg A, x.s.N_pos]
    · dsimp only [Pi.sub_apply, id_eq, A, blockL_apply]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sub, sub_self, zero_mul]
      · rw [Prod.snd_sub, sub_mul, one_mul]

/-- The interior required when querying the step approximations. -/
def Inside (x : Trial) (K : Set Plane) (z : Space) : Prop :=
  ∀ w ∈ closedBall z (1 / 8), w.1 ∈ K ∧ ‖w‖ ≤ x.p.radius

def steps (x : Trial) (q : ℝ) (f : ℕ → Frame) (i : ℕ) :=
  onePeriod x.m x.e (f i) (f (i + 1)) (x.tick q i)

variable {f : ℕ → Frame} {K : Set Plane} {P : Frame → Prop}

lemma wire_error (hf : IsWire x.E K P n u v f) {i : ℕ} (hi : i < n)
    (hz : z.1 ∈ K) (hb : ‖z‖ ≤ x.p.radius) :
    CBound x.r (fun w => x.steps q f i w - w - x.kick q f i w)
      z (x.e.ε * (x.s.N ^ (1000 : ℕ))⁻¹) := by
  obtain ⟨a, ha, he, hm⟩ := hf.step i hi
  have H := x.worksE.kick _ ha _ _ (hf.valid _ hi.le) (hf.valid _ hi)
    he (x.tick q i) _ hb (hm hz)
  exact (H.of_le (Nat.le_succ _)).congr (Eventually.of_forall fun _ => (sub_add_eq_sub_sub ..).symm)

lemma wire_small (H : Tuned x.r x.p x.s) (hn : n ≤ x.s.N ^ (303 : ℕ)) :
    let budget := ∑ _ ∈ range n, x.e.ε * x.s.N ^ (8 : ℕ)
    budget ≤ 1 / 8 / 2 ∧ chainCoeff x.r * budget ≤ (x.s.N ^ (688 : ℕ))⁻¹ := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp only
  trop [hn, x.ε_hi, x.wide.big, H.chain, x.ε_pos, Nat.cast_nonneg (α := ℝ) n]

section
variable (H : Tuned x.r x.p x.s) (hf : IsWire x.E K P n u v f)
  (hn : n ≤ x.s.N ^ (303 : ℕ)) (hz : x.Inside K z) (q : ℝ)

include hf in
lemma wire_iter {i : ℕ} (hi : i ≤ n) (z : Space) :
    x.e.through^[i] (u.send q z) =
    (f i).send (x.tick q i) (chain (x.steps q f) i z) := by
  induction i with
  | zero => rw [hf.start, tick_zero]; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi), tick_add]
    exact through (hf.valid _ hi) _

include H hf hz

lemma displace (i : ℕ) (hi : i < n) (w : Space) (hw : w ∈ closedBall z (1 / 8)) :
    CBound x.r (fun y => x.steps q f i y - y) w (x.e.ε * x.s.N ^ (8 : ℕ)) := by
  obtain ⟨hk, hb⟩ := hz w hw
  refine (((wire_error (q := q) hf hi hk hb).add
    ((kick_bound H hf hi hk hb).of_le (Nat.le_succ _))).mono ?_).congr
    (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  trop [x.ε_pos, x.wide.big]

include hn

lemma wire_displace {i : ℕ} (hi : i ≤ n) :
    CBound x.r (chain (x.steps q f) i - id) z (x.s.N ^ (688 : ℕ))⁻¹ := by
  obtain ⟨ha, hb⟩ := wire_small H ((Nat.cast_le.mpr hi).trans hn)
  exact (CBound.chain_sub_id (by est) (fun j hj => displace H hf hz q j (hj.trans_le hi))
    ha (hb.trans (by trop [x.wide.big])) _ (mem_closedBall_self (by est))).mono hb

lemma accurate_chain
    (ha : CBound x.r (chain (x.steps q f) n - g) z d) :
    x.Accurate u v q (x.tick q n) n g z d := by
  refine ⟨fun i hi => ?_, _, fun w => hf.finish ▸ wire_iter hf q le_rfl w, ha⟩
  rw [wire_iter hf q hi.le]
  obtain ⟨a, h, -, hm⟩ := hf.step i hi
  have hi' : chain (x.steps q f) i z ∈ closedBall z (1 / 8) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (wire_displace H hf hn hz q hi.le).norm_le.trans (by trop [x.wide.big])
  exact can_step h (hm (hz _ hi').1) (hz _ hi').2

lemma chain_accuracy :
    CBound x.r (fun w => chain (x.steps q f) n w - w - ∑ i ∈ range n, x.kick q f i w)
      z x.e.ε := by
  obtain ⟨ha, hb⟩ := wire_small H hn
  refine (CBound.chain_sub_signal (by est) (displace H hf hz q)
    (fun i hi w hw => kick_bound H hf hi (hz w hw).1 (hz w hw).2)
    (fun i hi w hw => wire_error hf hi (hz w hw).1 (hz w hw).2)
    ha (hb.trans (by trop [x.wide.big])) _ (mem_closedBall_self (by est))).mono ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  trop [x.wide.big, H.chain, one_le_chainCoeff x.r, x.ε_pos, x.ε_hi, hn, Nat.cast_nonneg (α := ℝ) n]

end

lemma accurate_wire (H : Tuned x.r x.p x.s) (h : Wire x.E K P n u v)
    (hn : n ≤ x.s.N ^ (303 : ℕ)) (hz : x.Inside K z) :
    x.Accurate u v q (x.tick q n) n id z (x.s.N ^ (688 : ℕ))⁻¹ := by
  obtain ⟨f, hf⟩ := h
  exact accurate_chain H hf hn hz q (wire_displace H hf hn hz q le_rfl)

/-- First-order approximation of an octet. The error is small relative to μ. -/
lemma accurate_octet (H : Tuned x.r x.p x.s) {i : ℕ} {a : Axis} {t : ℝ}
    (hi : i ≤ x.s.M) (h : Octet x.E x.b x.demand a t i u v)
    (hz : x.Inside x.E.mask z) :
    x.Accurate u v (x.phase i) (x.phase (i + 1)) (x.octLen i)
      (id + x.stepTime t • (Cmd.mixed a).X)
      z (x.μ * (x.s.N ^ (70 : ℕ))⁻¹) := by
  obtain ⟨f, hf, hr⟩ := records_octet hi h
  rw [x.phase_succ]
  have hn := x.octLen_le i
  obtain ⟨hk, hb⟩ := hz _ (mem_closedBall_self (by est))
  refine accurate_chain H hf hn hz _ ?_
  refine (((chain_accuracy H hf hn hz (x.phase i)).add
    (kick_sum H hf hk hb (hr z hb))).mono ?_).congr (Eventually.of_forall fun w => ?_)
  · rw [μ]
    trop [x.gain_lo, x.ε_pos, x.wide.big]
  · dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [sub_add_sub_cancel, sub_add_eq_sub_sub]
    rfl

end Trial

open Function

abbrev Map := Space → Space

/-- Possible ideal prefix maps at stage boundaries. -/
def waypoints : Script → Set Map
  | [] => {id}
  | c :: l =>
    (c.1.step '' Icc (-(|c.2| + 1)) (|c.2| + 1)) ∪
    ((fun f => f ∘ c.1.step c.2) '' waypoints l)

lemma waypoint_partial {c : Cmd} {t s : ℝ} (h : |s| ≤ |t| + 1) (l : Script) :
    c.step s ∈ waypoints ((c, t) :: l) := Or.inl ⟨_, abs_le.mp h, rfl⟩

lemma waypoint_cons {l : Script} {f : Map} (hf : f ∈ waypoints l) (c : Cmd × ℝ) :
    f ∘ c.1.step c.2 ∈ waypoints (c :: l) := Or.inr ⟨_, hf, rfl⟩

lemma waypoint_act (l : Script) : l.act ∈ waypoints l := by
  induction l with
  | nil => rfl
  | cons c _ ih => exact waypoint_cons ih c

lemma waypoint_id (l : Script) : id ∈ waypoints l := by
  cases l with
  | nil => rfl
  | cons c l =>
    rw [← show c.1.step 0 = id from funext c.1.step_zero]
    exact waypoint_partial (t := c.2) (by est) _

lemma waypoint_bij {l : Script} {f : Map} (hf : f ∈ waypoints l) :
    Bijective f := by
  induction l generalizing f with
  | nil =>
    obtain rfl : f = id := hf
    exact bijective_id
  | cons c l ih =>
    rcases hf with ⟨t, -, rfl⟩ | ⟨g, h, rfl⟩
    · exact c.1.step_bijective _
    · exact (ih h).comp (c.1.step_bijective _)

lemma param_bound {k : ℕ} {f : ℝ → Map}
    (hf : ContDiff ℝ k (uncurry f)) (R a : ℝ) :
    ∃ B, ∀ t ∈ Icc (-a) a, ∀ z, ‖z‖ ≤ R → CBound k (f t) z B := by
  obtain ⟨M, h⟩ := compact_cb hf
    ((isCompact_Icc (a := -a) (b := a)).prod (isCompact_closedBall 0 R))
  have hp (t : ℝ) (z : Space) :
      CBound k (fun w => (t, w) - (t, z)) z 1 :=
    ((CBound.const (t - t)).prodMk CBound.sub_id).mono (by rw [sub_self, norm_zero]; est)
  exact ⟨_, fun t ht z hz =>
    (h (t, z) ⟨ht, mem_closedBall_zero_iff.mpr hz⟩).comp' (f := fun w => (t, w)) (hp t z)⟩

lemma waypoint_bounds_aux (k : ℕ) (l : Script) (R : ℝ) (f : Map)
    (hf : Bijective f) (hs : ContDiff ℝ k f) (hi : ContDiff ℝ k (invFun f)) :
    ∃ M, ∀ g ∈ waypoints l, ∀ z, ‖z‖ ≤ R →
      CBound k (g ∘ f) z M ∧ CBound k (invFun (g ∘ f)) z M := by
  induction l generalizing f with
  | nil =>
    obtain ⟨A, hA⟩ := compact_cb hs (isCompact_closedBall 0 R)
    obtain ⟨B, hB⟩ := compact_cb hi (isCompact_closedBall 0 R)
    refine ⟨max A B, fun g hg z hz => ?_⟩
    obtain rfl : g = id := hg
    rw [← mem_closedBall_zero_iff] at hz
    exact ⟨(hA z hz).mono (le_max_left ..), (hB z hz).mono (le_max_right ..)⟩
  | cons c l ih =>
    have bij (t : ℝ) := (c.1.step_bijective t).comp hf
    have inv (t : ℝ) : invFun (c.1.step t ∘ f) = invFun f ∘ c.1.step (-t) := by
      refine (leftInverse_invFun (bij t).1).eq_rightInverse ?_
      intro z
      rw [comp_apply, comp_apply, rightInverse_invFun hf.2, c.1.step_step_neg]
    obtain ⟨A, hA⟩ := ih _ (bij c.2) ((c.1.contDiff_step' _).comp hs)
      (by rw [inv]; exact hi.comp (c.1.contDiff_step' _))
    have go : ContDiff ℝ k (uncurry (fun t => c.1.step t ∘ f)) :=
      c.1.contDiff_step.comp (contDiff_fst.prodMk (hs.comp contDiff_snd))
    have back : ContDiff ℝ k (uncurry (fun t => invFun f ∘ c.1.step (-t))) :=
      hi.comp (c.1.contDiff_step.comp (contDiff_fst.neg.prodMk contDiff_snd))
    obtain ⟨B, hB⟩ := param_bound go R (|c.2| + 1)
    obtain ⟨C, hC⟩ := param_bound back R (|c.2| + 1)
    refine ⟨max A (max B C), fun g hg z hz => ?_⟩
    rcases hg with ⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [inv]
      exact ⟨(hB t ht z hz).mono (by est), (hC t ht z hz).mono (by est)⟩
    · obtain ⟨h, h'⟩ := hA p hp z hz
      exact ⟨h.mono (le_max_left ..), h'.mono (le_max_left ..)⟩

lemma waypoint_bounds (k : ℕ) (l : Script) (R : ℝ) :
    ∃ M, ∀ g ∈ waypoints l, ∀ z, ‖z‖ ≤ R →
      CBound k g z M ∧ CBound k (invFun g) z M :=
  waypoint_bounds_aux k l R id bijective_id contDiff_id
    (by rw [show invFun (@id Space) = id from invFun_comp injective_id]; exact contDiff_id)

def Room (r : ℕ) (l : Script) (R : ℝ) : Prop :=
  ∀ g ∈ waypoints l, ∀ z, ‖z‖ ≤ 257 → CBound (r + 1) g z (R - 2)

lemma exists_room (r : ℕ) (l : Script) : ∃ R : ℝ, 300 ≤ R ∧ Room r l R := by
  obtain ⟨M, h⟩ := waypoint_bounds (r + 1) l 257
  refine ⟨max 300 (M + 2), le_max_left .., fun g hg z hz => (h g hg z hz).1.mono (by est)⟩

def compCost (k : ℕ) (M : ℝ) := (k.factorial : ℝ) * max 1 M ^ k

lemma comp_cb {f g : Map} {k : ℕ} {M N : ℝ} {z : Space}
    (hg : CBound k g (f z) N) (hf : CBound k f z M) :
    CBound k (g ∘ f) z (compCost k M * N) :=
  (hg.comp hf).mono (by rw [compCost, mul_right_comm])

structure Ready (r : ℕ) (l : Script) (p : Program) (s : Setting) : Prop where
  room : Room r l p.radius
  back : ∀ g ∈ waypoints l, ∀ z, ‖z‖ ≤ p.radius → CBound (r + 1) (invFun g) z s.N
  forward : compCost r p.radius ≤ s.N
  pullback : lipCoeff r p.radius ≤ s.N
  perturb : compCost r 257 ≤ s.N
  stability : lipCoeff r 257 ≤ s.N
  tuned : Tuned r p s
  flow : ∀ c : Cmd × ℝ, c ∈ l → ∀ t, |t| ≤ 1 → ∀ z, ‖z‖ ≤ p.radius →
    CBound (r + 2) (uncurry c.1.step) (t, z) s.N
  lip : lipCoeff r 1 ≤ s.N

lemma eventually_ready {r : ℕ} {l : Script} {p : Program} (hr : Room r l p.radius) :
    ∀ᶠ s in refining, Ready r l p s := by
  obtain ⟨M, h⟩ := waypoint_bounds (r + 1) l p.radius
  have hf : ∀ᶠ s in refining, ∀ c ∈ l, ∀ t : ℝ, |t| ≤ 1 → ∀ z, ‖z‖ ≤ p.radius →
      CBound (r + 2) (uncurry c.1.step) (t, z) s.N := by
    refine (List.finite_toSet l).eventually_all.mpr fun c _ => ?_
    obtain ⟨C, hC⟩ := compact_cb (k := r + 2) c.1.contDiff_step
      ((isCompact_Icc (a := -1) (b := 1)).prod (isCompact_closedBall 0 p.radius))
    exact (large C).mono fun s hs t ht z hz =>
      (hC (t, z) ⟨abs_le.mp ht, mem_closedBall_zero_iff.mpr hz⟩).mono hs
  filter_upwards [large M, large (compCost r p.radius), large (lipCoeff r p.radius),
    large (compCost r 257), large (lipCoeff r 257), eventually_tuned r p, hf,
    large (lipCoeff r 1)] using
    fun _ hm => Ready.mk hr (fun g hg z hz => (h g hg z hz).2.mono hm)

/-! ## Error budget for transitions -/

/-- Stage boundary: ideal prefix, frame, phase. -/
structure Pose where
  path : Map
  frame : Frame
  phase : ℝ

def Pose.seed (c : Pose) := c.frame.send c.phase ∘ c.path

lemma distortion {f a b : Map} {k : ℕ} {A B δ : ℝ} {z : Space}
    (hf : ∀ w, ‖w‖ ≤ A → CBound (k + 1) f w B)
    (ha : CBound k a z A) (hb : CBound k b z A) (hd : CBound k (a - b) z δ) :
    CBound k (f ∘ a - f ∘ b) z (lipCoeff k A * B * δ) := by
  have hs := (convex_closedBall (0 : Space) A).segment_subset
    (mem_closedBall_zero_iff.mpr ha.norm_le) (mem_closedBall_zero_iff.mpr hb.norm_le)
  exact CBound.comp_sub (fun _ hw => hf _ (mem_closedBall_zero_iff.mp (hs hw)))
    ha.sub_center hb.sub_center hd

namespace Trial

variable (x : Trial)

def cap := (x.s.N ^ (10 : ℕ))⁻¹

/-- Close in coordinates at the current stage pulled back by the ideal prefix. -/
def Close (z : Space) (v : Map) (d : ℝ) : Prop :=
  CBound x.r (v - id) z (x.s.N ^ (4 : ℕ) * d)

/-- Can advance between two stage boundaries. Cost `e` is additive.
Below threshold, if we start with an input perturbation controlled by
used budget d, the new perturbation fits budget d+e. -/
structure Move (c c' : Pose) (n : ℕ) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  carry : ∀ {z}, z ∈ testDomain x.l → ∀ {v d}, x.Close z v d → d + e ≤ x.cap →
    x.CanRun n (c.seed (v z)) ∧
    ∃ v', (∀ y, x.e.through^[n] (c.seed (v y)) = c'.seed (v' y)) ∧ x.Close z v' (d + e)

variable {x} {c c' c'' : Pose} {z : Space} {d e e' : ℝ} {v a b : Map} {m n : ℕ}

lemma Close.mono (h : x.Close z v d) (hle : d ≤ e) : x.Close z v e :=
  CBound.mono h (by trop [x.wide.big, hle])

lemma Move.mono (h : x.Move c c' m e) (hle : e ≤ e') : x.Move c c' m e' where
  nonneg := h.nonneg.trans hle
  carry hz _ _ hv hcap := by
    obtain ⟨can, v', hv', hc⟩ := h.carry hz hv (by est [hcap, hle])
    exact ⟨can, v', hv', hc.mono (by est [hle])⟩

lemma Move.refl : x.Move c c 0 0 := by
  refine ⟨le_rfl, ?_⟩
  intros z _ v d hv _
  exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, v, fun _ => rfl, by rwa [add_zero]⟩

lemma Move.trans (h : x.Move c c' m e) (h' : x.Move c' c'' n e') :
    x.Move c c'' (m + n) (e + e') where
  nonneg := add_nonneg h.nonneg h'.nonneg
  carry hz _ _ hv hcap := by
    obtain ⟨can, v', he, hv'⟩ := h.carry hz hv (by est [hcap, h'.nonneg])
    obtain ⟨can', v'', he', hv''⟩ := h'.carry hz hv' (by rwa [add_assoc])
    refine ⟨can.trans (by rwa [he]), v'', fun y => ?_, by rwa [← add_assoc]⟩
    rw [Nat.add_comm, Function.iterate_add_apply, he, he']

lemma Close.cb (h : x.Close z v d) (hd : d ≤ x.cap) (hz : z ∈ testDomain x.l) :
    CBound x.r v z 257 := by
  refine ((CBound.add h CBound.id).mono ?_).congr
    (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  have : x.s.N ^ (4 : ℕ) * d ≤ 1 := by
    unfold cap at hd
    trop [hd, x.wide.big]
  est [this, hz.1]

variable (H : Ready x.r x.l x.p x.s)
include H

lemma Close.push (h : x.Close z v d) (hd : d ≤ x.cap) (hz : z ∈ testDomain x.l)
    (ha : a ∈ waypoints x.l) :
    CBound x.r (a ∘ v - a) z (x.s.N ^ (4 : ℕ))⁻¹ := by
  have hv := h.cb hd hz
  have h0 : CBound x.r id z 257 := CBound.id.mono (by est [hz.1])
  have hf (w) (hw : ‖w‖ ≤ 257) : CBound (x.r + 1) a w x.s.N :=
    (H.room a ha w hw).mono (by est [x.wide.rad])
  refine (distortion hf hv h0 h).mono ?_
  unfold cap at hd
  trop [hd, H.stability, lipCoeff_pos x.r 257, x.wide.big]

/-- Local estimate for pulling the actual stage to the interaction picture. -/
lemma conjugate {g u : Map}
    (ha : a ∈ waypoints x.l) (hb : b ∈ waypoints x.l) (hg : g ∘ a = b)
    (hz : ‖z‖ ≤ 257) (h : CBound x.r (u - g) (a z) e) (he : e ≤ x.cap) :
    CBound x.r (invFun b ∘ u ∘ a - id) z (x.s.N ^ (3 : ℕ) * e) := by
  have fa := (H.room _ ha _ hz).of_le (Nat.le_succ _)
  have fb := (H.room _ hb _ hz).of_le (Nat.le_succ _)
  have diff : CBound x.r (u ∘ a - b) z (x.s.N * e) := by
    rw [← hg]
    exact (comp_cb h (fa.mono (show _ ≤ x.p.radius by est))).mono
      (by trop [H.forward, h.nonneg])
  have hx : CBound x.r (u ∘ a) z x.p.radius := by
    refine ((diff.add fb).mono ?_).congr
      (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
    have : x.s.N * e ≤ 1 := by unfold cap at he; trop [he, x.wide.big]
    est [this]
  rw [← invFun_comp (waypoint_bij hb).1]
  refine (distortion (H.back _ hb) hx (fb.mono (by est)) diff).mono ?_
  trop [H.pullback, h.nonneg, x.s.N_pos]

/-- Stage induction principle. -/
lemma move {g : Map} (ha : c.path ∈ waypoints x.l) (hb : c'.path ∈ waypoints x.l)
    (hg : g ∘ c.path = c'.path) (he : 0 ≤ e)
    (h : ∀ z ∈ testDomain x.l, ∀ w, dist w (c.path z) ≤ 1 / 16 →
      x.Accurate c.frame c'.frame c.phase c'.phase n g w e) :
    x.Move c c' n e := by
  refine ⟨he, ?_⟩
  intro z hz v d hv htot
  have hd : d ≤ x.cap := by est [htot, he]
  have hd0 : 0 ≤ d := by trop [CBound.nonneg hv, x.s.N_pos]
  have hw := hv.cb hd hz
  have near : dist (c.path (v z)) (c.path z) ≤ 1 / 16 := by
    rw [dist_eq_norm]
    exact (hv.push H hd hz ha).norm_le.trans (by trop [x.wide.big])
  obtain ⟨can, u, hu, hcb⟩ := h z hz _ near
  refine ⟨can, (invFun c'.path ∘ u ∘ c.path) ∘ v, fun y => ?_, ?_⟩
  · unfold Pose.seed
    dsimp only [comp_apply]
    rw [rightInverse_invFun (waypoint_bij hb).2, hu]
  · have est₀ := conjugate H ha hb hg hw.norm_le hcb (by est [htot, hd0])
    refine (((comp_cb est₀ hw).add hv).mono ?_).congr
      (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)
    rw [add_comm d, mul_add]
    refine add_le_add_left ?_ _
    trop [H.perturb, he, x.s.N_pos]

lemma margin (ha : a ∈ waypoints x.l)
    (hz : z ∈ testDomain x.l) {w : Space} (hw : dist w (a z) ≤ 1 / 16) :
    ‖w‖ ≤ x.p.radius - 1 := by
  have h := (H.room _ ha z (by est [hz.1])).norm_le
  est [hw, h, norm_le_insert' w (a z)]

/-- Variant for internal stages (no endpoint mask constraint). -/
lemma move_full {g : Map} (ha : c.path ∈ waypoints x.l) (hb : c'.path ∈ waypoints x.l)
    (hg : g ∘ c.path = c'.path) (he : 0 ≤ e)
    (h : ∀ z, ‖z‖ ≤ x.p.radius → x.Inside x.E.mask z →
      x.Accurate c.frame c'.frame c.phase c'.phase n g z e) :
    x.Move c c' n e := by
  refine move H ha hb hg he (fun z hz w hw => ?_)
  have hm := margin H ha hz hw
  refine h w (by est [hm]) (fun y hy => ?_)
  rw [mem_closedBall] at hy
  have h' : ‖y‖ ≤ x.p.radius := by est [hm, hy, norm_le_insert' y w]
  exact ⟨(norm_fst_le y).trans h', h'⟩

omit H in
lemma d_step (g : Cmd) (z : Space) (s : ℝ) :
    fderiv ℝ (uncurry g.step) (0, z) ((s, z) - (0, z)) = s • g.X z := by
  have h := (g.contDiff_step (r := 1)).differentiable (by simp)
  have f : HasDerivAt (fun t : ℝ => (t, z)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ z)
  have d := ((h _).hasFDerivAt.comp_hasDerivAt 0 f).unique (g.deriv_X 0 z)
  rw [show (s, z) - (0, z) = s • ((1, 0) : ℝ × Space) by apply Prod.ext <;> simp,
      map_smul, d, g.step_zero]

/-- First-order Taylor bound for the exact command flow. -/
lemma small_flow {g : Cmd} {t s : ℝ} (ht : (g, t) ∈ x.l)
    (hs : |s| ≤ x.μ) (hz : ‖z‖ ≤ x.p.radius) :
    CBound x.r (id - g.step s) z (x.s.N ^ (200 : ℕ))⁻¹ ∧
    CBound x.r ((id + s • g.X) - g.step s) z (x.μ * (x.s.N ^ (200 : ℕ))⁻¹) := by
  let F (t : ℝ) (w : Space) := (t, w)
  have h₁ (t : ℝ) : CBound x.r (fun w => F t w - F t z) z 1 :=
    ((CBound.const (t - t)).prodMk CBound.sub_id).mono (by rw [sub_self, norm_zero]; est)
  have hd : CBound x.r (fun w => F s w - F 0 w) z x.μ := by
    refine ((CBound.const (s, (0 : Space))).mono ?_).congr (Eventually.of_forall fun w => ?_)
    · rw [Prod.norm_def, norm_zero]
      exact max_le hs x.μ_pos.le
    · exact Prod.ext (sub_zero _) (sub_self _)
  have seg (p) (hp : p ∈ segment ℝ (F s z) (F 0 z)) :
      CBound (x.r + 2) (uncurry g.step) p x.s.N := by
    have hm := ((convex_Icc (-1 : ℝ) 1).prod (convex_closedBall (0 : Space) x.p.radius))
      |>.segment_subset (x := F s z) (y := F 0 z)
      ⟨abs_le.mp (hs.trans x.μ_lt.le), mem_closedBall_zero_iff.mpr hz⟩
      ⟨show 0 ∈ Icc (-1 : ℝ) 1 from ⟨by est, by est⟩, mem_closedBall_zero_iff.mpr hz⟩ hp
    exact H.flow _ ht p.1 (abs_le.mpr hm.1) p.2 (mem_closedBall_zero_iff.mp hm.2)
  constructor
  · refine ((CBound.comp_sub (a := F s) (b := F 0)
      (fun p hp => (seg p hp).of_le (Nat.le_succ _)) (h₁ _) (h₁ _) hd).mono ?_).neg.congr
      (Eventually.of_forall fun w => ?_)
    · trop [H.lip, x.μ_hi, x.μ_pos, x.wide.big]
    · change w - _ = -(g.step s w - g.step 0 w)
      rw [g.step_zero, neg_sub]
  · refine ((CBound.comp_sub_quad (a := F s) (b := F 0) seg
      (h₁ _) (h₁ _) hd).mono ?_).neg.congr (Eventually.of_forall fun w => ?_)
    · have h : 0 < (2 : ℝ) ^ x.r ∧ 2 ^ x.r ≤ x.s.N := ⟨pow_pos (by est) _,
        (pow_le_pow_right₀ (by est) (Nat.le_add_right _ 2)).trans x.wide.two⟩
      trop [h, H.lip, x.μ_hi, x.μ_pos, x.wide.big]
    · dsimp only [F, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, id_eq, uncurry_apply_pair]
      rw [d_step, g.step_zero, ← sub_add_eq_sub_sub, neg_sub]

/-! ## Basic moves -/

variable {q s t : ℝ} {u w : Frame}

lemma rotate (ha : a ∈ waypoints x.l)
    (h : ‖cis (q - s) - 1‖ ≤ (x.s.N ^ (297 : ℕ))⁻¹) :
    x.Move ⟨a, u, q⟩ ⟨a, u, s⟩ 0 (x.s.N ^ (296 : ℕ))⁻¹ :=
  move_full (g := id) H ha ha rfl (by trop [x.wide.big]) fun _ hz _ => accurate_reset h hz

lemma wire (ha : a ∈ waypoints x.l)
    (hw : Plain x.E n u w) (hn : n ≤ 2 * x.s.beat) :
    x.Move ⟨a, u, q⟩ ⟨a, w, x.tick q n⟩ n (x.s.N ^ (688 : ℕ))⁻¹ := by
  have hn' : (n : ℝ) ≤ 2 * x.s.beat := by exact_mod_cast hn
  exact move_full (g := id) H ha ha rfl (by trop [x.wide.big])
    fun _ _ hz => accurate_wire H.tuned hw (by trop [x.beat_le, hn', x.wide.big]) hz

lemma wire_end (ha : a ∈ waypoints x.l) (lo : ℝ)
    (hw : Wire x.E (endMask lo) (fun _ => True) (2 * x.s.beat) u w)
    (h : ∀ z ∈ testDomain x.l, ‖a z‖ ≤ 256 ∧ xCoord (a z).1 ∈ Icc lo (lo + 100)) :
    x.Move ⟨a, u, q⟩ ⟨a, w, x.tick q (2 * x.s.beat)⟩ (2 * x.s.beat) (x.s.N ^ (688 : ℕ))⁻¹ := by
  have hn : ((2 * x.s.beat : ℕ) : ℝ) ≤ x.s.N ^ (303 : ℕ) := by
    push_cast
    trop [x.beat_le, x.wide.big]
  refine move (g := id) H ha ha rfl (by trop [x.wide.big])
    (fun z hz y hy => accurate_wire H.tuned hw hn (fun v hv => ?_))
  change dist y (a z) ≤ _ at hy
  rw [mem_closedBall] at hv
  have hm := margin H ha hz hy
  obtain ⟨hn, hlo, hhi⟩ := h z hz
  have hd : dist v (a z) ≤ 1 / 4 := by est [hy, hv, dist_triangle v y (a z)]
  have hv₁ : ‖v.1‖ ≤ 300 := by est [hn, hd, norm_fst_le v, norm_le_insert' v (a z)]
  have hd₁ : ‖v.1 - (a z).1‖ ≤ 1 / 4 := (norm_fst_le (v - a z)).trans (by rwa [← dist_eq_norm])
  have hd₂ := (abs_xCoord_sub_le ..).trans hd₁
  exact ⟨⟨hv₁, by est [hd₂, hlo], by est [hd₂, hhi]⟩,
    by est [hm, hv, norm_le_insert' v y]⟩

lemma planar (ha : a ∈ waypoints x.l) (hb : b ∈ waypoints x.l)
    {g : Shear} (hg : (Cmd.planar g).step t ∘ a = b) (ht : (Cmd.planar g, t) ∈ x.l)
    (hop : Hop x.E x.E.mask (g.step t) u w) (hu : u.Valid x.E.σ) (hw : w.Valid x.E.σ) :
    x.Move ⟨a, u, q⟩ ⟨b, w, x.tick q 1⟩ 1 (x.s.N ^ (1000 : ℕ))⁻¹ :=
  move_full H ha hb hg (by trop [x.wide.big])
    fun _ hz _ => accurate_planar ht hop hu hw hz

lemma correction_move (ha : a ∈ waypoints x.l) (hb : b ∈ waypoints x.l)
    {g : Cmd} (hg : g.step s ∘ a = b) (ht : (g, t) ∈ x.l) (hs : |s| ≤ x.μ) :
    x.Move ⟨a, u, q⟩ ⟨b, u, q⟩ 0 (x.s.N ^ (200 : ℕ))⁻¹ :=
  move_full H ha hb hg (by trop [x.wide.big])
    fun _ hz _ => accurate_zero (small_flow H ht hs hz).1

lemma octet (ha : a ∈ waypoints x.l) (hb : b ∈ waypoints x.l)
    {g : Axis} (hg : (Cmd.mixed g).step (x.stepTime t) ∘ a = b)
    (ht : (Cmd.mixed g, t) ∈ x.l) {i : ℕ} (hi : i ≤ x.s.M)
    (ho : Octet x.E x.b x.demand g t i u w) :
    x.Move ⟨a, u, x.phase i⟩ ⟨b, w, x.phase (i + 1)⟩ (x.octLen i)
      (x.μ * (x.s.N ^ (69 : ℕ))⁻¹) := by
  refine move_full H ha hb hg (by trop [x.wide.big, x.μ_pos]) fun _ hz hi' =>
    ((accurate_octet H.tuned hi ho hi').change
      (small_flow H ht (x.abs_step t).le hz).2).mono ?_
  trop [x.wide.big, x.μ_pos]

/-! ## Composing performances -/

lemma buffer (ha : a ∈ waypoints x.l) (hw : Plain x.E (2 * x.s.beat) u w) :
    x.Move ⟨a, u, x.φ⟩ ⟨a, w, x.φ⟩ (2 * x.s.beat) (x.s.N ^ (295 : ℕ))⁻¹ :=
  ((wire H ha hw le_rfl).trans (rotate H ha x.reset_two)).mono
    (by trop [x.wide.big])

lemma planar_block {g : Shear} (ha : a ∈ waypoints x.l)
    (hb : b ∈ waypoints x.l) (hg : (Cmd.planar g).step t ∘ a = b)
    (ht : (Cmd.planar g, t) ∈ x.l) (hp : PlanarBlock x.E g t u w) :
    ∃ n, x.Move ⟨a, u, x.φ⟩ ⟨b, w, x.φ⟩ n (x.s.N ^ (60 : ℕ))⁻¹ := by
  obtain ⟨u', w', n, m, hn, h, hp, h'⟩ := hp
  change _ = 2 * x.s.beat at hn
  have r := ((wire (q := x.φ) H ha h (by omega)).trans
    (planar H ha hb hg ht hp h.valid_end h'.valid_start)).trans (wire H hb h' (by omega))
  rw [← tick_add _ _ n 1, ← tick_add, hn] at r
  exact ⟨_, (r.trans (rotate H hb x.reset_two)).mono (by trop [x.wide.big])⟩

lemma mixed_block {g : Axis} (ht : (Cmd.mixed g, t) ∈ x.l)
    (ha : ∀ s, |s| ≤ |t| + 1 → (Cmd.mixed g).step s ∘ a ∈ waypoints x.l)
    (hm : MixedBlock x.E x.b x.demand g t u w) :
    ∃ n, x.Move ⟨a, u, x.φ⟩ ⟨(Cmd.mixed g).step t ∘ a, w, x.φ⟩ n (x.s.N ^ (60 : ℕ))⁻¹ := by
  obtain ⟨u', w', hu, hseries, hw⟩ := hm
  have ht' : |t| ≤ x.s.N := x.wide.times _ ht
  have hc := (x.count_lt t).le
  let path (i : ℕ) := (Cmd.mixed g).step (i * x.stepTime t) ∘ a
  have hp (i) (hi : i ≤ x.count t) : path i ∈ waypoints x.l := ha _ (x.elapsed ht' hi)
  have hzero : path 0 = a := by
    funext z; unfold path; rw [comp_apply, Nat.cast_zero, zero_mul, Cmd.step_zero]
  have run (i) (hi : i ≤ x.count t) (v : Frame)
      (hs : Series i (Octet x.E x.b x.demand g t) u' v) :
      ∃ n, x.Move ⟨a, u', x.φ⟩ ⟨path i, v, x.phase i⟩ n (i * (x.μ * (x.s.N ^ (69 : ℕ))⁻¹)) := by
    induction i generalizing v with
    | zero =>
      obtain rfl := series_zero.mp hs
      rw [x.phase_zero, hzero, Nat.cast_zero, zero_mul]
      exact ⟨0, Move.refl⟩
    | succ i ih =>
      obtain ⟨v', hs, ho⟩ := series_succ.mp hs
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨n, h⟩ := ih hi' v' hs
      rw [Nat.cast_succ, add_mul, one_mul]
      refine ⟨_, h.trans (octet H (hp _ hi') (hp _ hi) ?_ ht (hi'.trans hc) ho)⟩
      funext z
      unfold path
      rw [comp_apply, comp_apply, comp_apply, ← Cmd.step_add, Nat.cast_succ, add_mul, one_mul]
  have h0 : a ∈ waypoints x.l := hzero ▸ hp 0 (Nat.zero_le _)
  have hb := ha t (by est)
  obtain ⟨n, r⟩ := run _ le_rfl w' hseries
  have r1 := ((buffer H h0 hu).trans r).trans (rotate H (hp _ le_rfl) (x.reset_loop hc))
  have hend : (Cmd.mixed g).step (t - x.count t * x.stepTime t) ∘ path (x.count t) =
      (Cmd.mixed g).step t ∘ a := by
    funext z
    unfold path
    rw [comp_apply, comp_apply, comp_apply, ← Cmd.step_add, add_sub_cancel]
  have r2 := r1.trans (correction_move H (hp _ le_rfl) hb hend ht (x.leftover ht'))
  refine ⟨_, (r2.trans (buffer H hb hw)).mono ?_⟩
  trop [x.repetitions ht', x.wide.big]

lemma blocks {l : Script} (hl : l ⊆ x.l)
    (ha : ∀ g ∈ waypoints l, g ∘ a ∈ waypoints x.l)
    (hs : Blocks x.E x.b x.demand l u w) :
    ∃ n, x.Move ⟨a, u, x.φ⟩ ⟨l.act ∘ a, w, x.φ⟩ n (l.length * (x.s.N ^ (60 : ℕ))⁻¹) := by
  induction l generalizing a u with
  | nil =>
    obtain rfl : u = w := hs
    rw [List.length_nil, Nat.cast_zero, zero_mul]
    exact ⟨0, Move.refl⟩
  | cons c l ih =>
    obtain ⟨g, t⟩ := c
    obtain ⟨v, hb, hs⟩ := hs
    have ht := hl (List.mem_cons_self (a := (g, t)))
    have part (s) (h : |s| ≤ |t| + 1) := ha _ (waypoint_partial h _)
    obtain ⟨n, r⟩ : ∃ n, x.Move ⟨a, u, x.φ⟩ ⟨g.step t ∘ a, v, x.φ⟩ n (x.s.N ^ (60 : ℕ))⁻¹ := by
      cases g
      · exact planar_block H (ha id (waypoint_id _)) (part _ (by est)) rfl ht hb
      · exact mixed_block H ht part hb
    obtain ⟨m, h⟩ := ih (a := g.step t ∘ a) (fun _ hm => hl (List.mem_cons_of_mem _ hm))
      (fun _ hp => ha _ (waypoint_cons hp _)) hs
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact ⟨_, r.trans h⟩

/-- Approximation by a whole performance. -/
theorem plays {δ : ℝ} (hs : Performance x.E x.b x.demand x.l)
    (hδ : (x.s.N ^ (4 : ℕ))⁻¹ ≤ δ) :
    Success x.r x.l x.p x.s x.e δ := by
  obtain ⟨mark, u, w, hmark, hu, hs, hw⟩ := hs
  obtain ⟨n, r⟩ := blocks (a := id) H (fun _ h => h) (fun _ h => h) hs
  have h₀ := waypoint_id x.l
  have h₁ := waypoint_act x.l
  have opening := (wire_end (q := x.φ) H h₀ 100 hu
    (fun _ hz => ⟨hz.1, hz.2.1.1, hz.2.1.2.trans (by est)⟩)).trans (rotate H h₀ x.reset_two)
  have closing := (wire_end (q := x.φ) H h₁ 102 hw
    (fun _ hz => ⟨hz.2.2.1, hz.2.2.2.1, by est [hz.2.2.2.2]⟩)).trans (rotate H h₁ x.reset_two)
  let total := 2 * x.s.beat + n + 2 * x.s.beat
  let f := rootFrame (x.p.sigma x.s) mark
  have hf : f.Valid x.E.σ := hu.valid_start
  have full : x.Move ⟨id, f, x.φ⟩ ⟨x.l.act, f, x.φ⟩ total x.cap := by
    refine ((opening.trans r).trans closing).mono ?_
    unfold cap
    trop [x.wide.len, x.wide.big]
  refine ⟨total, mark, x.φ, by unfold total; have := beat_pos x.s; omega, hmark, ?_⟩
  intro _ z hz
  have h0 : x.Close z id 0 := by
    rw [Close, sub_self, mul_zero]
    exact CBound.zero
  obtain ⟨can, v, he, hv⟩ := full.carry hz h0 (zero_add _).le
  rw [zero_add] at hv
  refine ⟨can, ((hv.push H le_rfl hz h₁).mono hδ).congr
    (Eventually.of_forall fun y => ?_)⟩
  change f.recv x.φ (x.e.through^[total] (f.send x.φ y)) - _ = _
  have he' : x.e.through^[total] (f.send x.φ y) = f.send x.φ (x.l.act (v y)) := he y
  rw [he', hf.recv_send (x.p.sigma_pos x.s).ne']
  rfl

end Trial

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Analysis

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force

open Analysis Filter

public theorem spec : ScoreSpec → Spec := by
  intro score r l hl
  obtain ⟨R, hR, hr⟩ := exists_room r l
  obtain ⟨p, hp, he, w₀, h⟩ := score l hl R hR
  subst R
  refine ⟨p, hp, fun δ hδ => refining_iff.mp ?_⟩
  have hw : ∀ᶠ s in refining, w₀ ≤ s.w :=
    refining_iff.mpr ⟨w₀, fun _ _ hw => hw⟩
  filter_upwards [hw, refining_valid, Analysis.eventually_wide r l hp, eventually_ready hr,
    large δ⁻¹] with s hw hs wide ready big m works
  obtain ⟨b, good, order⟩ := h s hs hw
  let lab : Lab := ⟨r, l, p, s, b, m, hp, hs, good, works, wide⟩
  obtain ⟨k, ok, signal⟩ := lab.pick
  refine ⟨_, ok, fun e worksE => ?_⟩
  let x : Trial := ⟨lab, k, signal, e, worksE⟩
  exact Trial.plays (x := x) ready (order _ x.valid)
    (show (s.N ^ (4 : ℕ))⁻¹ ≤ δ by trop [hδ, big, wide.big])

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force
