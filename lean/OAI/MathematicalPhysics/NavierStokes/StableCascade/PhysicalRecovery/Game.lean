module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Cover
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameStatement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.PhysicalEstimates
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Radial

/-!
# Physical envelope invariant (Paper IV GH)

We need the analogue of the manuscript's low-frequency argument through
arbitrarily many epochs without a uniform energy bound. As in the manuscript
we use the **physical mild equation** (here allowing a small drift), with no
resets at changes of the comparison fields. We use an envelope variant:

* freeze a weight at a given epoch; earlier envelopes are tighter than this
  frozen weight;
* use the mild equation to estimate changes in velocity under the frozen
  weight (`interior_estimate`);
* near the center use agreement with a model at the last mesh point. Far
  away, release a reserve in the cost to pay for change in time.
  This sustains a sharp first-jet envelope regardless of the number
  of transfers;
* the velocity bound at very large radius now supplies the low-frequency
  error in the curl estimate. No curl test is needed beyond that radius.

The envelope can be measured from every translate of the epoch center by
a separated period group. At a point near any copy, the footprint at
that copy follows by translation from the one in the original frame.

This proves all clauses of the GH invariant, including arbitrary stopping
and the tests at zero gaps and changes of epoch.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped Real ContDiff Topology

namespace StableCascade.PhysicalRecovery
open scoped FastVector

namespace Game

open Trop (Trigger)

@[local trop_rule] lemma ruleP (p : Param) : Trop.Trigger p.P (10 ≤ p.P) := p.P_lb
@[local trop_rule] lemma ruleA (p : Param) : Trop.Trigger p.A (1 ≤ p.A) := p.one_le_A
@[local trop_rule] lemma ruleR (p : Param) : Trop.Trigger p.R (1 ≤ p.R) := p.one_le_R
@[local trop_rule] lemma ruleh (p : Param) : Trop.Trigger p.h (0 < p.h) := p.curl_pos
attribute [local trop_rule] radial_pos
@[local trop_rule] lemma ruleQ (p : Param) : Trigger p.Q (10 ≤ p.Q) := p.Q_lb
@[local trop_rule] lemma ruleJ (p : Param) : Trigger p.J (p.P ^ 32 ≤ p.J) := p.large
@[local trop_rule] lemma ruleL (f : Frame) : Trigger f.l (0 < f.l) := f.pos
@[local trop_rule] lemma ruleRadius (r : Radius) (x) : Trigger (r x) (0 < r x) := r.pos x

@[local trop_rule] lemma ruleRad (r : SpatialWeight) (x) : Trigger (r x) (0 < r x) := r.pos x

/-- Deadline only decreases under epoch shift. -/
def deadline (e : Epoch) : ℝ := e.timeLab 4

/-- Price for velocity and its first jet in the invariant.
When `a ≤ r` there is credit left here for change, all the
way up to the deadline (`a` parabolic distance still to go
at the higher-jet cost). -/
def price (p : Param) (r a : ℝ) : ℝ := p.Q / (r + min r a)

structure Geometry (p : Param) (e : Epoch) : Prop where
  nonneg : 0 ≤ e.t
  len : e.f.l ≤ 1
  fits : ∀ x, p.weightRadius e x ≤ p.core x

def Paid {p : Param} (L : Cover p) (v : ℝ → R3 → R3) (e : Epoch) (t : ℝ) : Prop :=
  ∀ x, JetBoundAt 1 1 (L.weight e x) (v t) x
    (price p (L.weight e x) √(p.J * (deadline e - t)))

/-- Invariant at epoch `e` and elapsed local time `T`. -/
structure State {p : Param} (L : Cover p) (life : EReal) (v : ℝ → R3 → R3) (e : Epoch) (T : ℝ) :
    Prop where
  geom : Geometry p e
  elapsed : T ∈ Icc 0 2
  live : (e.timeLab T : EReal) < life
  paid : ∀ t ∈ Icc 0 (e.timeLab T), Paid L v e t

variable {p : Param} {L : Cover p} {e : Epoch} {life : EReal} {v drift : ℝ → R3 → R3} {T : ℝ}

lemma State.now_nonneg (st : State L life v e T) : 0 ≤ e.timeLab T :=
  st.geom.nonneg.trans (e.t_le st.elapsed.1)

lemma Geometry.len_le (g : Geometry p e) (x : R3) : e.f.l ≤ p.weightRadius e x := by
  rw [Param.weight_eq]
  pay [g.len, p.one_le_B]

lemma Geometry.repeated_len (g : Geometry p e) (L : Cover p) (x) : e.f.l ≤ L.weight e x :=
  g.len_le (x - (p.weightRadius e).index L.periods x)

lemma Geometry.repeated_fits (g : Geometry p e) (L : Cover p) (x) :
    L.weight e x ≤ L.core x := L.weight_mono rfl g.fits x

lemma Paid.sharp {t} (h : Paid L v e t) (x : R3) :
    JetBoundAt 1 1 (L.weight e x) (v t) x (p.Q / L.weight e x) :=
  (h x).weaken (by unfold price; pay [])

lemma State.speed (st : State L life v e T) (t) (ht : t ∈ Icc 0 (e.timeLab T)) (x) :
    ‖v t x‖ ≤ p.P / L.weight e x :=
  ((st.paid t ht).sharp x).norm_le.trans (by pay [p.Q_le])

lemma nested (st : State L life v e T) {e' : Epoch} (ht : e'.t = e.timeLab T)
    (hl : e'.f.l ≤ e.f.l / 2) (hd : dist e'.f.c e.f.c ≤ p.B ^ 3 * e.f.l) :
    State L life v e' 0 := by
  have now : e'.timeLab 0 = e.timeLab T := e'.timeLab_zero.trans ht
  have dead : deadline e' ≤ deadline e := by
    simp only [deadline, Epoch.timeLab, ht, add_assoc]
    apply add_le_add le_rfl
    pay [st.elapsed.1, st.elapsed.2, hl]
  have le x : p.weightRadius e' x ≤ p.weightRadius e x := by
    simp only [Param.weight_eq, ← dist_eq_norm]
    exact min_le_min le_rfl (p.shift_le hl hd x)
  have g : Geometry p e' :=
    ⟨ht.symm ▸ st.now_nonneg, by pay [hl, st.geom.len], fun x => (le x).trans (st.geom.fits x)⟩
  refine ⟨g, ⟨le_rfl, by norm_num⟩, by rw [now]; exact st.live, ?_⟩
  rw [now]
  intro t h x
  have mono : L.weight e' x ≤ L.weight e x := L.weight_mono rfl le x
  refine ((st.paid t h x).shrink mono).weaken ?_
  unfold price
  exact div_le_div_of_nonneg_left p.Q_pos.le (by pay [])
    (add_le_add mono (min_le_min mono (by gcongr; pay [])))

/-! ## Envelopes under the frozen speed bound -/

/-- Drift budget; small enough both to use the mild estimate
and to fit the vorticity tolerance. -/
def width (p : Param) (ε : ℝ) : ℝ :=
  min (1 / (p.R ^ p.k * p.R))
    (ε / (p.P * p.R) ^ 4 / (1024 * p.J))

lemma width_cost (p : Param) {ε : ℝ} (he : 0 ≤ ε) :
    0 ≤ width p ε ∧ (0 < ε → 0 < width p ε) := by
  unfold width
  have h := one_le_pow₀ (n := p.k) p.one_le_R
  exact ⟨by pay [h, he], fun h' => by pay [h, h']⟩

structure Setup {p : Param} (L : Cover p) (ε : ℝ) (life : EReal) (v drift : ℝ → R3 → R3) : Prop where
  nonneg : 0 ≤ ε
  reg : DriftRegular p.ν p.k (width p ε) life v drift
  periodic : ∀ t : ℝ, 0 ≤ t → t < life → L.Periodic (v t)
  start : L.Start (v 0)
  exponent : ∃ n : ℕ, WeightedInterior p.k n ∧ p.P ^ n ≤ p.J
  recovery : ∃ C, 1 ≤ C ∧ C ≤ p.J ∧ CurlEstimate C

-- Outer tolerance, including zero
variable {err : ℝ}

lemma drift_bound {r : SpatialWeight} (hr : r.cap ≤ p.R)
    {w : R3 → R3} (hw : JetBoundOn p.k 1 1 w univ (width p err)) (x : R3) :
    JetBoundAt p.k 1 (r x) w x (1 / r x) := by
  have h := (hw x (mem_univ x)).weaken
    (show width p err ≤ 1 / (p.R ^ p.k * p.R) from min_le_left ..)
  have hx := (r.le_cap x).trans hr
  refine ((h.scale p.one_le_R).shrink ?_).weaken ?_
  · simpa only [mul_one] using hx
  · pay [hx, r.pos x, one_le_pow₀ (n := p.k) p.one_le_R]

lemma visc {B : ℝ} (hb : p.P ≤ B) : p.ν ∈ Icc (1 / B) B :=
  ⟨(one_div_le_one_div_of_le p.P_pos hb).trans p.visc.1, p.visc.2.trans hb⟩

variable (cfg : Setup L err life v drift)
include cfg

lemma base : State L life v .initial 0 := by
  have wt x : p.weightRadius .initial x = p.core x := by
    simp [Param.weight_eq, Epoch.initial, Param.core_eq, Param.hill]
  have g : Geometry p .initial := ⟨le_rfl, le_rfl, fun x => (wt x).le⟩
  have now : Epoch.initial.timeLab 0 = 0 := Epoch.initial.timeLab_zero
  refine ⟨g, ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  · rw [now, EReal.coe_zero]
    exact cfg.reg.pos
  · rw [now, Icc_self]
    rintro _ rfl x
    rw [L.initial]
    exact (cfg.start.sharp x).weaken (by unfold price; pay [])

lemma envelope {t : ℝ} (g : Geometry p e) (ht : 0 ≤ t) (hl : (t : EReal) < life)
    (hs : ∀ s ∈ Icc 0 t, ∀ x, ‖v s x‖ ≤ p.P / L.weight e x) :
    WeightedEnvelope p.k (L.weight e) p.J v (Icc 0 t) := by
  obtain ⟨n, he, hj⟩ := cfg.exponent
  have hreg := cfg.reg.reg t ht hl
  refine (he _ p.P_lb p.visc hreg.toForced hreg.bc
    (fun t ht => drift_bound (r := L.weight e) le_rfl (hreg.small t ht)) ?_ hs).weaken hj
  intro x
  exact ((cfg.start.jet x).shrink (by pay [g.repeated_fits L x])).weaken (by pay [g.repeated_fits L x])

/-! ## Bootstrapping speed through the next proposal time -/

/-- The compact-time qualitative continuity needed for the velocity
bootstrap. Use the same estimate with constant radius. -/
lemma modulus {T : ℝ} (hT : 0 ≤ T) (hl : (T : EReal) < life)
    (s : ℝ) (hs : s ∈ Icc 0 T) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[Icc 0 T] s, ∀ x,
      dist (v t x) (v s x) < ε := by
  have hreg := cfg.reg.reg T hT hl
  obtain ⟨n, he, -⟩ := cfg.exponent
  obtain ⟨C, hC⟩ := hreg.bc
  let r := Radius.toWeight ⟨0, 1, 1, zero_lt_one, zero_lt_one⟩
  have hr x : r x = 1 := min_eq_left (le_add_of_nonneg_right (norm_nonneg _))
  let B := max p.P C
  have hb : p.P ≤ B := le_max_left ..
  have henv : WeightedEnvelope p.k r (B ^ n) v (Icc 0 T) := by
    refine he r (p.P_lb.trans hb) (visc hb) hreg.toForced hreg.bc
      (fun t ht => drift_bound (r := r) p.one_le_R (hreg.small t ht)) ?_ ?_
    · intro x
      rw [hr, div_one]
      exact ((hC 0 ⟨le_rfl, hT⟩ x (mem_univ x)).shrink (by pay [hb])).weaken (le_max_right ..)
    · intro t ht x
      rw [hr, div_one]
      exact (hC t ht x (mem_univ x)).norm_le.trans (le_max_right ..)
  have hf : Continuous (fun t => B ^ n * |t - s|) := by fun_prop
  have hs' : B ^ n * |s - s| < ε := by simpa
  filter_upwards [hf.continuousAt.continuousWithinAt.eventually (gt_mem_nhds hs'),
    self_mem_nhdsWithin] with t hnear ht x
  rw [dist_eq_norm]
  have hj := (henv.time hs ht x).norm_le
  rw [hr, one_pow, div_one] at hj
  exact hj.trans_lt hnear

/-- Bootstrap with a strict margin. Uses the continuation criterion
to reach the proposed time `b` in the regular lifespan. -/
lemma sustain {a b C ε : ℝ} {w : R3 → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (start : ∀ t ∈ Icc 0 a, ∀ x, ‖v t x‖ ≤ w x)
    (cap : ∀ x, w x ≤ C) (margin : 0 < ε)
    (boost : ∀ t ∈ Icc a b, (t : EReal) < life →
      (∀ s ∈ Icc 0 t, ∀ x, ‖v s x‖ ≤ w x) →
      ∀ x, ε + ‖v t x‖ ≤ w x) :
    (b : EReal) < life ∧ ∀ t ∈ Icc 0 b, ∀ x, ‖v t x‖ ≤ w x := by
  let good := {s | ∀ x, ‖v s x‖ ≤ w x}
  have base : Icc 0 a ⊆ good := start
  have pre (t) (ht : t ∈ Icc 0 b) (hl : (t : EReal) < life) : t ∈ good := by
    rcases le_total t a with h | h
    · exact base ⟨ht.1, h⟩
    have closed : IsClosed (good ∩ Icc a t) := by
      have hc : ContinuousOn (fun s x => ‖v s x‖) (Icc a t) := by
        refine continuousOn_pi.mpr fun x => ?_
        have hc : ContinuousOn (fun s => v s x) (Icc 0 t) := by
          intro s hs
          refine Metric.tendsto_nhds.mpr fun ε hε => ?_
          filter_upwards [modulus cfg ht.1 hl s hs ε hε] with r hr using hr x
        exact (hc.mono (Icc_subset_Icc ha le_rfl)).norm
      rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := w))
    refine closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (base (right_mem_Icc.mpr ha)) ?_ (right_mem_Icc.mpr h)
    intro s hs before
    have s0 := ha.trans hs.1
    have ok : Icc 0 s ⊆ good := by
      rw [← Icc_union_Icc_eq_Icc ha hs.1]
      exact union_subset base before
    have hstrict := boost s ⟨hs.1, hs.2.le.trans ht.2⟩
      (lt_trans (EReal.coe_lt_coe hs.2) hl) ok
    have hm : Icc 0 t ∈ 𝓝[>] s :=
      mem_of_superset (Icc_mem_nhdsGT hs.2) (Icc_subset_Icc s0 le_rfl)
    apply nhdsWithin_le_of_mem hm
    filter_upwards [modulus cfg ht.1 hl s ⟨s0, hs.2.le⟩ ε margin] with q hq
    exact fun x => (norm_le_norm_sub_add _ (v s x)).trans
      ((add_le_add (by simpa [dist_eq_norm] using (hq x).le) le_rfl).trans (hstrict x))
  have hl := cfg.reg.extend b C (ha.trans hab) fun t ht hl x => (pre t ht hl x).trans (cap x)
  exact ⟨hl, fun t ht => pre t ht (lt_of_le_of_lt (EReal.coe_le_coe ht.2) hl)⟩

omit cfg in
/-- Draw on the reserve; far regime. -/
lemma release {r s t d : ℝ} (hr : 0 < r) (h : s ≤ t) (hd : t ≤ d)
    (far : √(p.J * (d - s)) ≤ r) :
    p.J * (t - s) / r ^ 3 + price p r √(p.J * (d - s)) ≤ price p r √(p.J * (d - t)) := by
  let a := √(p.J * (d - s))
  let b := √(p.J * (d - t))
  have jp := zero_le_one.trans p.one_le_J
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha : a ≤ r := far
  have le : b ≤ a :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) jp)
  have gap : p.J * (t - s) = (a - b) * (a + b) := by
    rw [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]
    unfold a b
    rw [Real.sq_sqrt (mul_nonneg jp (sub_nonneg.mpr (h.trans hd))),
      Real.sq_sqrt (mul_nonneg jp (sub_nonneg.mpr hd))]
    ring
  change _ + price p r a ≤ price p r b
  rw [price, price, min_eq_right ha, min_eq_right (le.trans ha), ← le_sub_iff_add_le,
    div_sub_div _ _ (by pay [hr, hb]) (by pay [hr, hb, le]),
    show p.Q * (r + a) - (r + b) * p.Q = p.Q * (a - b) by ring, gap]
  pay [hr, hb, le, ha, sub_nonneg.mpr le]

omit cfg in
/-- Near the center re-charge from the footprint. -/
lemma recharge (st : State L life v e T) (fp : p.Footprint (e.rescale v T))
    (x) (near : p.weightRadius e x < √(p.J * (deadline e - e.timeLab T))) :
    JetBoundAt 1 1 (p.weightRadius e x) (v (e.timeLab T)) x (p.Q / 4 / p.weightRadius e x) := by
  have gap : deadline e - e.timeLab T ≤ 4 * e.f.l ^ 2 := by
    rw [deadline, Epoch.timeLab, Epoch.timeLab, add_sub_add_left_eq_sub]
    exact sub_le_self _ (mul_nonneg st.elapsed.1 (sq_nonneg _))
  have lt : p.weightRadius e x < e.f.l * p.A :=
    near.trans_le ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left gap
      (zero_le_one.trans p.one_le_J))).trans (by pay [p.active]))
  have eq : p.weightRadius e x = min p.R (e.f.l * p.hill (e.f.symm.space x)) := by
    rw [← Param.weight_space, Frame.space_space_symm]
  have hy : p.hill (e.f.symm.space x) ≤ p.A := by
    rw [eq, min_lt_iff] at lt
    exact ((mul_lt_mul_iff_right₀ e.f.pos).mp (lt.resolve_left
      (not_lt_of_ge (by pay [p.giant, st.geom.len])))).le
  have le : p.weightRadius e x ≤ e.f.l * p.hill (e.f.symm.space x) :=
    eq.trans_le (min_le_right ..)
  rw [← Frame.pull_symm_pull e.f (v (e.timeLab T))]
  refine (e.f.symm.jet_pull ((fp _ hy).shrink ?_)).weaken ?_
  all_goals rw [Frame.l_symm]; pay [le]

lemma recharge_copy (st : State L life v e T) (fp : p.Footprint (e.rescale v T))
    (x) (near : L.weight e x < √(p.J * (deadline e - e.timeLab T))) :
    JetBoundAt 1 1 (L.weight e x) (v (e.timeLab T)) x (p.Q / 4 / L.weight e x) :=
  (cfg.periodic _ st.now_nonneg st.live).jet ((p.weightRadius e).index L.periods x)
    (recharge st fp _ near)

lemma step (st : State L life v e T)
    {T' : ℝ} (h : T ≤ T') (ht' : T' ≤ 2) (hgap : T' - T ≤ 1 / p.J)
    (fp : T < T' → p.Footprint (e.rescale v T)) :
    State L life v e T' := by
  rcases h.eq_or_lt with rfl|strict
  · exact st
  have now := st.now_nonneg
  have paid (t) (ht : t ∈ Icc (e.timeLab T) (e.timeLab T')) (hl : (t : EReal) < life)
      (hs : ∀ s ∈ Icc 0 t, ∀ x, ‖v s x‖ ≤ p.P / L.weight e x) :
      Paid L v e t := by
    intro x
    have h0 := now.trans ht.1
    have change := ((envelope cfg st.geom h0 hl hs).time ⟨now, ht.1⟩
      (right_mem_Icc.mpr h0) x).order (Nat.le_sub_of_add_le p.k_lb)
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at change
    rw [← sub_add_cancel (v t) (v (e.timeLab T))]
    rcases le_or_gt √(p.J * (deadline e - e.timeLab T)) (L.weight e x) with far|near
    · have hd : t ≤ deadline e := ht.2.trans (e.timeLab_mono (ht'.trans (by norm_num)))
      exact (change.add (st.paid _ (right_mem_Icc.mpr now) x)).weaken
        (release ((L.weight e).pos x) ht.1 hd far)
    · have gap : t - e.timeLab T ≤ 1 / p.J * e.f.l ^ 2 := by
        apply (sub_le_sub_right ht.2 _).trans
        rw [Epoch.timeLab, Epoch.timeLab, add_sub_add_left_eq_sub, ← sub_mul]
        exact mul_le_mul_of_nonneg_right hgap (sq_nonneg _)
      exact (change.add (recharge_copy cfg st (fp strict) x near)).weaken
        (by unfold price; pay [gap, st.geom.repeated_len L x, sub_nonneg.mpr ht.1])
  have margin : 0 < 1 / p.R := by pay []
  obtain ⟨live, speed⟩ := sustain cfg now (e.timeLab_mono h) st.speed
    (C := p.P / e.f.l) (fun x => by pay [st.geom.repeated_len L x]) margin
    (fun t ht hl hs x => by
      have cap : L.weight e x ≤ p.R := (L.weight e).le_cap x
      pay [cap, ((paid t ht hl hs).sharp x).norm_le, p.coarse])
  refine ⟨st.geom, ⟨st.elapsed.1.trans h, ht'⟩, live, fun t ht => ?_⟩
  rcases le_total t (e.timeLab T) with early|late
  · exact st.paid t ⟨ht.1, early⟩
  · exact paid t ⟨late, ht.2⟩ (lt_of_le_of_lt (EReal.coe_le_coe ht.2) live)
      (fun s hs => speed s ⟨hs.1, hs.2.trans ht.2⟩)

/-! ## Current trace and recovery after passing the curl test -/

omit cfg in
/-- Cost of the drift in vorticity at scale L. -/
lemma defect {ν L A B : ℝ} {u w : R3 → R3} (hL : 0 < L)
    (hu : JetBoundOn 2 1 L u univ A) (hw : JetBoundOn 2 1 L w univ B) (x : R3) :
    ‖drivenCurlRhs ν u w x - curlRhs ν u x‖ ≤ 256 * (A + B) * B / L ^ 2 := by
  have du y := (hu y (mem_univ y)).smooth.differentiableAt (by decide)
  have dw y := (hw y (mem_univ y)).smooth.differentiableAt (by decide)
  have hc : curl (u + w) = curl u + curl w := funext fun y => curl_op.add (du y) (dw y)
  rw [drivenCurlRhs, curlRhs, add_sub_assoc, add_sub_assoc _ (advect (curl u) _ _),
    add_sub_add_left_eq_sub]
  change ‖lieBracket (curl (u + w)) (u + w) x - lieBracket (curl u) u x‖ ≤ _
  have hu := hu x (mem_univ x)
  have hw := hw x (mem_univ x)
  have cu := hu.curl hL
  have cw := hw.curl hL
  rw [hc, lieBracket_op.add_left_pi (cu.smooth.differentiableAt (by decide))
        (cw.smooth.differentiableAt (by decide)),
    lieBracket_op.add_right_pi _ (du x) (dw x), add_assoc, add_sub_cancel_left]
  refine ((cu.lieBracket (hw.order (by decide)) hL).add
    (cw.lieBracket ((hu.add hw).order (by decide)) hL)).norm_le.trans ?_
  norm_num [pdCost]
  pay [hu.nonneg, hw.nonneg, hL]

lemma trace_output (st : State L life v e T) : p.LocalTrace err v e T := by
  let g := st.geom
  have hreg := cfg.reg.reg _ st.now_nonneg st.live
  have he := envelope cfg g st.now_nonneg st.live st.speed
  have hk : 2 ≤ p.k := (Nat.le_succ _).trans p.k_lb
  have mem {t} (ht : t ∈ Icc 0 T) : e.timeLab t ∈ Icc 0 (e.timeLab T) :=
    Icc_subset_Icc g.nonneg le_rfl (e.timeLab_mem ht)
  refine ⟨cfg.nonneg, g.nonneg, g.len, he.curl_continuousOn p.k_lb, ?_, ?_,
    fun ht => hreg.smooth _ (mem ht), ?_, ?_⟩
  · intro t ht x hx
    have le := L.core_fits g.len hx
    exact (e.f.jet_pull ((he.jet _ (mem ht) _).shrink le)).weaken (by pay [le])
  · intro s t hs ht x hx
    have le := L.core_fits g.len hx
    rw [Epoch.rescale, Epoch.rescale, ← Frame.pull_sub]
    refine (e.f.jet_pull ((he.time (mem hs) (mem ht) _).shrink le)).weaken ?_
    rw [Epoch.timeLab, Epoch.timeLab, add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
      abs_of_nonneg (sq_nonneg e.f.l)]
    pay [le, abs_nonneg (t - s)]
  · intro t ht x
    rw [Epoch.rescale, Frame.divg_pull _ ((hreg.smooth _ (mem ht)).differentiable (by decide)),
      hreg.sol _ (mem ht), mul_zero]
  intro t ht x
  have hpos := g.nonneg.trans_lt ht.1
  have hm : t ∈ Icc 0 (e.timeLab T) := ⟨hpos.le, ht.2⟩
  refine ⟨_, hreg.pde t ⟨hpos, ht.2⟩ x, ?_⟩
  have hv : JetBoundOn 2 1 e.f.l (v t) univ (p.J / e.f.l) := by
    intro y _
    have h := he.jet t hm y
    exact ((h.order hk).shrink (g.repeated_len L y)).weaken
      (div_le_div_of_nonneg_left (zero_le_one.trans p.one_le_J) e.f.pos (g.repeated_len L y))
  have hw : JetBoundOn 2 1 e.f.l (drift t) univ (width p err) :=
    fun y hy => ((hreg.small t hm y hy).order hk).shrink g.len
  apply (mul_le_mul_of_nonneg_right (defect e.f.pos hv hw x) (pow_nonneg e.f.pos.le _)).trans
  unfold width
  pay [cfg.nonneg, g.len, one_le_pow₀ (n := p.k) p.one_le_R]

lemma restore {w : R3 → R3} (hw : p.Model w)
    (tr : p.LocalTrace err v e T) (ht : 0 ≤ T) (hc : p.CurlClose (e.rescale v T) w) :
    p.Close (e.rescale v T) w := by
  let u := e.rescale v T
  have hm := right_mem_Icc.mpr ht
  have hu : ContDiff ℝ 1 u := (tr.smooth hm).of_le (by simp)
  obtain ⟨C, hC, hcost, hest⟩ := cfg.recovery
  have sw : ContDiff ℝ 1 w := contDiff_iff_contDiffAt.mpr fun x =>
    (hw.jet x).smooth.of_le (by decide)
  have sep : 2 * p.A ^ 2 ≤ √p.R / 8 := by
    pay [p.small, p.delta_le, p.delta_pos]
  have jet x (hx : d x ≤ √p.R) :
      JetBoundAt 3 1 (d x) (u - w) x (p.J ^ 2 / d x) := by
    have le : d x ≤ p.core x := by rw [p.core_eq]; exact le_min (by pay [hx]) (p.d_le x)
    exact (((tr.jet hm (le.trans (p.core.le_cap _)) (d_pos x) le).order p.k_lb).sub
      (hw.jet x)).weaken (by pay [])
  have du (x) : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
  have dw (x) : DifferentiableAt ℝ w x := sw.differentiable (by simp) x
  have value x (hx : d x ≤ 2 * p.A ^ 2) :
      ‖(u - w) x‖ ≤ p.δ ^ 3 / p.J ^ 12 / d x := by
    refine (hest (by pay []) p.curl_pos.le (sq_nonneg _)
      (hu.sub sw) ?_ (fun y hy => (jet y hy).norm_le) ?_ x (hx.trans sep)).trans ?_
    · intro y
      rw [coordDivergence_op.sub (du y) (dw y), tr.sol hm, hw.sol y, sub_self]
    · intro y hy
      rw [curl_op.sub (du y) (dw y)]
      exact hc y hy
    · pay [hx, hC, hcost, p.small, p.delta_pos]
  intro x hx
  exact (radial_interp (sq_nonneg _) (fun y hy => jet y (by pay [hx, hy, sep]))
    (by pay [p.delta_pos]) (fun y hy => value y (by pay [hx, hy]))).weaken
      (by pay [p.delta_pos])

theorem localInvariant : LocalInvariant p err life v (State L life v) where
  base := base cfg
  trace st := trace_output cfg st
  reached st := st.live
  restore st _ hw := restore cfg hw (trace_output cfg st) st.elapsed.1
  step st := step cfg st
  shift st := nested st

omit cfg in
theorem invariant (cfg : Setup (Cover.whole p) err life v drift) :
    Invariant p err life v (State (Cover.whole p) life v) where
  base := base cfg
  trace st := by
    have tr := trace_output cfg st
    have h := envelope cfg st.geom st.now_nonneg st.live st.speed
    refine ⟨tr.ε_nonneg, tr.nonneg, tr.len, ⟨?_, ?_⟩, ?_, tr.lab_smooth, tr.sol, tr.vort⟩
    · exact fun t ht x => by simpa only [Cover.whole_weight] using h.jet t ht x
    · intro s t hs ht x
      simpa only [Cover.whole_weight] using h.time hs ht x
    · intro t ht x
      simpa only [Cover.whole_weight] using (st.paid t ht).sharp x
  reached := (localInvariant cfg).reached
  restore := (localInvariant cfg).restore
  step := (localInvariant cfg).step
  shift := (localInvariant cfg).shift

omit cfg in
theorem setup_exists :
    ∃ N : ℕ → ℕ, ∀ (p : Param) (L : Cover p), p.P ^ N p.k ≤ p.J → ∀ ε : ℝ, 0 ≤ ε →
      ∀ life v w, DriftRegular p.ν p.k (width p ε) life v w →
        (∀ t : ℝ, 0 ≤ t → t < life → L.Periodic (v t)) → L.Start (v 0) →
        Setup L ε life v w := by
  obtain ⟨C, hC, hc⟩ := curl_estimate
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 10 by norm_num)
  let j (k : ℕ) := Classical.epsilon (WeightedInterior k)
  refine ⟨fun k => max m (j k), ?_⟩
  intro p L hp ε hε life v w reg periodic start
  have he : WeightedInterior p.k (j p.k) := Classical.epsilon_spec
    (weighted_interior_estimate _ (le_trans (by decide) p.k_lb))
  refine ⟨hε, reg, periodic, start, ⟨_, he, ?_⟩, C, hC, ?_, hc⟩
  · exact (pow_le_pow_right₀ p.one_le_P (le_max_right ..)).trans hp
  · exact (hm.le.trans (pow_le_pow_left₀ (by norm_num) p.P_lb _)).trans
      ((pow_le_pow_right₀ p.one_le_P (le_max_left ..)).trans hp)

end Game

/-- Invariant for restoration of the physical envelope: game strategy through
arbitrarily many steps and shifts. See `Invariant` (`../PhysicalRecoveryDefinition.lean`). -/
public theorem game :
    ∃ N : ℕ → ℕ, ∀ p : Param, p.P ^ N p.k ≤ p.J → ∀ ε : ℝ, 0 ≤ ε →
      ∃ σ, 0 ≤ σ ∧ (0 < ε → 0 < σ) ∧
        ∀ life v w, DriftRegular p.ν p.k σ life v w → p.Start (v 0) →
          ∃ I, Invariant p ε life v I := by
  obtain ⟨N, h⟩ := Game.setup_exists
  refine ⟨N, fun p hp ε hε => ?_⟩
  have cost := Game.width_cost p hε
  exact ⟨_, cost.1, cost.2, fun life v w hv start =>
    ⟨_, Game.invariant (h p (.whole p) hp ε hε life v w hv
      (fun _ _ _ => Cover.whole_periodic _) (Cover.start_whole start))⟩⟩

/-- On a separated periodic cover the same strategy supplies all local
measurements needed to run the controller through every epoch. -/
public theorem periodic_game :
    ∃ N : ℕ → ℕ, ∀ p : Param, p.P ^ N p.k ≤ p.J → ∀ ε : ℝ, 0 ≤ ε →
      ∃ σ, 0 ≤ σ ∧ (0 < ε → 0 < σ) ∧
        ∀ (L : Cover p) life v w, DriftRegular p.ν p.k σ life v w →
          (∀ t : ℝ, 0 ≤ t → t < life → L.Periodic (v t)) → L.Start (v 0) →
          ∃ I, LocalInvariant p ε life v I := by
  obtain ⟨N, h⟩ := Game.setup_exists
  refine ⟨N, fun p hp ε hε => ?_⟩
  have cost := Game.width_cost p hε
  exact ⟨_, cost.1, cost.2, fun L life v w hv periodic start =>
    ⟨_, Game.localInvariant (h p L hp ε hε life v w hv periodic start)⟩⟩

end StableCascade.PhysicalRecovery

end

end OAI.MathematicalPhysics.NavierStokes
