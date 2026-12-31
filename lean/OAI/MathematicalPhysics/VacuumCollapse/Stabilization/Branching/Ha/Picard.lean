module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Lag
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Instant
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Picard

open scoped Names

open_stabilization_methods

/-!
## The linear chamber IVP

The wave IVP proper (including chamber locality and Sobolev prices)
comes from the microlocal linear theory. Here we incorporate delay.
On aligned time intervals the Picard scheme in the delay term is *finite*:
a new iterate improves agreement up to the midpoint of the next cell.
Thus there are no contraction conditions or extra losses for this step.
Cost remains polynomial for fixed cell count.

Implements `RunAPI` and `DelayAPI`. See Ha (feedback, wave stability),
Hg (restoration).
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {l : Machine I} {c : Shop} {T : Set ℝ}
  {a z r s ℓ δ A B C L P : ℝ} {n : ℕ} {f u v : Ground (I → ℝ)} {x : Phase (I → ℝ)}

/-! ### Lag prefixes -/

def stop (a z ℓ : ℝ) (n : ℕ) : ℝ :=
  min z (a + (n - (1/2 : ℝ))*ℓ)

def prefixSet (a z ℓ : ℝ) (n : ℕ) : Set ℝ :=
  Icc a (stop a z ℓ n)

theorem shrink : prefixSet a z ℓ n ⊆ Icc a z := Icc_subset_Icc_right (min_le_left ..)

theorem pref_zero (h : 0 < ℓ) : prefixSet a z ℓ 0 = ∅ := by
  refine Icc_eq_empty_of_lt ((min_le_right ..).trans_lt ?_)
  push_cast
  linarith only [h]

theorem stop_succ (h : 0 < ℓ) (haz : a < z) : a < stop a z ℓ (n+1) :=
  lt_min haz (lt_add_of_pos_right _ (mul_pos
    (by push_cast; linarith only [show (0:ℝ) ≤ n by positivity]) h))

theorem pref_all (h : 0 < ℓ) (hd : z - a ≤ n * ℓ) :
    prefixSet a z ℓ (n+1) = Icc a z := by
  rw [prefixSet, stop, min_eq_left]
  push_cast; linarith only [h, hd]

theorem heard_by {t : ℝ} (hl : 0 < ℓ) (ha : ∃ k : ℤ, a = k * ℓ)
    (ht : t ∈ prefixSet a z ℓ (n+1)) (hh : Lag.Hot ℓ t) :
    first ℓ (slabNo ℓ t) ⊆ prefixSet a z ℓ n := by
  obtain ⟨k, rfl⟩ := ha
  intro s hs
  have h := Listens.Icc hl k z t (shrink ht) hh hs
  have ht' := ht.2.trans (min_le_right ..)
  have he : slabNo ℓ t < k + n := by
    unfold Lag.Hot at hh
    rw [← Int.cast_lt (R := ℝ), ← mul_lt_mul_iff_of_pos_right hl]
    push_cast at ht' ⊢
    linarith only [ht', hh]
  have hb : ((slabNo ℓ t : ℝ) + 1) * ℓ ≤ (k + (n : ℝ)) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) hl.le
  exact ⟨h.1, le_min h.2 (hs.2.trans (by linarith only [hb]))⟩

structure Frame (l : Machine I) (c : Shop) (r a z ℓ : ℝ) : Prop where
  ready : l.Ready c r (Icc a z)
  order : a < z
  aligned : l.Aligned a
  pos : 0 < ℓ
  lag : l.delay.count ≠ 0 → ℓ = l.delay.span

theorem Frame.delay (h : Frame l c r a z ℓ) : l.delay.Runs c (Icc a z) :=
  h.ready.delay_runs (Delay.window_Icc h.aligned)

/-- Equality of the delayed actuations one prefix farther if the sensor
observables agree on the prefix. -/
theorem Frame.act_obs (h : Frame l c r a z ℓ)
    (hu : u.Class 1 (Icc a z)) (hv : v.Class 1 (Icc a z))
    (he : ∀ i < l.delay.count, ∀ t ∈ prefixSet a z ℓ n, ∀ y ∈ cube,
      Delay.dot (l.delay.sensor i t y) (u.j1 t y) = Delay.dot (l.delay.sensor i t y) (v.j1 t y)) :
    EqOn (l.delay.actL u) (l.delay.actL v) (prefixSet a z ℓ (n+1)) := by
  intro t ht
  rw [Lag.act h.delay hu (shrink ht), Lag.act h.delay hv (shrink ht),
    Lag.act_apply, Lag.act_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hh : Lag.Hot l.delay.span t
  · have hn := Lag.count_ne hi
    obtain rfl := h.lag hn
    exact congrArg (· • l.delay.sender i t) (sample_congr fun _ hs =>
      he i hi _ (heard_by h.pos (h.aligned hn) ht hh hs))
  · rw [(Lag.cold_runs h.delay hi hh).self_of_nhds, smul_zero, smul_zero]

theorem Frame.act (h : Frame l c r a z ℓ)
    (hu : u.Class 1 (Icc a z)) (hv : v.Class 1 (Icc a z))
    (he : EqOn u.j1 v.j1 (prefixSet a z ℓ n)) :
    EqOn (l.delay.actL u) (l.delay.actL v) (prefixSet a z ℓ (n+1)) :=
  h.act_obs hu hv (by intros i hi t ht y hy; rw [he ht])

/-! ### Picard iterates with arbitrary starting guesses -/

theorem sol_free :
    l.Sol c s T f u ↔ l.free.Sol c s T (f - l.delay.actL u) u := by
  have h : l.Eqn c T f u ↔ l.free.Eqn c T (f - l.delay.actL u) u := by
    rw [Machine.Eqn, Machine.op_free]
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => eq_sub_iff_add_eq.symm
  exact ⟨fun hu => ⟨hu.wave, hu.fits, hu.smooth, h.mp hu.eqn⟩,
    fun hu => ⟨hu.wave, hu.fits, hu.smooth, h.mpr hu.eqn⟩⟩

def Approx (l : Machine I) (c : Shop) (a z : ℝ) (x : Phase (I → ℝ)) (f : Ground (I → ℝ)) :
    ℕ → Ground (I → ℝ) → Prop
  | 0, u => (Wave 20 (Icc a z)).mem u
  | n+1, u =>
    ∃ v, Approx l c a z x f n v ∧
      l.free.Sol c 20 (Icc a z) (f - l.delay.actL v) u ∧ u.pair a = x

theorem approx_sol (hu : l.Sol c 20 (Icc a z) f u) (hx : u.pair a = x) (n : ℕ) :
    Approx l c a z x f n u := by
  induction n with
  | zero => exact hu.wave
  | succ n ih => exact ⟨_, ih, sol_free.mp hu, hx⟩

theorem Approx.wave (hu : Approx l c a z x f n u) : (Wave 20 (Icc a z)).mem u := by
  cases n with
  | zero => exact hu
  | succ n => obtain ⟨_, _, hu, _⟩ := hu; exact hu.wave

theorem Approx.smooth (hu : Approx l c a z x f n u) : u.Class 1 (Icc a z) := by
  obtain ⟨_, h⟩ := hu.wave
  exact h.smooth

theorem Approx.prev (hu : Approx l c a z x f (n+1) u) : Approx l c a z x f n u := by
  induction n generalizing u with
  | zero => exact hu.wave
  | succ n ih =>
    obtain ⟨v, hv, hu⟩ := hu
    exact ⟨v, ih hv, hu⟩

section

variable [WavePhysicalAPI]

theorem runs_free (h : l.Ready c r (Icc a z)) (haz : a < z) :
    l.free.Runs c a z := by
  obtain ⟨_, hr⟩ := h
  exact WavePhysicalAPI.noDelay_runs hr.free Machine.free_noDelay haz

/-- Agreement improves each Picard step. -/
theorem Frame.agree (h : Frame l c r a z ℓ)
    (hu : Approx l c a z x f n u) (hv : Approx l c a z x f n v) :
    EqOn u.j1 v.j1 (prefixSet a z ℓ n) := by
  induction n generalizing u v with
  | zero => rw [pref_zero h.pos]; exact eqOn_empty _ _
  | succ n ih =>
    obtain ⟨y, hy, hu, hu0⟩ := hu
    obtain ⟨w, hw, hv, hv0⟩ := hv
    have he := h.act hy.smooth hw.smooth (ih hy hw)
    have ha := stop_succ (n := n) h.pos h.order
    have hu' := hu.mono (shrink (ℓ := ℓ) (n := n + 1))
    have hv' := hv.mono (shrink (ℓ := ℓ) (n := n + 1))
    exact hu'.class_one.j1_congr hv'.class_one (Span.Icc ha)
      ((runs_free (h.ready.mono shrink) ha).unique hu'
        (hv'.congr_force (by intro t ht _ _; simp only [Pi.sub_apply, he ht]))
        (hu0.trans hv0.symm))

theorem Frame.finish (h : Frame l c r a z ℓ)
    (hu : Approx l c a z x f (n+1) u) (hd : z - a ≤ n * ℓ) :
    l.Sol c 20 (Icc a z) f u ∧ u.pair a = x := by
  have hu' := hu.prev
  obtain ⟨v, hv, hu, hx⟩ := hu
  have he := h.act hu'.smooth hv.smooth (h.agree hu' hv)
  rw [pref_all h.pos hd] at he
  exact ⟨sol_free.mpr (hu.congr_force (by intro t ht _ _; simp only [Pi.sub_apply, he ht])), hx⟩

theorem Frame.agree_full (h : Frame l c r a z ℓ)
    (hu : Approx l c a z x f (n+1) u) (hv : Approx l c a z x f (n+1) v)
    (hd : z - a ≤ n * ℓ) : EqOn u v (Icc a z) := by
  rw [← pref_all h.pos hd]
  exact fun _ ht => funext fun y => congrArg Prod.fst (congrFun (h.agree hu hv ht) y)

end

theorem count (hδ : 0 < δ) (L : ℝ) : ∃ n : ℕ, L ≤ n * δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (L/δ)
  exact ⟨n, (div_le_iff₀ hδ).mp hn.le⟩

theorem frame (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hδ : 0 < δ) (hp : l.delay.count ≠ 0 → δ ≤ l.delay.span) :
    ∃ ℓ, δ ≤ ℓ ∧ Frame l c r a z ℓ := by
  by_cases hn : l.delay.count ≠ 0
  · exact ⟨_, hp hn, h, haz, ha, hδ.trans_le (hp hn), fun _ => rfl⟩
  · exact ⟨_, le_rfl, h, haz, ha, hδ, fun h' => (hn h').elim⟩

theorem framed (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a) :
    ∃ (ℓ : ℝ) (n : ℕ), Frame l c r a z ℓ ∧ z - a ≤ n * ℓ := by
  obtain ⟨_, h'⟩ := h
  obtain ⟨_, hδ, hp⟩ := h'.delay.span_lb
  obtain ⟨_, _, hℓ⟩ := frame h'.ready haz ha hδ hp
  obtain ⟨_, hn⟩ := count hℓ.pos (z-a)
  exact ⟨_, _, hℓ, hn⟩

section
variable [RegAPI]

theorem Frame.delay_mem (h : Frame l c r a z ℓ)
    (hu : (Wave 20 (Icc a z)).mem u) :
    (c.force 20 (Icc a z)).mem (l.delay.actL u) := by
  obtain ⟨_, hr⟩ := h.ready
  obtain ⟨_, hu⟩ := hu
  exact ⟨_, Lag.force h.delay Delay.lengths_span
    (hr.delay.cost.of_le (le_trans (by norm_num [Machine.threshold]) hr.reg))
    (Wave_of_le hu (by norm_num))⟩

variable [WavePhysicalAPI]

theorem Frame.approx (h : Frame l c r a z ℓ)
    (hx : (c.state 20 a).mem x) (hf : (c.force 20 (Icc a z)).mem f) (n : ℕ) :
    ∃ u, Approx l c a z x f n u := by
  induction n with
  | zero => exact ⟨0, Wave_valid.zero_mem⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨u, hu⟩ := (runs_free h.ready h.order).ex hx
      (Shop.force_valid.sub_mem hf (h.delay_mem hv.wave))
    exact ⟨u, v, hv, hu⟩

theorem runs (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a) :
    l.Runs c a z := by
  obtain ⟨_, n, hf, hd⟩ := framed h haz ha
  constructor
  · intro x f hx hforce
    obtain ⟨_, hu⟩ := hf.approx hx hforce (n+1)
    exact ⟨_, hf.finish hu hd⟩
  · intro f u v hu hv he
    exact hf.agree_full (approx_sol hu he _) (approx_sol hv rfl _) hd

end

/-! ### Price -/

/-- `P` free price, `F` delay force rate, `L` slab length bound. -/
def rate (P F L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => P * (1 + L * (F * rate P F L n))

def forceRate (I : Type) [Fintype I] (L B : ℝ) : ℝ :=
  Lag.fee I * L * B^3

-- One step: if free price P, delayed actuation cost F times the Wave
-- bound, then the next Picard iterate costs as in `rate`. Here `g`
-- stands for the delayed actuation.

theorem price_step {d : ℝ → ℝ} {F R : ℝ} {g : Ground (I → ℝ)}
    (haz : a ≤ z) (hl : z - a ≤ L) (hp : l.free.Estimate c s a z P)
    (hu : l.free.Sol c 20 (Icc a z) (f-g) u)
    (hx : Phase.gauge s (u.pair a) A)
    (hm : (c.force (max s 20) (Icc a z)).mem (f-g))
    (hd : ContinuousOn d (Icc a z))
    (hf : ∀ t ∈ Icc a z, TorBall (sob (s-1)) (f t) (d t))
    (hg : c.force s (Icc a z) g (F * (R * (A + ∫ t in a..z, d t)))) :
    Wave s (Icc a z) u ((P * (1 + L * (F * R))) * (A + ∫ t in a..z, d t)) := by
  let D := F * (R * (A + ∫ t in a..z, d t))
  refine Wave_valid.mono (hp hu hx hm (d := fun t => d t + D) (hd.add continuousOn_const)
    (fun t ht => (hf t ht).sub ((WS_zero_iff.mp hg.ws).2 t ht))) ?_
  rw [intervalIntegral.integral_add (hd.intervalIntegrable_of_Icc haz) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, ← add_assoc]
  calc
    _ ≤ P * ((A + ∫ t in a..z, d t) + L * D) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl
        (Shop.force_valid.nonneg hg))) hp.nonneg
    _ = _ := by dsimp [D]; ring

section
variable [WavePhysicalAPI] [RegAPI]

theorem Frame.approx_estimate (h : Frame l c r a z ℓ)
    (hs : 1 ≤ s) (hl : z - a ≤ L)
    (hb : l.delay.Cost (s-1) (Icc a z) B)
    (hp : l.free.Estimate c s a z P)
    (hx : (c.state 20 a).mem x) (hx' : Phase.gauge s x A)
    (hm : (c.force (max s 20) (Icc a z)).mem f)
    {d : ℝ → ℝ} (hd : ContinuousOn d (Icc a z))
    (hf : ∀ t ∈ Icc a z, TorBall (sob (s-1)) (f t) (d t))
    (n : ℕ) :
    ∃ u, Approx l c a z x f n u ∧
      Wave s (Icc a z) u (rate P (forceRate I L B) L n * (A + ∫ t in a..z, d t)) := by
  induction n with
  | zero => rw [rate, zero_mul]; exact ⟨0, Wave_valid.zero_mem, Wave_valid.zero⟩
  | succ n ih =>
    obtain ⟨v, hv, hw⟩ := ih
    have hlen : l.delay.Lengths (Icc a z) L :=
      ⟨(sub_nonneg.mpr h.order.le).trans hl, fun hn n hi =>
        ((Delay.lengths_Icc h.order.le).2 hn n hi).trans hl⟩
    have hg := Lag.force h.delay hlen hb (Wave_of_le hw hs)
    have hf' : (c.force (max s 20) (Icc a z)).mem (f - l.delay.actL v) := by
      refine Shop.force_valid.sub_mem hm ?_
      rcases le_total s 20 with hle | hle
      · rw [max_eq_right hle]; exact h.delay_mem hv.wave
      · rw [max_eq_left hle]; exact ⟨_, hg⟩
    obtain ⟨u, hu, he⟩ := (runs_free h.ready h.order).ex hx
      (Shop.force_mem_of_le hf' (le_max_right ..))
    exact ⟨u, ⟨_, hv, hu, he⟩, price_step h.order.le hl hp hu (he ▸ hx') hf' hd hf hg⟩

theorem estimate (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hs : 1 ≤ s) (hδ : 0 < δ)
    (hl : z - a ≤ L) (hspan : l.delay.count ≠ 0 → δ ≤ l.delay.span) (hn : L ≤ n * δ)
    (hb : l.delay.Cost (s-1) (Icc a z) B)
    (hp : l.free.Estimate c s a z P) :
    l.Estimate c s a z (rate P (forceRate I L B) L (n+1)) := by
  obtain ⟨ℓ, hℓ, h⟩ := frame h haz ha hδ hspan
  have hcount := (hl.trans hn).trans (mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _))
  intro f u A d hu hx hm hd hf
  obtain ⟨v, hv, hw⟩ := h.approx_estimate hs hl hb hp (hu.pair_mem (left_mem_Icc.mpr haz.le)) hx
    hm hd hf (n+1)
  exact Wave_congr hw (Span.Icc haz) hu.class_one
    (h.agree_full hv (approx_sol hu rfl _) hcount)

end

theorem cost (hr : l.Regular c r T C) (hs : l.Reaches r s) :
    l.delay.Cost (s-1) T C := by
  rcases hs with hs | hs
  · exact hr.delay.cost.of_le (sub_le_iff_le_add.mpr hs)
  · exact (Delay.regular_of_count_zero (c := c) hs.2 hr.nonneg).cost

public theorem makeRun [WavePhysicalAPI] [WaveGenAPI] [WaveWPAPI] [RegAPI] : RunAPI where
  runs := runs
  price I _ st w d r s C L δ hs hδ := by
    by_cases hw : w.Good ∧ DampOK d ∧ w.Allows r s
    · obtain ⟨D, _, hD⟩ := WavePhysicalAPI.noDelay_estimate I st s hs
      obtain ⟨P, _, hP⟩ := wave_wpOn_uniform I hw.1 hw.2.1 (.inl hw.2.2) C L
      obtain ⟨n, hn⟩ := count hδ L
      refine ⟨rate (D*P) (forceRate I L C) L (n+1), ?_⟩
      rintro l c a z hr haz ha he hl hspan hst rfl rfl
      exact estimate hr.ready haz ha hs hδ hl hspan hn (cost hr he)
        (hD hr.free Machine.free_noDelay haz hst he.free
          ((hP hl hr.k (machine_waveReg hr)).wp haz.le Subset.rfl))
    · refine ⟨0, ?_⟩
      rintro l c a z hr haz ha he hl hspan hst rfl rfl
      exact (hw ⟨hr.choice, hr.damp, machine_allows hr hs he⟩).elim
  op_eq := Lag.op_eq
  op_congr := Lag.op_congr
  advance_reg := Lag.advance_reg
  advance_op := Lag.advance_op

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Picard.makeRun

/-! ### Price transfer even when only holding a bid for the free equation -/

theorem rate_bound {b : Budget} {X Y : Hy ℝ} (hx : X ≲[b] 1) (hy : Y ≲[b] 1)
    (L : ℝ) (n : ℕ) : rate X Y L n ≲[b] 1 := by
  induction n with
  | zero => exact .const 0
  | succ n ih => exact hx.mul_left ((Budget.Bound.const 1).add
      ((Budget.Bound.const L).mul_left (hy.mul_left ih)))

theorem bid [WavePhysicalAPI] [RegAPI] {b : Budget} {l : Hy (Machine I)} {c : Hy Shop}
    {s : ℝ} {a z : Hy ℝ}
    (hs : 1 ≤ s) (haz : Ev (a < z)) (ha : Ev (l.Aligned a))
    (hl : z - a ≲ 1)
    (hp : ∃ δ : ℝ, 0 < δ ∧ Ev (l.delay.count ≠ 0 → δ ≤ l.delay.span))
    (hr : Ev (l.Can c s (Icc a z)))
    (hd : Delay.Cheap b l.delay (s - 1) (Icc a z))
    (hf : Machine.Bid b l.free c s a z) :
    Machine.Bid b l c s a z := by
  obtain ⟨L, _, hl⟩ := hl
  obtain ⟨_, hδ, hp⟩ := hp
  obtain ⟨n, hn⟩ := count hδ L
  obtain ⟨B, hb, hd⟩ := hd.cost
  obtain ⟨P, hP, hf⟩ := hf
  have hfee : forceRate I L B ≲[b] 1 :=
    (Budget.Bound.const _).mul_left (by simpa only [one_pow] using hb.pow 3)
  refine ⟨_, rate_bound hP hfee L (n+1), ?_⟩
  filter_upwards [haz, ha, hl, hp, hr, hd, hf] with _ haz ha hl hp hr hd hf
  exact estimate hr.erase.ready haz ha hs hδ
    ((le_abs_self _).trans (by simpa using hl)) hp hn hd hf

/-! ### Vanishing on the chamber for a field not necessarily canonical

First use torus locality for the instantaneous equation. If the sensors
only use the chamber, then induct by lag prefixes.
-/

theorem jet_congr (hu : u.Class 1 T) (hv : v.Class 1 T)
    {t : ℝ} (ht : t ∈ T) {O : Set (V 3)} (hO : IsOpen O)
    (he : EqOn (u t) (v t) O) (he' : EqOn (u.dt t) (v.dt t) O) :
    EqOn (u.j1 t) (v.j1 t) O := by
  intro x hx
  refine Prod.ext (he hx) (funext fun i => ?_)
  rw [hu.grad ht, hv.grad ht]
  refine Fin.cases (he' hx) ?_ i
  intro j
  simp only [derivSlice, Fin.cons_succ, dx, pd]
  rw [(he.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq]

def Dark (u : Ground (I → ℝ)) (c : Shop) (t : ℝ) : Prop :=
  EqOn (u t) 0 c.out ∧ EqOn (u.dt t) 0 c.out

theorem dark_iff [PhaseAPI] (hc : c.Good)
    (hw : (Wave s T).mem u) {t : ℝ} (ht : t ∈ T) :
    Dark u c t ↔ Vanish c.out (phasePath u t) := by
  rw [phasePath, PhaseAPI.vanish (phaseCP_of_mem (Wave_pair_mem hw ht)) hc.out.torOpen]
  exact ⟨fun h _ hx => ⟨h.1 hx, h.2 hx⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩

section
variable [PhaseAPI] [WavePhysicalAPI]

theorem dark_free (h : l.Ready c r (Icc a z)) (haz : a < z)
    (hu : u.Class 2 (Icc a z)) (hw : (Wave 20 (Icc a z)).mem u)
    (hx : Dark u c a) (he : l.free.Eqn c (Icc a z) 0 u) :
    ∀ t ∈ Icc a z, Dark u c t := by
  obtain ⟨_, hr⟩ := h
  have facts := WavePhysicalAPI.bridge (l := l.lc) (machine_waveReg hr) haz hr.choice
    hr.damp hr.k hw hu (f := l.free.op u)
    (fun _ ht => (Machine.free_noDelay.op_apply hu ht).symm)
  have allow := machine_allows hr le_rfl (.inl
    (le_add_of_nonneg_left (le_trans (by norm_num [Machine.threshold]) hr.reg)))
  intro t ht
  apply (dark_iff hr.shop hw ht).mpr
  refine WavePhysicalAPI.localSol (machine_waveReg hr) haz.le hr.choice hr.damp hr.k allow
    (machine_past_out hr) facts.traj facts.force
    ((dark_iff hr.shop hw (left_mem_Icc.mpr haz.le)).mp hx) ?_ t ht
  intro t ht
  rw [forcePath, analyzeForce_eq]
  exact (PhaseAPI.vanish ⟨⟨continuous_const, TPer.zero⟩, facts.cp _ ht⟩
    hr.shop.out.torOpen).mpr fun _ hx => ⟨rfl, he _ ht hx⟩

theorem vanish (h : l.Ready c r (Icc a z)) (ha : l.Aligned a) (haz : a < z)
    (hs : ∀ i < l.delay.count, ∀ t ∈ Icc a z,
      EqOn (l.delay.sensor i t) 0 (cube \ c.out))
    {u : Ground (I → ℝ)} (hu : u.Class 2 (Icc a z)) (hw : (Wave 20 (Icc a z)).mem u)
    (h₁ : EqOn (u a) 0 c.out) (h₂ : EqOn (u.dt a) 0 c.out)
    (he : l.Eqn c (Icc a z) 0 u) :
    ∀ t ∈ Icc a z, Dark u c t := by
  obtain ⟨ℓ, n, hf, hd⟩ := framed h haz ha
  suffices h : ∀ m : ℕ, ∀ t ∈ prefixSet a z ℓ m, Dark u c t by
    simpa only [pref_all hf.pos hd] using h (n+1)
  intro m
  induction m with
  | zero => rw [pref_zero hf.pos]; exact fun _ h => h.elim
  | succ m ih =>
    have h1 := hu.of_le (by decide : 1 ≤ 2)
    have h0 : EqOn (l.delay.actL u) (l.delay.actL 0) (prefixSet a z ℓ (m+1)) := by
      apply hf.act_obs h1 Class.zero
      intro i hi t ht y hy
      by_cases ho : y ∈ c.out
      · obtain ⟨h₁, h₂⟩ := ih t ht
        rw [jet_congr h1 Class.zero (shrink ht) h.shop.out.torOpen.isOpen h₁ _ ho]
        rw [show (0 : Ground (I → ℝ)).dt t = 0 from congrArg Prod.snd (pair_zero t)]
        exact h₂
      · rw [hs i hi t (shrink ht) ⟨hy, ho⟩, Pi.zero_apply, Lag.zero_dot, Lag.zero_dot]
    rw [map_zero] at h0
    refine dark_free (h.mono shrink) (stop_succ hf.pos haz)
      (hu.mono shrink) (Wave_mem_mono hw shrink) ⟨h₁, h₂⟩ ?_
    intro t ht
    have he' := he t (shrink ht)
    rwa [Machine.op_free, LinearMap.add_apply, Pi.add_apply, h0 ht, Pi.zero_apply, add_zero] at he'

end

/-! ### Agreement transfer -/

theorem agree [ParaPhysAPI] [RegAPI] {m : Machine I}
    (hl : l.Ready c r T) (hm : m.Ready c s T)
    (ha : l.Agree m c T)
    (hu : u.Class 2 T) (hw : (Wave 20 T).mem u) :
    ∀ t ∈ T, EqOn (l.op u t) (m.op u t) c.out := by
  have hd : l.damp.op l.k u = m.damp.op m.k u := by
    rw [← ha.k]
    by_cases hk : l.k = 0
    · rw [hk, He.Damp.op_off, He.Damp.op_off]
    · rw [ha.damp hk]
  intro t ht x hx
  have hacc : l.choice.physAccel (l.lc t) (u.j2x t) x =
      l.choice.physAccel (m.lc t) (u.j2x t) x := by
    obtain ⟨_, hr⟩ := hl
    have e := Instant.accel_local (w := l.choice) (fun _ _ he =>
      ⟨(hr.stencil _ _ he).1.out, (hr.stencil _ _ he).2.out⟩)
      ((torGauge_valid _).sub_mem (Instant.lc_mem hr.ready ht) (Instant.lc_mem hm ht))
      (Instant.jet_mem hu hw ht)
      (.inl fun _ hx => sub_eq_zero.mpr (ha.lc _ ht hx)) hx
    rwa [map_sub, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at e
  simp only [Machine.op_def, LinearMap.add_apply, Pi.add_apply, Machine.now_apply _ hu ht,
    WaveChoice.op_slice, hd, ← ha.choice, ha.delay, hacc, ha.lc t ht hx]

public theorem makeDelay [WavePhysicalAPI] [PhaseAPI] [ParaPhysAPI] [RegAPI] : DelayAPI where
  bounds _ _ := Lag.bounds _
  act := Lag.act
  bid := bid
  agree := agree
  vanish := vanish

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Picard.makeDelay

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Picard
