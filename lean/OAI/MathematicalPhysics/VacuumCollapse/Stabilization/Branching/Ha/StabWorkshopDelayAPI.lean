module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Running with delay; transferring across agreement

`DelayAPI`: force estimates for delayed feedback; bid transfer from
the free machine (without delay) to a machine with delay. At low
regularity the price is controlled even by low norm estimates on the
sensors, senders and trajectories, due to the integral sampling.

Also: changing a machine by changing a coefficient representative;
instantaneous agreement and cost transfer.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

namespace Delay

/-- Sender and sensor budgets for delay estimates. -/
structure Cheap (b : Budget) (d : Hy (Delay I)) (r : ℝ) (T : Hy (Set ℝ)) :
    Prop where
  count : ↑d.count ≲[b] 1
  sensor : ∀ i : Hy ℕ, Ev (i < d.count) → d.sensor i ≲g[b, WS 0 0 T] 1
  sender : ∀ i : Hy ℕ, Ev (i < d.count) → d.sender i ≲g[b, WS r 0 T] 1

/-- Force budget. -/
structure Cost (d : Delay I) (r : ℝ) (T : Set ℝ) (B : ℝ) : Prop where
  count : d.count ≤ B
  sensor : ∀ i < d.count, WS 0 0 T (d.sensor i) B
  sender : ∀ i < d.count, WS r 0 T (d.sender i) B

/-- Difference budget. -/
structure Change (d e : Delay I) (r : ℝ) (T : Set ℝ) (δ : ℝ) : Prop where
  count : d.count = e.count
  span : d.count ≠ 0 → d.span = e.span
  nonneg : 0 ≤ δ
  sensor : ∀ i < d.count, WS 0 0 T (d.sensor i - e.sensor i) δ
  sender : ∀ i < d.count, WS r 0 T (d.sender i - e.sender i) δ

def Lengths (d : Delay I) (T : Set ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ (d.count ≠ 0 → ∀ n, first d.span n ⊆ T → d.span / 2 ≤ L)

/-- Schedulable on the indicated time set, regularly at some level. -/
def Runs (d : Delay I) (c : Shop) (T : Set ℝ) : Prop :=
  (∃ r C, d.Regular c r T C) ∧ d.Window T

structure Bounds (I : Type) [Fintype I] (K : ℝ) : Prop where
  reading {d : Delay I} {u : Ground (I → ℝ)} {n : ℤ} {i : ℕ} {A B : ℝ}
      (hl : 0 < d.span)
      (hu : Wave 1 (first d.span n) u A)
      (hv : WS 0 0 (first d.span n) (d.sensor i) B)
      (hc : ContinuousOn (d.sensor i).uncurry {p | p 0 ∈ first d.span n}) :
    |d.readings u n i| ≤ K * (d.span / 2) * B * A
  force {d : Delay I} {c : Shop} {T : Set ℝ} {s L A B : ℝ}
      {u : Ground (I → ℝ)}
      (hd : d.Runs c T)
      (hl : d.Lengths T L)
      (hb : d.Cost (s - 1) T B)
      (hu : Wave 1 T u A) :
    c.force s T (d.actL u) (K * L * B^3 * A)
  diff {d e : Delay I} {c : Shop} {T : Set ℝ} {s L δ A B : ℝ}
      {u : Ground (I → ℝ)}
      (hd : d.Runs c T) (he : e.Runs c T)
      (hl : d.Lengths T L)
      (hb : d.Cost (s - 1) T B)
      (hb' : e.Cost (s - 1) T B)
      (hδ : d.Change e (s - 1) T δ)
      (hu : Wave 1 T u A) :
    c.force s T (d.actL u - e.actL u) (K * L * B^2 * δ * A)

end Delay

/-- Agreement test: same settings aside from a change of coefficients
away from the outer chamber. The damping profile can also change if inactive. -/
structure Machine.Agree (l m : Machine I) (c : Shop) (T : Set ℝ) : Prop where
  lc : ∀ t ∈ T, EqOn (l.lc t) (m.lc t) c.out
  choice : l.choice = m.choice
  k : l.k = m.k
  damp : l.k ≠ 0 → l.damp = m.damp
  delay : l.delay = m.delay

class DelayAPI : Prop where
  bounds (I : Type) [Fintype I] : ∃ K : ℝ, 0 < K ∧ Delay.Bounds I K
  act {I : Type} [Fintype I] {d : Delay I} {c : Shop} {T : Set ℝ}
      {u : Ground (I → ℝ)}
      (hd : d.Runs c T) (hu : u.Class 1 T) :
    EqOn (d.actL u) (d.act u) T

  bid {I : Type} [Fintype I] {b : Budget} {l : Hy (Machine I)} {c : Hy Shop}
      {s : ℝ} {a z : Hy ℝ}
      (hs : 1 ≤ s) (haz : Ev (a < z)) (ha : Ev (l.Aligned a))
      (hl : z - a ≲ 1)
      (hp : ∃ δ : ℝ, 0 < δ ∧ Ev (l.delay.count ≠ 0 → δ ≤ l.delay.span))
      (hr : Ev (l.Can c s (Icc a z)))
      (hd : Delay.Cheap b l.delay (s - 1) (Icc a z))
      (hf : Machine.Bid b l.free c s a z) :
    Machine.Bid b l c s a z

  agree {I : Type} [Fintype I] {l m : Machine I} {c : Shop} {T : Set ℝ} {r s : ℝ}
      {u : Ground (I → ℝ)}
      (hl : l.Ready c r T) (hm : m.Ready c s T)
      (ha : l.Agree m c T)
      (hu : u.Class 2 T) (hw : (Wave 20 T).mem u) :
    ∀ t ∈ T, EqOn (l.op u t) (m.op u t) c.out

  vanish {I : Type} [Fintype I] {l : Machine I} {c : Shop} {r a z : ℝ}
      (h : l.Ready c r (Icc a z)) (ha : l.Aligned a) (haz : a < z)
      (hs : ∀ i < l.delay.count, ∀ t ∈ Icc a z,
        EqOn (l.delay.sensor i t) 0 (cube \ c.out))
      {u : Ground (I → ℝ)} (hu : u.Class 2 (Icc a z)) (hw : (Wave 20 (Icc a z)).mem u)
      (h₁ : EqOn (u a) 0 c.out) (h₂ : EqOn (u.dt a) 0 c.out)
      (he : l.Eqn c (Icc a z) 0 u) :
    ∀ t ∈ Icc a z, EqOn (u t) 0 c.out ∧ EqOn (u.dt t) 0 c.out

section
variable {d : Delay I} {l : Machine I} {c : Shop} {T : Set ℝ} {a z r C : ℝ}

theorem Machine.op_free (l : Machine I) : l.op = l.free.op + l.delay.actL := by
  rw [Machine.free_noDelay.op_eq_now, Machine.op_def]
  rfl

theorem Machine.Ready.delay_runs (h : l.Ready c r T) (hw : l.Window T) :
    l.delay.Runs c T := by
  obtain ⟨_, h⟩ := h
  exact ⟨⟨_, _, h.delay⟩, hw⟩

namespace Delay

theorem Regular.runs (h : d.Regular c r T C) (hw : d.Window T) : d.Runs c T :=
  ⟨⟨_, _, h⟩, hw⟩

omit [Fintype I] in
theorem lengths_span : d.Lengths T |d.span| :=
  ⟨abs_nonneg _, fun _ _ _ => le_trans
    (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)) (half_le_self (abs_nonneg _))⟩

omit [Fintype I] in
theorem lengths_Icc (haz : a ≤ z) : d.Lengths (Icc a z) (z - a) := by
  refine ⟨sub_nonneg.mpr haz, fun _ n hs => ?_⟩
  rcases le_total (0 : ℝ) (d.span / 2) with hp | hp
  · have hi := le_add_of_nonneg_right (a := n * d.span) hp
    simpa using sub_le_sub (hs (right_mem_Icc.mpr hi)).2 (hs (left_mem_Icc.mpr hi)).1
  exact hp.trans (sub_nonneg.mpr haz)

theorem Regular.cost (h : d.Regular c r T C) : d.Cost r T C :=
  ⟨h.count, h.sensor, fun i hi => by simpa using (h.sender i hi).ws⟩

theorem Cost.nonneg (h : d.Cost r T C) : 0 ≤ C :=
  (Nat.cast_nonneg _).trans h.count

theorem Cost.mono (h : d.Cost r T C) {C' : ℝ} (hc : C ≤ C') : d.Cost r T C' :=
  ⟨h.count.trans hc, fun i hi => WS_valid.mono (h.sensor i hi) hc,
    fun i hi => WS_valid.mono (h.sender i hi) hc⟩

theorem Cost.of_le (h : d.Cost r T C) {r' : ℝ} (hr : r' ≤ r) : d.Cost r' T C :=
  ⟨h.count, h.sensor, fun i hi => WS_of_le (h.sender i hi) hr le_rfl⟩

theorem Regular.force_mem [DelayAPI] (h : d.Regular c r T C) (hw : d.Window T)
    {u : Ground (I → ℝ)} (hu : (Wave 1 T).mem u) {s : ℝ} (hs : s ≤ r + 1) :
    (c.force s T).mem (d.actL u) := by
  obtain ⟨_, _, hk⟩ := DelayAPI.bounds I
  obtain ⟨_, hu⟩ := hu
  exact ⟨_, hk.force (h.runs hw) lengths_span (h.cost.of_le (sub_le_iff_le_add.mpr hs)) hu⟩

end Delay
end

namespace Delay

variable {b : Budget} {d : Hy (Delay I)} {r : ℝ} {T : Hy (Set ℝ)} {B : Hy ℝ}

theorem Cheap.cost (h : Cheap b d r T) :
    ∃ B : Hy ℝ, B ≲[b] 1 ∧ Ev (d.Cost r T B) := by
  obtain ⟨A, hA, -, ha⟩ := EvValid.uniform_const (p := WS 0 0 T) (Ev.of_forall WS_valid)
    (fun i => i < d.count) d.sensor 1 h.sensor
  obtain ⟨B, hB, -, hb⟩ := EvValid.uniform_const (p := WS r 0 T) (Ev.of_forall WS_valid)
    (fun i => i < d.count) d.sender 1 h.sender
  refine ⟨_, h.count.max (hA.max hB), ?_⟩
  filter_upwards [ha, hb] with _ ha hb
  exact ⟨le_max_left _ _,
    fun i hi => WS_valid.mono (ha i hi) (le_max_of_le_right (le_max_left _ _)),
    fun i hi => WS_valid.mono (hb i hi) (le_max_of_le_right (le_max_right _ _))⟩

theorem Cheap.of_cost (h : Ev (d.Cost r T B)) (hb : B ≲[b] 1) :
    Cheap b d r T where
  count := (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
    (by filter_upwards [h] with _ h using h.count)).trans hb
  sensor i hi := ⟨B, by filter_upwards [h, hi] with _ h hi using h.sensor _ hi, hb⟩
  sender i hi := ⟨B, by filter_upwards [h, hi] with _ h hi using h.sender _ hi, hb⟩

theorem Cheap.of_le (h : Cheap b d r T) {r' : ℝ} (hr : r' ≤ r) :
    Cheap b d r' T where
  count := h.count
  sensor := h.sensor
  sender i hi := (h.sender i hi).map (Ev.of_forall (fun _ hu => WS_of_le hu hr le_rfl))

theorem Cheap.mono (h : Cheap b d r T) {b' : Budget} (hb : b ≤ b') :
    Cheap b' d r T where
  count := h.count.mono hb
  sensor i hi := (h.sensor i hi).mono hb
  sender i hi := (h.sender i hi).mono hb

theorem Cheap.restrict (h : Cheap b d r T) {T' : Hy (Set ℝ)} (ht : Ev (T' ⊆ T)) :
    Cheap b d r T' where
  count := h.count
  sensor i hi := (h.sensor i hi).map (by filter_upwards [ht] with _ ht _ h using WS_mono h ht)
  sender i hi := (h.sender i hi).map (by filter_upwards [ht] with _ ht _ h using WS_mono h ht)

variable [DelayAPI] {c : Hy Shop} {L : Hy ℝ} {s : ℝ} {u : Hy (Ground (I → ℝ))}
  {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]

theorem Cheap.force (h : Cheap b d (s - 1) T)
    (hd : Ev (d.Runs c T))
    (hl : Ev (d.Lengths T L)) (hL : L ≲[b] 1)
    (hu : GBound R (Wave 1 T) u B) :
    GBound R (c.force s T) (d.actL u) B := by
  obtain ⟨K, -, hk⟩ := DelayAPI.bounds I
  obtain ⟨C, hc, hb⟩ := h.cost
  obtain ⟨A, hu, ha⟩ := hu
  refine ⟨K * L * C^3 * A, ?_, ?_⟩
  · filter_upwards [hd, hl, hb, hu] with _ hd hl hb hu using hk.force hd hl hb hu
  · have hm : K * L * C^3 ≲[b] 1 :=
      .mul_left (.mul_left (.const K) hL) (Budget.PowClosed.const 3 hc)
    simpa only [one_mul] using GRel.mul_right hm ha

theorem Cheap.diff {e : Hy (Delay I)} {δ : Hy ℝ}
    (h : Cheap b d (s - 1) T) (g : Cheap b e (s - 1) T)
    (hd : Ev (d.Runs c T)) (he : Ev (e.Runs c T))
    (hl : Ev (d.Lengths T L)) (hL : L ≲[b] 1)
    (hde : Ev (d.Change e (s - 1) T δ)) (hδ : R δ 1)
    (hu : u ≲g[b, Wave 1 T] B) :
    GBound R (c.force s T) (d.actL u - e.actL u) B := by
  obtain ⟨K, -, hk⟩ := DelayAPI.bounds I
  obtain ⟨C, hc, hb⟩ := h.cost
  obtain ⟨D, hc', hb'⟩ := g.cost
  obtain ⟨A, hu, ha⟩ := hu
  refine ⟨K * L * max C D ^ 2 * δ * A, ?_, ?_⟩
  · filter_upwards [hd, he, hl, hb, hb', hde, hu] with _ hd he hl hb hb' hde hu
    exact hk.diff hd he hl (hb.mono (le_max_left ..)) (hb'.mono (le_max_right ..)) hde hu
  · have hm : K * L * max C D ^ 2 ≲[b] 1 :=
      .mul_left (.mul_left (.const K) hL) (Budget.PowClosed.const 2 (hc.max hc'))
    simpa only [one_mul] using GRel.mul_left (GRel.mul_right hm hδ) ha

end Delay

namespace Machine

variable {l m : Machine I} {c : Shop} {T : Set ℝ} {r s t a z : ℝ} {u f : Ground (I → ℝ)}

omit [Fintype I] in
theorem Agree.symm (h : l.Agree m c T) : m.Agree l c T where
  lc v hv := (h.lc v hv).symm
  choice := h.choice.symm
  k := h.k.symm
  damp hn := (h.damp (h.k.symm ▸ hn)).symm
  delay := h.delay.symm

omit [Fintype I] in
theorem Agree.erase (h : l.Agree m c T) : l.Agree m c.erase T :=
  ⟨h.lc, h.choice, h.k, h.damp, h.delay⟩

omit [Fintype I] in
theorem Agree.aligned (h : l.Agree m c T) (ha : l.Aligned a) : m.Aligned a :=
  show m.delay.Aligned a from h.delay ▸ ha

variable [DelayAPI]

theorem Agree.sol (h : l.Agree m c T) (hl : l.Ready c r T) (hm : m.Ready c s T)
    (hu : l.Sol c t T f u) (ht : 20 ≤ t) : m.Sol c t T f u where
  wave := hu.wave
  fits := hu.fits
  smooth := hu.smooth
  eqn v hv := (DelayAPI.agree hl hm h hu.smooth (hu.of_le ht).wave v hv).symm.trans (hu.eqn v hv)

theorem Agree.estimate (h : l.Agree m c (Icc a z))
    (hl : l.Ready c r (Icc a z)) (hm : m.Ready c s (Icc a z))
    {C : ℝ} (he : l.Estimate c t a z C) :
    m.Estimate c t a z C :=
  fun _ _ _ _ hu => he (h.symm.sol hm hl hu le_rfl)

theorem Agree.cycle [RunAPI] (h : l.Agree m c (Icc a z))
    (hl : l.Ready c r (Icc a z)) (hm : m.Ready c s (Icc a z))
    (haz : a < z) (ha : l.Aligned a)
    {x : Phase (I → ℝ)} (hx : (c.state 20 a).mem x) :
    l.cycle c a z x = m.cycle c a z x := by
  obtain ⟨hu, he⟩ := hl.solve haz ha hx Shop.force_valid.zero_mem
  exact (hl.eq_cycle haz ha hu he).symm.trans
    (hm.eq_cycle haz (h.aligned ha) (h.sol hl hm hu le_rfl) he)

theorem Agree.decay [RunAPI] [StateAPI] {D : Drum} {t' α C : ℝ}
    (h : l.Agree m c D.slab)
    (hl : l.Ready c r D.slab) (hm : m.Ready c s D.slab)
    (hd : D.Good c)
    (he : D.Decay l c t t' α C) : D.Decay m c t t' α C := by
  have hpow (n : ℕ) (x : Phase (I → ℝ)) (hx : (c.erase.state 20 0).mem x) :
      (D.step l c ^ n) x = (D.step m c ^ n) x := by
    induction n generalizing x with
    | zero => rw [pow_zero, pow_zero]
    | succ n ih =>
      have hv := hd.erase.high_mem hl.erase.shop hx
      have eq : D.step l c x = D.step m c x :=
        h.erase.cycle hl.erase hm.erase hd.period aligned_zero hv
      have hw : (c.erase.state 20 0).mem (D.step m c x) :=
        hm.erase.can20.cycle_mem hd.period aligned_zero le_rfl hv
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, eq]
      exact ih _ hw
  intro n x A hx hg
  rw [← hpow n x (Shop.state_mem_erase hx)]
  exact he n hx hg

end Machine

section

variable [DelayAPI] {b : Budget} {l m : Hy (Machine I)} {c : Hy Shop}
  {r r' s t : ℝ} {a z : Hy ℝ} {D : Hy Drum}

theorem Machine.Bid.agree (h : Bid b l c s a z)
    (ha : Ev (l.Agree m c (Icc a z)))
    (hl : Ev (l.Ready c r (Icc a z))) (hm : Ev (m.Ready c r' (Icc a z))) :
    Bid b m c s a z := by
  obtain ⟨C, hc, he⟩ := h
  refine ⟨C, hc, ?_⟩
  filter_upwards [ha, hl, hm, he] with _ ha hl hm he
  exact ha.erase.estimate hl.erase hm.erase he

theorem Drum.Chill.agree [RunAPI] [StateAPI] (h : Chill b D l c s t)
    (ha : Ev (l.Agree m c D.slab))
    (hl : Ev (l.Ready c r D.slab)) (hm : Ev (m.Ready c r' D.slab))
    (hd : Ev (D.Good c)) :
    Chill b D m c s t := by
  obtain ⟨α, hα, C, hc, he⟩ := h
  refine ⟨α, hα, C, hc, ?_⟩
  filter_upwards [ha, hl, hm, hd, he] with _ ha hl hm hd he
  exact ha.decay hl hm hd he

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
