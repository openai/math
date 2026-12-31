module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Launch
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Late receptors. Final scope tester wavefront theorem.

## Reception cost for red launch packets

* Finite reception: the incoming curve misses the tip, so it misses
  the launch support too (taking the latter sufficiently small).
* Late reception, lag `k * P` at most logarithmic in launch frequency:
  `Trail` says how the periodic translate tracks the red tip on the
  burning slab. Thus the launch on that slab is inaudible by red
  packet transversality; after the slab use the trimmed-data estimate.
  Result: late reading on the retarded song is rapid.
  This remains true taking out the fringe, since we proved the
  spectral reading is itself rapid.
* Very late reception: just use exponential decay after fringe removal.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Branching.Stab.Laser SmoothBranching.Stab.Laser SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge SmoothBranching.Distr _root_.Set _root_.Filter Topology
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {σ : Scale}

section
variable {ι : Type} [Fintype ι]

lemma rapid_dot {c v : Hy (ι → ℝ)} (hc : ‖c‖ ≲[σ.poly] 1) (hv : Rapid σ v) :
    Rapid σ (v ⬝ᵥ c) := by
  let L := (dotDual (I := ι)).toContinuousLinearMap
  refine Rapid.of_le (z := ‖L‖ * ‖v‖ * ‖c‖) ?_ (.of_forall ((L v).le_of_opNorm_le (L.le_opNorm _) _))
  unfold Rapid at hv
  ugrow [hc, hv]

lemma rapid_interval {a d : Hy ℝ} {f : Hy (ℝ → ℝ)} (h : Ev (a ≤ d))
    (width : d - a ≲[σ.poly] 1)
    (tiny : ∀ t : Hy ℝ, Ev (t ∈ Icc a d) → Rapid σ (f t)) :
    Rapid σ (∫ t in a..d, f t) := by
  obtain ⟨c, k, _, v⟩ := σ.poly.uniform_little (· ∈ Icc a d) (fun t => ‖f t‖)
    (fun _ => 1) (fun t ht => (tiny t ht).little)
  refine Rapid.of_le (z := c * |d - a|) (by ugrow [k, width]) ?_
  filter_upwards [h, v] with _ g v
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
  rw [uIoc_of_le g] at ht
  simpa using v _ (Ioc_subset_Icc_self ht)
end

local notation "G" => EAlg.Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {M : Mold} {U : Set (V 4)}
variable {y : Hy Sky} {z : Sky} {j : Burst} {a d : ℝ}

def lineFee (b : Scope e n) (w : V 4 → G) (z : Sky) (t : ℝ) :=
  w (b.vertex z t) ⬝ᵥ b.receiveCoef z t

section
variable [Cal.SiteCore]

lemma Hut.tip_cold (p : b.Hut) (t) : b.tip t ∉ b.warm := by
  rw [p.tip_red]
  exact fun h => h.1 (by simp)

variable [Tracks] [Cusp.Engine]

namespace Pod

variable (p : b.Pod)
include p

lemma court (t) (h : U ∈ 𝓝 (b.tip t)) : ∃ R ∈ 𝓝 (b.tip t), b.Court R ∧ R ⊆ U := by
  have closed : IsClosed b.τ.scene.sensors := by
    rw [p.basic.shrink, Ha.Setup.shrink_sensors]
    exact p.hut.right.timed.choose_spec.2.isClosed_sensors
  have nh := closed.isOpen_compl.mem_nhds (x := b.tip t)
    (fun g => p.hut.tip_cold t (p.sensors g))
  obtain ⟨C, c⟩ := exists_gt |(b.tip t) 0|
  exact ⟨_, inter_mem (inter_mem h nh)
    ((continuous_apply 0).abs.continuousAt (Iio_mem_nhds c)),
    ⟨(fun _ g k => k.1.2 g), C, fun _ g => g.2⟩, fun _ g => g.1.1⟩

lemma court_miss (hz : z ∈ b.recv) (hy : Near (𝓝 z) y) (t) :
    ∃ R ∈ 𝓝 (b.tip t), b.Court R ∧ Ev (∀ u ≤ y.t, b.vertex y u ∉ R) := by
  have m : b.Miss True z (b.tip t) :=
    fun _ u h e => p.hut.tip_cold t (e ▸ p.incoming_warm hz h)
  have g := Hut.miss_near (a := (z, b.tip t)) continuousAt_fst continuousAt_snd (fun _ => hz) m
  rw [nhds_prod_eq] at g
  obtain ⟨_, o, _, v, h⟩ := mem_prod_iff.mp g
  obtain ⟨R, nh, court, sub⟩ := p.court _ v
  exact ⟨_, nh, court, (hy.mem o).mono fun g u k w =>
    h (show (y, b.vertex y u) ∈ _ from ⟨g, sub w⟩) trivial u k rfl⟩

end Pod

abbrev bill (b : Scope e n) (j : Burst) (y : Hy Sky) : Hy (ℝ → ℝ) :=
  b.lineFee (b.cinder j).u.uncurry y

lemma Burn.read (i : b.Burn M U j a d) (p : b.Stand) (hy : Ev (y ∈ b.recv)) (t : Ev (a ≤ y.t)) :
    Ev (b.LR y j.f = ∫ s in a..y.t, b.bill j y s) := by
  obtain ⟨_, lt, past⟩ := i.low
  filter_upwards [i.tame.ret, past, hy, t] with _ ret past m h
  exact (p.macros.read_ret ret m).trans (p.macros.read_truncate ret (past.mono lt.le) h)

variable [Ground.RegAPI] [StateAPI] [Life.LifeAPI]

namespace Stand

lemma deaf_R (p : b.Stand) (hz : z ∈ b.recv) (hy : Near (𝓝 z) y) :
    b.Deaf M (b.LR y) := by
  intro r
  obtain ⟨U, nh, court, off⟩ := p.court_miss hz hy r
  refine ⟨_, nh, fun j g => ?_⟩
  obtain ⟨a, low, _, high, i⟩ := Fire.burn ⟨g, court⟩ p.toPod z.t
  have nt := hy.map Sky.continuous_t.continuousAt
  have start := nt.mem (Ici_mem_nhds low)
  have m := p.receive hz hy
  refine Rapid.of_eq (i.read p m start) (rapid_interval start (by ugrow [real_cost nt]) ?_)
  intro t ht
  have h := (ht.and (nt.mem (Iic_mem_nhds high))).mono fun g =>
    (Icc_subset_Icc_right g.2) g.1
  obtain ⟨_, _, n⟩ := isCompact_Icc.exists_near h
  have v := i.away p
    ((m.and ht).mono fun g => (p.past_heart g.1 g.2.2).1) h
    ((off.and ht).mono fun g => g.1 _ g.2.2)
  have c := p.coef_sm hz (n.le nt (ht.mono fun g => g.2))
  exact rapid_dot (near_cost ((hy.prodMk n).map c.self_of_nhds.continuousAt))
    (Rapid.of_le v (.of_forall (norm_le_jnorm ..)))

end Stand

end

def sideOf (b : Scope e n) (M : Mold) (x : V 4) :=
  let S := b.sector M
  S.r.scale4 (S.ρ (sp (b.flatten x)))

/-- Late incoming ray over finite slabs.
It tracks the tip smoothly. Also track it in wedge units.
The observation coefficients cost a fixed exponential in separated time. -/
structure Trail (b : Scope e n) (M : Mold) (y : Hy Sky) : Prop where
  recv : Ev (y ∈ b.recv)
  late : Near atTop y.t
  path {t : Hy ℝ} : t ≲ 1 → AllJetAt .base 1 (b.vertex y) t
  close {t : Hy ℝ} : t ≲ 1 →
    ‖b.vertex y t - b.tip t‖ ≺ 1 ∧ ‖deriv (b.vertex y) t - deriv b.tip t‖ ≺ 1
  scaled {t : Hy ℝ} : t ≲ 1 → Ev (b.flatten (b.vertex y t) ∈ (b.sector M).band) →
    AllJetAt .base 1 (fun r =>
      (b.flatten (b.vertex y r) - b.flatten (b.vertex y t)) / b.sideOf M (b.vertex y t)) t
  cost : ∃ C : ℝ,
    (∀ t : Hy ℝ, t ≲ 1 → AllJetAt .base (Real.exp (C*y.t)) (b.receiveCoef y) t) ∧
    ∀ (a : ℝ) (t : Hy ℝ), Ev (t ∈ Icc a y.t) → ‖b.receiveCoef y t‖ ≲ Real.exp (C*y.t)

def Short (σ : Scale) (y : Hy Sky) : Prop :=
  ∀ C : ℝ, Real.exp (C*y.t) ≲[σ.poly] 1

lemma Trail.coef (h : b.Trail M y) (g : Short σ y) {t : Hy ℝ} (w : Ev (t ∈ Icc a y.t)) :
    ‖b.receiveCoef y t‖ ≲[σ.poly] 1 := by
  obtain ⟨_, _, c⟩ := h.cost
  exact (σ.poly.of_bound (c a _ w)).trans (g _)

lemma Trail.buried [Cal.SiteCore] [Cusp.Engine] [Tracks] (h : b.Trail M y) (p : b.Organ) :
    b.Buried y := by
  intro x hx
  obtain ⟨U, nh, off⟩ := exists_set_of_near (l := 𝓝 x)
    (fun v => ∀ t, b.vertex y t ≠ v) (fun v n => ev_forall.mpr fun t => ev_not.mpr fun eq => by
      have m : Near (𝓝 x) (b.vertex y t) := n.congr (eq.mono Eq.symm)
      have nt : Near (𝓝 (x 0)) t := m.map (continuous_apply 0).continuousAt
      have z := m.sub (nt.map p.sm_tip.continuous.continuousAt)
      have s : Near (𝓝 0) (b.vertex y t - b.tip t) :=
        near_nhds_iff.mpr (by simpa using (h.close (real_cost nt)).1)
      have eq := sub_eq_zero.mp (tendsto_nhds_unique z s)
      exact p.hut.tip_cold _ (eq ▸ hx))
  exact ⟨_, nh, off.mono fun g t _ k => g _ k t rfl⟩

section
variable [Tracks]

lemma Macros.C_sm (p : b.Macros) (hz : z ∈ b.recv) : Sm b.C z :=
  .pi fun _ => (p.mode _).sky hz

lemma Macros.C_shift (p : b.Macros) (hz : z ∈ b.recv) (k : ℤ) (v) :
    b.C (z.shift (k*b.P)) ⬝ᵥ v = b.C z ⬝ᵥ (b.A ^ k) v := by
  rw [C_dot, C_dot, (p.mode v).read_shift hz, p.mode_shift]

end

lemma exp_prices {u : Hy ℝ} (pos : Ev (0 ≤ u)) {a : ℝ} (neg : a < 0)
    (h : 1 ≲[σ.poly] Real.exp (a*u)) (C : ℝ) : Real.exp (C*u) ≲[σ.poly] 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (C/(-a))
  have w := h.pow m
  simp only [one_pow] at w
  have k : Real.exp (C*u) * Real.exp (a*u) ^ m ≲ 1 := by
    refine .of_le (.of_forall (by intro; positivity)) (pos.mono fun p => ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
    have d := (div_lt_iff₀ (by linarith : 0 < -a)).mp hm
    linarith [mul_le_mul_of_nonneg_right d.le p]
  ugrow [w, k]

namespace Burn

variable [Cal.SiteCore] [Cusp.Engine] [Tracks] [Cross.ProbeAPI]
variable (i : b.Burn M U j a d) (p : b.Organ) (h : b.Trail M y)
include i p h

lemma line_probe (g : Short j.σ y) :
    Rapid j.σ (∫ t in a..d, b.lineFee j.trace y t) := by
  let L : G →L[ℝ] (EAlg.Ten ℂ →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ _ _ _).flip j.view).comp dotDual.toContinuousLinearMap.flip
  obtain ⟨C, cost, _⟩ := h.cost
  simp only [intervalIntegral.integral_of_le i.lt.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply Cross.ProbeAPI.probe (s := a) (t := d) (l := [])
    (m := fun t => L (b.receiveCoef y t)) (y := b.vertex y)
    i.gem.wave i.path.good (mid_inv _) rfl (by simp)
    (fun _ ht => h.path (Dual.time_bound ht)) (g C)
    (fun t ht => ((cost t (Dual.time_bound ht)).map L).mono_budget (Budget.base_le _))
  intro t ht _ u halo
  have cheap := Dual.time_bound ht
  have sharp := i.sharp p halo (h.close cheap).2
  refine ⟨sharp.1, sharp.2, ?_⟩
  obtain ⟨_, q⟩ := i.gem.quiet
  rcases q _ halo.1 with clean | w
  · exact Or.inl clean
  · simp only [sp_tx] at w
    exact Or.inr (w.2.2 _ t (.of_forall rfl) (h.path cheap) (h.scaled cheap w.1))

omit p [Tracks] [Cal.SiteCore] [Cusp.Engine] [Cross.ProbeAPI] in
lemma line_cont :
    Ev (IntervalIntegrable (b.lineFee j.trace y) MeasureTheory.volume a d) := by
  obtain ⟨_, cost, _⟩ := h.cost
  have c : Ev (∀ t ∈ Icc a d, ContinuousAt (b.lineFee j.trace y) t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have cheap := Dual.time_bound ht
    filter_upwards [(i.jet (b.vertex y t)).cd, (h.path cheap 0).cd,
      (cost _ cheap 0).cd] with _ c u v
    exact (c.continuousAt.comp u.continuousAt).dotProduct v.continuousAt
  exact c.mono fun c => ContinuousOn.intervalIntegrable_of_Icc i.lt.le
    (fun t ht => (c t ht).continuousWithinAt)

omit i h [Cross.ProbeAPI] in
lemma bill_integrable (f : b.Fire M U j) (m : Ev (y ∈ b.recv)) (w : Ev (a ≤ y.t)) :
    Ev (IntervalIntegrable (b.bill j y) MeasureTheory.volume a y.t) := by
  filter_upwards [f.tame.ret, m, w] with _ ret m w using p.macros.read_integrable ret m w

variable [Ground.RegAPI] [StateAPI] [Life.LifeAPI]

lemma bill_start (g : Short j.σ y) : Rapid j.σ (∫ t in a..d, b.bill j y t) := by
  have late := near_atTop.mp h.late d
  have error := rapid_interval (σ := j.σ) (.of_forall i.lt.le) (by ugrow [])
    (f := fun t => b.bill j y t - b.lineFee j.trace y t) (fun t ht => by
      have ht' := (ht.and late).mono fun g => (Icc_subset_Icc_right g.2) g.1
      have m := (h.recv.and ht').mono fun g => (p.past_heart g.1 g.2.2).1
      exact Rapid.of_eq (.of_forall (sub_dotProduct ..).symm)
        (rapid_dot (h.coef g ht') (i.residue_val p.toStand m ht)))
  apply Rapid.of_eq _ (error.add (i.line_probe p h g))
  filter_upwards [bill_integrable p i.toFire h.recv (near_atTop.mp h.late a),
    late, i.line_cont h] with _ f lt c
  rw [intervalIntegral.integral_sub (f.mono_set (uIcc_subset_uIcc
    left_mem_uIcc (Icc_subset_uIcc ⟨i.lt.le, lt⟩))) c, sub_add_cancel]

end Burn

variable [Cal.SiteCore] [Cusp.Engine] [Tracks] [Cross.ProbeAPI]
variable [Ground.RegAPI] [StateAPI] [Life.LifeAPI] [LawAPI] [Dual.Receipt.Register]

lemma Fire.late_R (i : b.Fire M U j) (p : b.Organ) (h : b.Trail M y)
    (g : Short j.σ y) : Rapid j.σ (b.LR y j.f) := by
  obtain ⟨a, _, k, pos, w⟩ := i.burn p.toPod 0
  have l := near_atTop.mp h.late a
  have d := near_atTop.mp h.late (k*b.P)
  have width : y.t - k*b.P ≲[j.σ.poly] 1 := (Budget.Bound.of_le
    (d.mono fun c => sub_nonneg.mpr c)
    (.of_forall (show y.t - k*b.P ≤ Real.exp (1*y.t) by
      linarith [Real.add_one_le_exp (1*y.t)]))).trans (g 1)
  have tail := rapid_interval d width (f := b.bill j y) (fun t ht => by
    have m := (h.recv.and ht).mono fun g => (p.past_heart g.1 g.2.2).1
    refine rapid_dot (h.coef g ht) (w.post p m (ht.mono fun g => g.1) ?_)
    intro D pos'
    change Real.exp (D * (t - k*b.P + 1)) ≲[j.σ.poly] 1
    have c : Real.exp (D * (t - k*b.P + 1)) ≲ Real.exp (D*y.t) * Real.exp D :=
      .of_le (.of_forall (Real.exp_pos _).le) (ht.mono fun u => by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_nonneg pos' pos.le, mul_nonneg pos' (sub_nonneg.mpr u.2)])
    ugrow [c, g D])
  refine Rapid.of_eq (w.read p.toStand h.recv l) (Rapid.of_eq ?_ ((w.bill_start p h g).add tail))
  filter_upwards [Burn.bill_integrable p i h.recv l, Burn.bill_integrable p i h.recv d,
    d] with _ v q d
  exact (intervalIntegral.integral_add_adjacent_intervals
    (v.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨w.lt.le, d⟩))) q).symm

variable [Green.Cold] [Green.Dichotomy] [Cal.HeaderFace] [Geometry.Sheet.BasinAPI]
  [TransportAPI] [MotionAPI]

lemma Fire.late (i : b.Fire M U j) (p : b.Organ) (hz : z ∈ b.recv) (hy : Near (𝓝 z) y)
    {k : Hy ℕ} (trail : b.Trail M (b.farShift k y)) :
    Rapid j.σ (b.LL k y j.f) := by
  by_cases cheap : 1 ≲[j.σ.poly] Real.exp ((b.η + b.r) * (k * b.P))
  swap
  · -- Very late: just use decay.
    refine Rapid.of_bound ?_ (p.LL_sky k i.tame hz hy).val
    unfold gain
    simp only [← Real.exp_add, ← add_mul]
    exact cheap
  have pos := p.pos
  have v := exp_prices (.of_forall (by intro; positivity)) (by linarith [p.slack]) cheap
  have short : Short j.σ (b.farShift k y) := by
    intro C
    have c := real_cost ((Near.const C).mul (hy.map Sky.continuous_t.continuousAt) |>.map
      Real.continuous_exp.continuousAt)
    change Real.exp (C * (y.t + k*b.P)) ≲[j.σ.poly] 1
    simp only [mul_add, Real.exp_add]
    ugrow [c, v C]
  obtain ⟨w, _, step⟩ := forward (A := b.A) pos
  have shift : Rapid j.σ ((b.A ^ (k:ℤ)) (b.B j.f)) := by
    have small := i.cheap p
    unfold Rapid at small
    refine Rapid.of_le ?_ (.of_forall (step _ (Int.natCast_nonneg _) _))
    simp only [Int.cast_natCast]
    ugrow [small, v w]
  have fee := rapid_dot
    (near_cost (hy.map (p.macros.C_sm hz).self_of_nhds.continuousAt)) shift
  change Rapid j.σ (b.gain k • b.LG (b.farShift k y) j.f)
  refine Rapid.smul (Rapid.of_eq ?_ ((i.late_R p trail short).add fee.neg)) ?_
  · filter_upwards [p.receive hz hy, i.tame.brief] with _ m t
    rw [p.remainder_force t]
    congr 2
    change b.B j.f ⬝ᵥ _ = _
    have eq := p.macros.C_shift m (k:ℤ) (b.B j.f)
    rw [dotProduct_comm, dotProduct_comm ((b.A ^ _) _)]
    simpa [farShift] using! eq
  · unfold gain
    ugrow [v b.η]

def Tunnel (b : Scope e n) (M : Mold) : Prop :=
  ∀ z ∈ b.recv, ∀ y : Hy Sky, Near (𝓝 z) y → ∀ k : Hy ℕ, Near atTop k →
    b.Trail M (b.farShift k y)

lemma Organ.wavefront [Calculus] [Propagation] [Frame.ReadingAPI] (p : b.Organ)
    (eye : b.Eye M) (tunnel : b.Tunnel M) : b.Wavefront := by
  have op := p.geom.recv.isOpen
  have r {z} (hz : z ∈ b.recv) {y : Hy Sky} (hy : Near (𝓝 z) y) :=
    (p.hear_R hz hy).needs p.hut eye (p.deaf_R hz hy)
  refine ⟨fun v _ _ hx ne nt => ?_, fun hz hx ne nt lit => ?_,
    fun _ hz => p.param_L _ hz, fun nk hz hx ne nt => ?_⟩
  · refine (p.rep_B v).rf_of_clean (p.hut.single op
      ((p.hear_B v).needs p.hut eye ?_) hx ne nt False.elim)
    intro t
    obtain ⟨_, nh, c, _⟩ := p.court t univ_mem
    exact ⟨_, nh, fun _ i => rapid_dot (by ugrow []) (Fire.cheap ⟨i, c⟩ p)⟩
  · exact ⟨(p.rep_R hz).rf_of_clean
        (p.hut.single op (r hz (.const _)) hx ne nt (fun _ => ⟨hz, lit⟩)),
      p.hut.solve op ((op.eventually_mem hz).mono fun _ hy _ n => r hy n)
        hx ne nt (fun _ => ⟨hz, lit⟩)⟩
  · refine p.hut.solve op ((op.eventually_mem hz).mono fun z m y n => ?_) hx ne nt False.elim
    have trail := tunnel z m y n _ nk
    refine (p.hear_L _ m n (trail.buried p)).needs p.hut eye (fun t => ?_)
    obtain ⟨_, nh, c, _⟩ := p.court t univ_mem
    exact ⟨_, nh, fun _ i => Fire.late ⟨i, c⟩ p m n trail⟩

end

/-!
## The lag geometry

Proving `Trail`. Everything is at unscaled real times over finite slabs,
looking at incoming curves started far ahead, at a `farShift` of data
in a fixed receiving neighborhood.

* `washed` angular phase along that curve, renormalizing momentum
  by the maximal anisotropic expansion.
* `knot`: the phase computed back on the compactified arc.
  The actual `washed` phase differs from it by two coordinate changes:
  a squeeze and pushing forward by the frame.
* `slip`: centered sector displacement divided by wedge units.
  On substitution from knot coordinates, all lag dependence
  from unit conversion cancels (`slip_scale`).
* Hence on the curve the metric field and the normalized
  momentum have bounded jets of every order. The latter
  is nonsmall by the longitudinal label; the label position off-axis
  was important to compare the units.
-/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Frame SmoothBranching.Frame SmoothBranching.Bichar SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge SmoothBranching.Distr _root_.Set _root_.Filter Topology Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell
open scoped _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {M : Mold}

/-- The comoving lag packed into two bounded diagonal matrices:
`small`, the spatial contraction, and
`balance`, the momentum expansion renormalized by largest entry.
Its longitudinal entry is one and hence it preserves nonzero longitudinal momentum. -/
abbrev ratio (r : Rates) (u) := Real.exp (-u * r.κ)
def small (r : Rates) (u : ℝ) := r.dil (-u)
def balance (r : Rates) (u : ℝ) := ratio r u • (small r u)⁻¹
def squeeze (s v : V 3) (q : Phase) : Phase := (s * q.1, v * q.2)
def paydown (r : Rates) (u : ℝ) (q : Phase) : Phase := (q.1, ratio r u • q.2)

section

variable {r : Rates}

lemma small_near (w : r.Weights) {u : Hy ℝ} (h : Near atTop u) : Near (𝓝 0) (small r u) := by
  refine h.map (tendsto_pi_nhds.mpr fun i => Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.atBot_mul_const ?_))
  rw [← w.κ_mul_weight]
  exact mul_pos w.κ_pos (w.weight i).1

lemma balance_one (t) : balance r t 0 = 1 := by
  simp [balance, small, ratio, Rates.dil]

lemma balance_near (w : r.Weights) {u : Hy ℝ} (h : Near atTop u) :
    ∃ v, Near (𝓝 v) (balance r u) ∧ v 0 = 1 := by
  have mem : Ev (balance r u ∈ Icc 0 1) := by
    refine (near_atTop.mp h 0).mono fun p => ⟨fun i => mul_nonneg (Real.exp_pos _).le
      (inv_nonneg.mpr (Real.exp_pos _).le), fun i => ?_⟩
    rw [balance, Pi.smul_apply, smul_eq_mul, Pi.inv_apply, ← div_eq_mul_inv]
    refine (div_le_one (Real.exp_pos _)).mpr (Real.exp_le_exp.mpr ?_)
    rw [← w.κ_mul_weight]
    exact mul_le_mul_of_nonpos_left
      (mul_le_of_le_one_right w.κ_pos.le (w.weight i).2) (neg_nonpos.mpr p)
  obtain ⟨v, _, nv⟩ := isCompact_Icc.exists_near mem
  exact ⟨v, nv, tendsto_nhds_unique (nv.map (continuous_apply 0).continuousAt)
    (by simp only [balance_one]; exact tendsto_const_nhds)⟩

lemma squeeze_dil (t u : ℝ) (q) :
    paydown r u (r.dilPhase (t-u) q) =
      squeeze (small r u) (balance r u) (r.dilPhase t q) := by
  simp only [paydown, squeeze, small, balance, Rates.dilPhase, sub_eq_neg_add, Rates.dil_add,
    smul_mul_assoc, mul_assoc]
  simp [mul_assoc, mul_left_comm]

lemma push_paydown {a : ℕ} (s : Slot a) (t : ℝ) (q) :
    paydown r t (s.push q) = s.push (paydown r t q) := by
  simp [paydown, Slot.push, Matrix.mulVec_smul]

end

lemma push_cd {a : ℕ} {p : Slot a × Phase} (ok : p.1.OK) :
    ContDiffAt ℝ ∞ (fun w : Slot a × Phase => w.1.push w.2) p :=
  (Slot.cd_X contDiffAt_fst contDiffAt_snd.fst).prodMk
    (((Slot.cd_DX contDiffAt_fst contDiffAt_snd.fst).matrix_inv
      (ok.unit_DX _).ne_zero).matrix_transpose.matrix_mulVec contDiffAt_snd.snd)

lemma push_ne {a : ℕ} {s : Slot a} (ok : s.OK) {q : Phase} (ne : q.2 ≠ 0) :
    (s.push q).2 ≠ 0 := by
  intro h
  apply ne
  replace h := congrArg ((s.DX q.1)ᵀ.mulVec) h
  simpa [Slot.push, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (ok.unit_DX _)] using h

lemma dil_remote {l} (h : Remote l) (r : Rates) (t) : Remote (r.dilPhase t l) := by
  refine ⟨mul_pos (inv_pos.mpr (r.dil_pos _ _)) h.1, fun e => h.2 (funext fun i => ?_)⟩
  exact (mul_eq_zero.mp (congrFun e i)).resolve_left (r.dil_pos _ _).ne'

variable {z : Sky} {y : Hy Sky} {k : Hy ℕ} {t : ℝ} {x : Hy ℝ}

def washed (b : Scope e n) (k : ℕ) (z : Sky) (t : ℝ) : Phase :=
  paydown b.τ.rates (k*b.P) (((b.farShift k z).atTime b.g t).phase)

def knot (b : Scope e n) (k : ℕ) (z : Sky) (t : ℝ) : Phase :=
  b.τ.rates.dilPhase t (pass b.g b.τ.rates b.τ.frame z (t - k*b.P))

abbrev smallK (b : Scope e n) (k : ℕ) := small b.τ.rates (k*b.P)
abbrev balanceK (b : Scope e n) (k : ℕ) := balance b.τ.rates (k*b.P)

lemma vertex_washed (b : Scope e n) (k : ℕ) (z : Sky) (t) :
    b.vertex (b.farShift k z) t = tx t (b.washed k z t).1 := by
  simp [vertex, washed, Sky.phase, paydown, Sky.atTime, Sky.ofPhase]

section
variable [Cal.SiteCore] [Cusp.Engine] [Tracks]

lemma Spire.wash (p : b.Spire) (k : ℕ) (z : Sky) (t : ℝ) :
    b.washed k z t = (b.τ.frame t).push
      (squeeze (b.smallK k) (b.balanceK k) (b.knot k z t)) := by
  let s := t - k*b.P
  have ht : s + (k:ℤ) * b.P = t := by simp [s]
  have fr : b.τ.frame t = b.τ.frame s := by
    simpa only [zsmul_eq_mul, ht] using p.pod.hut.aligned_tip.periodic.zsmul (k:ℤ) s
  have eq := p.pod.hut.shift_atTime (k:ℤ) z s
  rw [ht, Int.cast_natCast] at eq
  have ph : ((b.farShift k z).atTime b.g t).phase = Bichar.ray b.g z.t z.phase s := by
    rw [farShift, eq]
    simp [Sky.phase, Sky.shift, Sky.atTime, Sky.ofPhase, sp_add]
  rw [washed, ph, fr, ← p.motion.left s (Bichar.ray b.g z.t z.phase s), ofComoving, push_paydown]
  dsimp only [s]
  rw [squeeze_dil]
  rfl

lemma Spire.flatten (p : b.Spire) (k : ℕ) (z : Sky) (t : ℝ) :
    b.flatten (b.vertex (b.farShift k z) t) =
      tx t (b.smallK k * (b.knot k z t).1) := by
  rw [vertex_washed, p.wash]
  exact Frame.unchart_chart (z := tx t (b.smallK k * (b.knot k z t).1)) (p.pod.hut.frame_ok _)

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {q : F} {f g : Hy (ℝ → F)}

lemma Spot.congr (h : Spot .base x f q) (e : Ev (g =ᶠ[𝓝 x] f)) : Spot .base x g q :=
  ⟨h.near.congr (e.mono fun h => h.symm.eq_of_nhds), h.jet.congr e⟩

lemma Spot.of_const {v : Hy F} (h : Near (𝓝 q) v) : Spot .base x (fun _ => v) q :=
  ⟨h, .const (near_cost h)⟩

end

lemma spot_tick {u : Hy ℝ} (h : Near atTop u) (n : Near (𝓝 t) x) (T) :
    Spot .base x (fun v => tick T (v - u)) 0 := by
  let g (z : ℝ × ℝ) := z.1 / (1 + z.1 * (T - z.2))
  have cd : ContDiffAt ℝ ∞ g (0,t) := contDiffAt_fst.div
    (contDiffAt_const.add (contDiffAt_fst.mul (contDiffAt_const.sub contDiffAt_snd))) (by simp)
  have z := (((Spot.of_const (x := x) (h.map tendsto_inv_atTop_zero)).prod
    (Spot.id n)).post cd)
  rw [show g (0,t) = 0 by simp [g]] at z
  refine z.congr ?_
  filter_upwards [h.mem (eventually_gt_atTop 0)] with i p
  exact .of_forall fun v => by
    dsimp [tick, g]
    rw [show 1 + u⁻¹ * (T - v) = u⁻¹ * (T - (v-u)) by field_simp; ring]
    field_simp

variable [Cal.SiteCore] [Cusp.Engine] [Tracks]

structure Harbor [Gear.Climate] (b : Scope e n) (M : Mold) : Prop extends b.Spire where
  vocal : Vocal b.s b.τ M

structure Reach (b : Scope e n) (k : Hy ℕ) (y : Hy Sky) : Prop where
  late : Near atTop k
  near : ∃ z ∈ b.recv, Near (𝓝 z) y

variable [Gear.Climate]

namespace Reach

variable (h : b.Reach k y) (p : b.Harbor M)
include h p

lemma lag : Near atTop (k*b.P) :=
  h.late.map (tendsto_natCast_atTop_atTop.atTop_mul_const p.pod.pos)

lemma end_time : Near atTop (b.farShift k y).t := by
  obtain ⟨z, _, n⟩ := h.near
  exact (n.map Sky.continuous_t.continuousAt).tendsto.add_atTop (h.lag p)

lemma recv : Ev (y ∈ b.recv) := by
  obtain ⟨z, hz, n⟩ := h.near
  exact n.mem (p.pod.geom.recv.isOpen.mem_nhds hz)

lemma spot_knot (n : Near (𝓝 t) x) :
    ∃ l, Remote l ∧ Spot .base x (b.knot k y) l := by
  obtain ⟨z, hz, nz⟩ := h.near
  obtain ⟨T, lt⟩ := exists_gt z.t
  obtain ⟨arc, far⟩ := p.arc hz lt
  have spot := ((Spot.of_const (x := x) nz).prod (spot_tick (h.lag p) n T)).post
    (arc.path ⟨le_rfl, (tick_pos lt).le⟩)
  refine ⟨_, dil_remote far b.τ.rates t, (((Spot.id n).prod spot).post
    (Bell.cd_phase contDiffAt_const contDiffAt_fst contDiffAt_snd)).congr ?_⟩
  have ge : Ev (x < y.t + k*b.P) :=
    (Filter.Eventually.and (n.mem (Iio_mem_nhds (lt_add_one t)))
      (near_atTop.mp (h.end_time p) (t+1))).mono fun _ g => LT.lt.trans_le g.1 g.2
  filter_upwards [h.recv p, ge, (nz.map Sky.continuous_t.continuousAt).mem
    (Iio_mem_nhds lt)] with _ m g l
  exact (eventually_le_nhds g).mono fun v hv =>
    congrArg _ ((p.arc m l).1.eq (sub_le_iff_le_add.mpr hv)).symm

omit h in
lemma sector_valid : (b.sector M).Valid := p.vocal.built.core_valid

lemma spot_washed (n : Near (𝓝 t) x) :
    ∃ q : V 3, q ≠ 0 ∧ Spot .base x (b.washed k y) (sp (b.tip t), q) := by
  have w : b.τ.rates.Weights := (sector_valid p).weights
  obtain ⟨l, rem, s⟩ := h.spot_knot p n
  obtain ⟨v, nv, v0⟩ := balance_near w (h.lag p)
  have small := Spot.of_const (x := x) (small_near w (h.lag p))
  have mix : Spot .base x (fun r => squeeze (b.smallK k) (b.balanceK k)
      (b.knot k y r)) ((0 : V 3), v * l.2) := by
    rw [← zero_mul l.1]
    exact ((small.prod s.fst).post (contDiffAt_fst.mul contDiffAt_snd)).prod
      (((Spot.of_const nv).prod s.snd).post (contDiffAt_fst.mul contDiffAt_snd))
  have pushed := (((Spot.id n).post p.frame.contDiffAt).prod mix).post
    (push_cd (p.pod.hut.frame_ok t))
  have ne := push_ne (q := ((0:V 3), v * l.2)) (p.pod.hut.frame_ok t) (fun e =>
    mul_ne_zero (v0.symm ▸ one_ne_zero) rem.1.ne' (congrFun e 0))
  rw [show sp (b.tip t) = (b.τ.frame t).X 0 from sp_tx ..]
  exact ⟨_, ne, pushed.congr (.of_forall (.of_forall (p.wash k y)))⟩

lemma spot_vertex (n : Near (𝓝 t) x) :
    Spot .base x (b.vertex (b.farShift k y)) (b.tip t) := by
  obtain ⟨_, _, s⟩ := h.spot_washed p n
  have q := ((Spot.id n).prod s.fst).post (contDiffAt_fst.tx contDiffAt_snd)
  change Spot _ _ _ (tx ((b.tip t) 0) (sp (b.tip t))) at q
  rw [tx_sp] at q
  exact q.congr (.of_forall (.of_forall (b.vertex_washed k y)))

end Reach

section
omit [Cal.SiteCore] [Cusp.Engine] [Tracks] [Gear.Climate]

def slip (S : Sector) (a r : V 4) : V 4 :=
  (r - a) / S.r.scale4 (S.ρ (sp a))

variable {S : Sector}

lemma slip_scale (s : S.Valid) (a r : V 4) {d} (hd : 0 < d) :
    slip S (S.r.scale4 d * a) (S.r.scale4 d * r) = slip S a r := by
  have e : sp (S.r.scale4 d * a) = S.r.scale d * sp a := by
    ext i; change S.r.scale4 d i.succ * _ = _; rw [Rates.scale4_succ]; rfl
  unfold slip
  rw [← mul_sub, e, s.ρ_scale hd, S.r.scale4_mul hd.le (s.ρ_nonneg _)]
  exact funext fun i => mul_div_mul_left _ _ (S.r.scale4_pos hd i).ne'

lemma slip_zoom {a : V 4} (q : 0 < S.ρ (sp a)) (r) : S.zoom a (slip S a r) = r := by
  unfold Sector.zoom slip
  ext i
  simp [mul_div_cancel₀ _ (S.r.scale4_pos q i).ne']

lemma Spot.slip_jet (s : S.Valid) {r : Hy (ℝ → V 4)} {a}
    (v : Spot .base x r a) (q : 0 < S.ρ (sp a)) :
    AllJetAt .base 1 (fun t => slip S (r x) (r t)) x := by
  have u := v.near.map (s.continuous_ρ.comp continuous_sp).continuousAt
  have ny := u.map (show ContinuousAt (fun d => (S.r.scale4 d)⁻¹) (S.ρ (sp a)) by
    refine continuousAt_pi.mpr fun i => ?_
    simp only [Pi.inv_apply]
    refine ContinuousAt.inv₀ ?_ (S.r.scale4_pos q i).ne'
    simp only [Rates.scale4_apply]
    exact continuousAt_id.rpow_const (.inl q.ne'))
  simp only [slip, div_eq_mul_inv]
  exact ((v.prod (.of_const v.near)).post (contDiffAt_fst.sub contDiffAt_snd) |>.prod
    (.of_const ny) |>.post (contDiffAt_fst.mul contDiffAt_snd)).jet

end

abbrev ash (b : Scope e n) (k : ℕ) (z : Sky) :=
  b.flatten ∘ b.vertex (b.farShift k z)

namespace Reach
open scoped SmoothBranching.Ultra.UPar

variable (h : b.Reach k y) (p : b.Harbor M)
include h p

lemma slip_cost (n : Near (𝓝 t) x) :
    AllJetAt .base 1 (fun r => slip (b.sector M) (b.ash k y x) (b.ash k y r)) x := by
  obtain ⟨l, rem, v⟩ := h.spot_knot p n
  have s := sector_valid p
  refine (Spot.slip_jet s (((Spot.id n).prod v.fst).post (contDiffAt_fst.tx contDiffAt_snd))
    (by rw [sp_tx]; exact s.weights.rho_pos rem.2)).congr ?_
  have sc (i : ℕ) : (b.sector M).r.scale (ratio b.τ.rates (i*b.P)) = b.smallK i :=
    s.weights.scale_exp _
  have eq (i : ℕ) z r : b.ash i z r =
      (b.sector M).r.scale4 (ratio b.τ.rates (i*b.P)) * tx r (b.knot i z r).1 := by
    rw [ash, Function.comp_apply, p.flatten]
    ext j
    cases j using Fin.cases <;> simp [sc]
  exact .of_forall (.of_forall fun _ => by beta_reduce; rw [eq, eq, slip_scale s _ _ (Real.exp_pos _)]; rfl)

lemma far : Ev (b.farShift k y ∈ b.recv) :=
  (h.recv p).mono fun g => by simpa [farShift] using p.pod.geom.recv.shift g k

lemma heart (n : Near (𝓝 t) x) :
    Ev (b.vertex (b.farShift k y) x ∈ b.heart) :=
  ((h.far p).and ((n.mem (Iic_mem_nhds (lt_add_one t))).and
    (near_atTop.mp (h.end_time p) (t+1)))).mono fun g =>
      p.pod.past_heart g.1 (le_trans g.2.1 g.2.2)

omit h in
lemma nonneg : 0 ≤ b.τ.rates.m := by
  have g : Cusp.Bright e.θ b.τ.rates := p.pod.basic.reg.bright
  have s : 2 ≤ e.θ.Splan := by upar at p.pod.valid.tower
  unfold Rates.m Rates.mean
  linarith [(g.valid.weights.α 0).2, (g.valid.weights.α 1).2, (abs_lt.mp g.near).1]

variable [RegularityAPI] [Frame.ReadingAPI]

lemma field (n : Near (𝓝 t) x) :
    AllJetAt .base 1 (b.τ.u.uncurry ∘ b.vertex (b.farShift k y)) x := by
  have v := h.spot_vertex p n
  let c : Hy (ℝ → V 4) := b.ash k y
  have domain : Ev (c x ∈ (b.sector M).domain) :=
    ((v.near.ev (p.pod.hut.inner p.vocal.built t)).and (h.heart p n)).mono fun g => (g.1 g.2).1
  let f := b.τ.u.uncurry ∘ Frame.chart b.τ.frame
  suffices high : AllJetAt .base 1 (f ∘ c) x from
    high.congr (.of_forall (.of_forall fun _ => congrArg b.τ.u.uncurry
      (Frame.chart_unchart (p.pod.hut.frame_ok _)).symm))
  have snd := RegularityAPI.sounds p.vocal
  by_cases low : Ev (c x ∈ (b.sector M).lower)
  · exact (v.post (p.pod.sm_flat p.vocal).contDiffAt).jet.comp_left
      (snd.whole.lower snd.valid _ low)
  have band := domain.and (ev_not.mpr low)
  let zoom : Hy (V 4 → _) := f ∘ (b.sector M).zoom (c x)
  have high : AllJetAt .base 1 zoom 0 :=
    (snd.whole.band snd.valid (.of_forall (nonneg p)) _ band).mono (by simp; exact .rfl)
  apply ((h.slip_cost p n).comp_left (g := zoom) ?_).congr
  · exact band.mono fun g => .of_forall fun _ => congrArg f
      (slip_zoom ((sector_valid p).ρ_pos g) _).symm
  · simpa [slip, div_eq_mul_inv] using high

end Reach

section
omit [Cal.SiteCore] [Cusp.Engine] [Tracks] [Gear.Climate]

def flashSrc (p : Mat 4 4 × V 3) :=
  Sky.src (fun _ => p.1) (0, p.2)

lemma flashSrc_cd {p : Mat 4 4 × V 3} (hs : Sliced p.1) (ne : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ flashSrc p := by
  have hv : ContDiffAt ℝ ∞ (fun u : Mat 4 4 × V 3 =>
      Sky.nullVec (fun _ => u.1) (0,u.2)) p :=
    ((contDiffAt_fst.matrix_inv hs.det_ne).matrix_mulVec (cd_wav hs ne)).neg
  have pos : 0 < Sky.nullVec (fun _ => p.1) (0,p.2) 0 := Sky.nullVec_pos hs ne
  have d := contDiffAt_pi.mp hv
  exact ((contDiffAt_const.mul (d 0)).inv (mul_ne_zero two_ne_zero pos.ne')).smul
    (EAlg.dualTen.contDiff.comp_contDiffAt p (contDiffAt_matrix.mpr fun i j => (d i).mul (d j)))

abbrev bright (b : Scope e n) (k : ℕ) := Real.exp ((k*b.P)*b.τ.rates.κ)

lemma pullCoeff_smul (s : ℝ) (a g : EAlg.Ten ℝ) :
    pullCoeff (a, s • g) = s • pullCoeff (a,g) := by
  ext i
  simp [pullCoeff]

lemma reveal (b : Scope e n) (k : ℕ) (z : Sky) (u) :
    let x := b.vertex (b.farShift k z) u
    b.receiveCoef (b.farShift k z) u =
      b.bright k • pullCoeff (b.τ.u.uncurry x, flashSrc (b.g x, (b.washed k z u).2)) := by
  intro x
  let w := (b.farShift k z).atTime b.g u
  change pullCoeff (b.τ.u.uncurry x, Sky.src b.g w) = _ • pullCoeff (_, Sky.src b.g
    (w.dilate (ratio b.τ.rates (k*b.P))))
  rw [Sky.src_dilate (Real.exp_pos _), pullCoeff_smul, smul_smul]
  simp [bright, ← Real.exp_add]

end

namespace Reach

variable [RegularityAPI] [Frame.ReadingAPI] (h : b.Reach k y) (p : b.Harbor M)
include h p

lemma fieldSpot (n : Near (𝓝 t) x) :
    Spot .base x (b.τ.u.uncurry ∘ b.vertex (b.farShift k y)) (b.τ.u.uncurry (b.tip t)) :=
  ⟨(h.spot_vertex p n).near.map (p.pod.basic.smooth.at trivial).continuousAt, h.field p n⟩

lemma spot_g (n : Near (𝓝 t) x) :
    Spot .base x (b.g ∘ b.vertex (b.farShift k y)) (b.g (b.tip t)) := by
  have c := h.spot_vertex p n
  have f := (h.fieldSpot p n).post
    (EAlg.Reduced.decode_cd contDiffAt_id)
  rw [show b.g (b.tip t) = b.τ.I (b.tip t) from p.pod.hut.west (p.pod.hut.ki (p.pod.hut.tip t))]
  apply f.congr
  exact ((h.heart p n).and (c.jet 0).cd).mono fun g =>
    (p.west g.1).symm.comp_tendsto g.2.continuousAt

lemma jet_coef (n : Near (𝓝 t) x) :
    AllJetAt .base (b.bright k) (b.receiveCoef (b.farShift k y)) x := by
  have f := h.fieldSpot p n
  obtain ⟨q, ne, w⟩ := h.spot_washed p n
  have reg := p.pod.hut.regular (p.pod.hut.radius (p.pod.hut.tip t))
  have g := ((h.spot_g p n).prod w.snd).post (flashSrc_cd reg.sliced ne)
  have high := ((f.prod g).post pullCoeff_sm.self_of_nhds).jet.const_smul
    (Budget.Bound.refl (b.bright k))
  simp only [mul_one] at high
  exact high.congr (.of_forall (.of_forall (b.reveal k y)))

end Reach

omit [Cal.SiteCore] [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma spot_close {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : Hy (ℝ → F)} {g : ℝ → F}
    (h : ∀ {t} {x : Hy ℝ}, Near (𝓝 t) x → Spot .base x f (g t)) (n : Near (𝓝 t) x) :
    ‖f x - g x‖ ≺ 1 ∧ ‖deriv f x - deriv g x‖ ≺ 1 := by
  have eq : cshadow f = g := funext fun s => (h (.const s)).near.tendsto.limUnder_eq
  have v := tends_cshadow (x := t) (fun x n => (h n).jet)
  rw [eq] at v
  have d := v.fderiv_right (m := 0) (by norm_cast)
  have c := (h n).near.sub (n.map v.contDiffAt.continuousAt)
  have dc := ((tendsto_prod_near (fderiv ℝ f) _).mp d.tendsto x n).sub (n.map d.contDiffAt.continuousAt)
  have dd := dc.clm_apply (.const 1)
  simp only [sub_apply, zero_apply, sub_self, near_nhds_iff, dist_zero_right] at dd c
  exact ⟨c, dd⟩

omit [Gear.Climate] in
lemma Pod.coef_far (p : b.Pod) (k : ℕ) (z : Sky) (t : ℝ) :
    b.receiveCoef (b.farShift k z) (t + k*b.P) = b.receiveCoef z t := by
  change pullCoeff (b.τ.u.uncurry (((b.farShift k z).atTime b.g (t + k*b.P)).1), Sky.src b.g _) =
    pullCoeff (b.τ.u.uncurry ((z.atTime b.g t).1), Sky.src b.g _)
  rw [farShift, ← Int.cast_natCast (R := ℝ) k, p.hut.shift_atTime, Sky.src_shift, p.hut.shift_g]
  have eq (x : V 4) :
      b.τ.u.uncurry (x + tx ((k:ℤ)*b.P) 0) = b.τ.u.uncurry x := by
    simp only [Ground.uncurry, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero, ← zsmul_eq_mul]
    exact congrFun (p.basic.periodic.u.zsmul (k:ℤ) _) _
  exact congrArg (fun a => pullCoeff (a, _)) (eq _)

omit [Cal.SiteCore] [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma real_some (h : x ≲ 1) : ∃ t, Near (𝓝 t) x :=
  let ⟨C, _, c⟩ := h
  exists_near_of_norm_le (C := C) (by simpa using c)

namespace Harbor

variable [RegularityAPI] [Frame.ReadingAPI] (p : b.Harbor M)
include p

lemma coef_bound (hz : z ∈ b.recv) (ny : Near (𝓝 z) y) (hx : Ev (x ≤ y.t)) :
    ‖b.receiveCoef y x‖ ≲ Real.exp ((y.t - x)*b.τ.rates.κ) := by
  have kt := (Reach.sector_valid p).κ
  have nt := ny.map Sky.continuous_t.continuousAt
  let m : Hy ℕ := ⌊(y.t - x) / b.P⌋₊
  have bounds : Ev ((m:ℝ)*b.P ≤ y.t - x ∧ y.t - x < m*b.P + b.P) :=
    hx.mono fun h => ⟨(le_div_iff₀ p.pod.pos).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr h) p.pod.pos.le)),
      by rw [← add_one_mul]; exact (div_lt_iff₀ p.pod.pos).mp (Nat.lt_floor_add_one _)⟩
  obtain ⟨C, _, yc⟩ := nt.bounded
  by_cases late : Near atTop m
  · obtain ⟨t, n⟩ := exists_near_of_norm_le (x := x + m*b.P) (C := C+b.P)
      ((bounds.and yc).mono fun g => abs_le.mpr (by
        have z := abs_lt.mp g.2; constructor <;> linarith [g.1.1, g.1.2, p.pod.pos]))
    have high := Budget.bound_base.mp (Reach.jet_coef ⟨late, _, hz, ny⟩ p n).val
    simp only [p.pod.coef_far] at high
    exact high.trans (.of_le (.of_forall (Real.exp_pos _).le)
      (bounds.mono fun g => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right g.1 kt.le)))
  rw [near_atTop] at late
  obtain ⟨N, h⟩ := not_forall.mp late
  obtain ⟨t, n⟩ := exists_near_of_norm_le (x := x) (C := C + (N+1)*b.P) (by
    filter_upwards [bounds, yc, hx, ev_not.mpr h] with _ bds yc hx h
    have z := abs_lt.mp yc
    have le : (m:ℝ) ≤ N := by exact_mod_cast (lt_of_not_ge h).le
    exact abs_le.mpr (by constructor <;> linarith [mul_le_mul_of_nonneg_right le p.pod.pos.le]))
  have near := (ny.prodMk n).map (p.pod.coef_sm hz (n.le nt hx)).self_of_nhds.continuousAt
  exact (Budget.bound_base.mp (near_cost near)).trans (.of_le (.of_forall zero_le_one)
    (hx.mono fun g => Real.one_le_exp (mul_nonneg (sub_nonneg.mpr g) kt.le)))

lemma tunnel : b.Tunnel M := by
  intro z hz y ny k late
  have h : b.Reach k y := ⟨late, z, hz, ny⟩
  refine ⟨h.far p, h.end_time p, fun g => ?_, fun g => ?_, fun g _ => ?_,
    b.τ.rates.κ, fun x g => ?_, fun a x hx => ?_⟩
  · obtain ⟨_, n⟩ := real_some g
    exact (h.spot_vertex p n).jet
  · obtain ⟨_, n⟩ := real_some g
    exact spot_close (h.spot_vertex p) n
  · obtain ⟨_, n⟩ := real_some g
    exact h.slip_cost p n
  · obtain ⟨_, n⟩ := real_some g
    apply (h.jet_coef p n).mono
    let K := b.τ.rates.κ
    have c : Real.exp (-K*y.t) ≲ 1 := real_cost
      (ny.map ((Real.continuous_exp.comp ((continuous_const (y := -K)).mul Sky.continuous_t)).continuousAt))
    change Real.exp ((k*b.P)*K) ≲[Budget.base] Real.exp (K*(y.t + k*b.P))
    have eq : Ev (Real.exp ((k*b.P)*K) = Real.exp (-K*y.t)*Real.exp (K*(y.t + k*b.P))) :=
      .of_forall (by intro; rw [← Real.exp_add]; congr 1; ring)
    ugrow [eq, c]
  · have kt : 0 < b.τ.rates.κ := (Reach.sector_valid p).κ
    have g := p.coef_bound hz ny (x := x - k*b.P) (hx.mono fun w =>
      sub_le_iff_le_add.mpr w.2)
    have eq : Ev (b.receiveCoef (b.farShift k y) x = b.receiveCoef y (x - k*b.P)) :=
      .of_forall (by intro; rw [← p.pod.coef_far k y, sub_add_cancel])
    refine Bound.trans (.of_ev_eq (eq.mono fun h => congrArg _ h)) ?_
    refine g.trans (.of_at (Real.exp (-a * b.τ.rates.κ)) (hx.mono fun w => ?_))
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add,
      Real.exp_le_exp]
    change _ ≤ _ + _ * (y.t + k*b.P)
    linarith [mul_le_mul_of_nonneg_right w.1 kt.le]

end Harbor

open SmoothBranching.Geometry Branching.Stab.Laser SmoothBranching.Stab.Laser

theorem wavefront [Stage] [Cal.SiteData] [StoryAPI] [LatchAPI] [PaletteAPI]
    [GeometryAPI] [HutAPI] [MacroAPI]
    [Sky.ReadAPI] [Life.LifeAPI] [LawAPI] [StateAPI] [Green.Cold]
    [Green.Dichotomy] [Cal.HeaderFace] [Sheet.BasinAPI] [Calculus]
    [StageAPI] [RegularityAPI] [StationTailAPI] [Sheet.ZoomGentleAPI] [Sheet.LabelAPI]
    [Sheet.RayAPI] [ComoveAPI] [MoldAPI] [Frame.ReadingAPI] [Wedge.ZoomAPI] [StationAPI]
    [EAlg.Reduced.ReducedAPI] [Cross.UniformAPI] [Cross.ProbeAPI] [Dual.Receipt.Register]
    [Propagation] [Ground.RegAPI] [MotionAPI] [TransportAPI] :
    WavefrontAPI where
  wavefront {e n b} h := by
    obtain ⟨_, lo⟩ := h.render.exists_vocal.exists
    obtain ⟨_, v⟩ := lo.exists
    obtain ⟨M, voice, -⟩ := v 1 one_pos
    have p := h.stand
    have r : b.Harbor M := ⟨p.spire h, voice⟩
    have o : b.Organ := ⟨p, Pod.sm_tip voice, p.packed voice⟩
    exact o.wavefront (p.eye voice) r.tunnel

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Scope.wavefront

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
