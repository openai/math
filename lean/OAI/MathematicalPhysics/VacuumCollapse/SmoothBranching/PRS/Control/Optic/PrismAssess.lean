module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.PRSControlTables
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Costs of evaluating exterior histories

Proof of `Optic.EvalAPI`. We first assess single monomials (`assessRow`),
using purity and parity to get the extra gain in the slow fields and the
even part of the wave. The estimates of the whole evaluation follow at once.

We also bound perturbations by a negligible change of the evaluation point,
or in an external parameter of bounded polynomial degree. Finally, the
Plateau bookkeeping (needed to retain bounds at diagonalization).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open Ultra Stab.Laser Stab.Laser.GlobalK
open scoped Real Topology

variable {n m k : ℕ} {w : Theater} {r : Ask} {x y : Hy (Duo Film)}

namespace Assess
open scoped Ultra.Grow

/-! ## The induction predicate -/

def waveCost (n : ℕ) : ℕ := if n = 2 then 3 else n
def evenCost (n : ℕ) : ℕ := if n = 0 then 0 else max 4 (evenUp n)

structure Loop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    Prop where
  continuous : Continuous f
  periodic : Function.Periodic f (2 * π)
  mean : circleMean f = 0

theorem Loop.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : Loop f) (hg : Loop g) : Loop (fun t => f t + g t) :=
  ⟨hf.continuous.add hg.continuous, hf.periodic.add hg.periodic,
    by rw [circleMean_add hf.continuous hg.continuous, hf.mean, hg.mean, zero_add]⟩

structure Rate (w : Theater) (r : Ask) (n : ℕ) (x : Hy (Duo Film)) : Prop where
  slowRow : SlowRow w r x
  roll : Roll w r (fun i => (x i).v)
  loop : Ev (∀ z ∈ w.site.exterior, ∀ i, Loop (fun θ => (x i).v (z, θ)))
  slow : EvenFilm w r (evenUp n) x
  wave : WaveFilm w r (waveCost n) x
  even : WaveEven w r (evenCost n) x

theorem Rate.add (hx : Rate w r n x) (hy : Rate w r n y) : Rate w r n (x + y) :=
  ⟨hx.slowRow.add hy.slowRow, hx.roll.add hy.roll,
    (hx.loop.and hy.loop).mono fun ⟨u, v⟩ z hz i => (u z hz i).add (v z hz i),
    hx.slow.add hy.slow, hx.wave.add hy.wave, hx.even.add hy.even⟩

theorem Rate.congr (hx : Rate w r n x) (e : Ev (x = y)) : Rate w r n y :=
  ⟨hx.slowRow.congr e, hx.roll.congr (e.mono fun h => by rw [h]),
    hx.loop.mp (e.mono fun h => by rw [h]; exact id),
    hx.slow.congr e, hx.wave.congr e, hx.even.congr e⟩

theorem Rate.shiftFilm (hx : Rate w r n x) : ShiftFilm w r n x :=
  ⟨hx.slow, hx.wave.weaken (by unfold waveCost; split <;> omega),
    hx.even.weaken (by unfold evenCost evenUp; split <;> omega)⟩

/-! ## Assessing a row -/

theorem slowZero (hx : SlowRow w r x) : EvenFilm w r 0 x := by
  constructor <;> simp only [pow_zero]
  · exact hx.g.price
  · exact hx.p.toSound.price
  · exact hx.β.toSound.price
  · exact hx.j.toSound.price
  · exact knob_bound_iff.mpr hx.q

theorem slowOdd (hx : Row w r m x) (hm : Odd m) : EvenFilm w r k x := by
  have h : EvenFilm w r k (spin fun i => (x i).v) :=
    ⟨.zero, .zero, .zero, .zero, knob_bound_iff.mpr fun _ => .zero⟩
  exact h.congr ((hx.odd hm).mono fun t => funext fun i => (t i).symm)

theorem waveZero (hx : Row w r m x) : WaveFilm w r 0 x := by
  unfold WaveFilm
  simp only [pow_zero]
  exact hx.v.toSoundFast.price

theorem waveTwo (hx : Row w r m x) (hm : m = 2) : WaveFilm w r k x :=
  PriceFast.zero.congr ((hx.two hm).mono fun t => funext fun i => (t i).symm)

/-- The even part works at *any* cost when the power is odd.
For even power we need the full amplitude to be paid at the indicated rate. -/
theorem evenPart (hx : Row w r m x)
    (hw : ¬Odd m → WaveFilm w r k x)
    (hop : Ev (IsOpen w.site.exterior)) : WaveEven w r k x := by
  let c : ℝ := 1 + (-1) ^ m
  have hc : WaveFilm w r k (c • x) := by
    by_cases hm : Odd m
    · have : c = 0 := by simp [c, hm.neg_one_pow]
      simpa only [this, zero_smul] using (WaveFilm.zero : WaveFilm w r k 0)
    exact (hw hm).smul (.const c)
  obtain ⟨_, h⟩ := hx.v.music
  intro i z θ hz
  refine (hc i z θ hz).change ?_
  filter_upwards [hop, h, hz] with _ ho ht hz'
  filter_upwards [continuousAt_fst (ho.mem_nhds hz')] with ⟨p,t⟩ hp
  change (x i).v (p, t) + (x i).v (p, t + π) = c • (x i).v (p, t)
  show _ = (1 + (-1 : ℝ) ^ m) • _
  rw [add_smul, one_smul]
  exact congrArg ((x i).v (p, t) + ·) ((ht p hp i).parity t)

variable {a : Hy ℝ}

theorem assessRow (hx : Row w r m x) (ha : a ≲[w.scale.sub] w.scale.a ^ k)
    (h : (n ≤ m ∧ m ≤ k) ∨ evenCost n ≤ k)
    (hop : Ev (IsOpen w.site.exterior)) : Rate w r n (a • x) := by
  have h0 : a ≲[w.scale.sub] 1 := by
    simpa only [pow_zero] using ha.trans (power_cost (Nat.zero_le _))
  have h1 : a * w.scale.a ^ 0 ≲[w.scale.sub] w.scale.a ^ k := by
    simpa only [pow_zero, mul_one] using ha
  have hr := hx.smul h0
  have hw := (waveZero hx).rescale h1
  obtain ⟨_, ht⟩ := hr.v.music
  refine ⟨hr.toSlowRow, hr.v.toRoll, ?_, ?_, ?_, evenPart hr ?_ hop⟩
  · exact ht.mono fun t z hz i =>
      ⟨(t z hz i).trig.continuous, (t z hz i).trig.periodic, (t z hz i).mean⟩
  · by_cases hm : Odd m
    · exact slowOdd hr hm
    refine ((slowZero hx.toSlowRow).rescale h1).weaken ?_
    rw [Nat.odd_iff] at hm
    unfold evenCost evenUp at h
    unfold evenUp
    split at h <;> omega
  · by_cases hm : m = 2
    · exact waveTwo hr hm
    refine hw.weaken ?_
    unfold waveCost
    unfold evenCost evenUp at h
    split at h <;> split <;> omega
  · intro hm
    by_cases hm' : m = 2
    · exact waveTwo hr hm'
    refine hw.weaken ?_
    rcases h with h | h
    · rw [Nat.odd_iff] at hm
      unfold evenCost evenUp
      split <;> omega
    · exact h

/-! ## Scalar estimates for evaluation coefficients -/

variable {ω : Scale} {a' : Hy ℝ}

-- A congruence on the moderately bounded scalars.

structure Match (ω : Scale) (x y : Hy ℝ) : Prop where
  left : x ≲[ω.sub] 1
  gap : x - y ≺[ω.poly] 1

namespace Match

variable {u v p q : Hy ℝ}

theorem const (x : ℝ) : Match ω x x :=
  ⟨.const _, by ugrow []⟩

theorem add (h : Match ω u v) (j : Match ω p q) : Match ω (u + p) (v + q) :=
  ⟨h.left.add j.left, Budget.Bound.trans_strict
    (.of_ev_eq (.of_forall (add_sub_add_comm ..))) (h.gap.add j.gap)⟩

theorem mul (h : Match ω u v) (j : Match ω p q) : Match ω (u * p) (v * q) := by
  refine ⟨h.left.mul_left j.left, ?_⟩
  have hq : q ≲[ω.poly] 1 := by ugrow [j.gap, j.left.mono ω.sub_le]
  have e : Ev (u * p - v * q = u * (p - q) + (u - v) * q) := by
    apply Ev.of_forall; intro; ring
  ugrow [e, h.gap, j.gap, h.left.mono ω.sub_le, hq]

theorem pow (h : Match ω u v) (m : ℕ) : Match ω (u ^ m) (v ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact const _
  | succ _ ih => simp only [pow_succ]; exact ih.mul h

theorem poly (h : Match ω u v) {f : ℝ → ℝ} (hf : P1 m f) : Match ω (f u) (f v) := by
  obtain ⟨c, hc⟩ := hf
  simp only [hc]
  generalize m+1 = n
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact const _
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add ((h.pow n).mul (const _))

end Match

theorem smooth_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Hy E} {z : E} {f : E → ℝ} {b : Budget}
    (hf : ContDiffAt ℝ 1 f z) (hx : Near (𝓝 z) x) (h : ‖x - y‖ ≺[b] 1) :
    f x - f y ≺[b] 1 := by
  have hy : Near (𝓝 z) y :=
    hx.trans_dist (near_zero_iff.mpr (by simpa only [dist_eq_norm] using h.strict))
  obtain ⟨K, s, hs, hl⟩ := hf.exists_lipschitzOnWith
  have e : Ev (|f x - f y| ≤ K * ‖x - y‖) := by
    filter_upwards [hx.mem hs, hy.mem hs] with _ hx hy
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hl.dist_le_mul x hx y hy
  ugrow [e, h]

theorem log_match (ha : ω.a - a' ≺[ω.poly] 1) :
    Match ω (Real.log ω.a) (Real.log a') := by
  constructor
  · have e : Ev (Real.log ω.a = (-1/4 : ℝ) * Real.log ω.K) :=
      ω.K_pos.mono fun h => Real.log_rpow h _
    exact .trans (.of_ev_eq e) (.mul_left (.const _) (ω.log_slim.1.mono ω.slim_le))
  · have hr : ‖1 - a' / ω.a‖ ≺[ω.poly] 1 := by
      have e : Ev (1 - a' / ω.a = (ω.a - a') / ω.a) :=
        ω.a_pos.mono fun h => by rw [sub_div, div_self h.ne']
      ugrow [e, ha, ω.a_poly]
    have t := smooth_gap (Real.contDiffAt_log.mpr one_ne_zero) (Near.const 1) hr
    have hap : Ev (a' ≠ 0) := by ugrow [ha, ω.a_poly]
    refine Budget.Bound.trans_strict (.of_ev_eq ?_) t
    filter_upwards [hap, ω.a_pos] with _ hp h
    rw [Real.log_div hp h.ne', Real.log_one, zero_sub, neg_sub]

theorem negligible_power (ha : a ≺[ω.poly] 1) (k : ℕ) :
    a ≲[ω.sub] ω.a ^ k := by
  have ht : 1 ≲[ω.poly] ω.a ^ k := by
    simpa only [one_pow] using ω.a_poly.2.pow k
  exact ((ha.trans_bound ht).antitone ω.sub_le).bound

/-! ## Assessing the history -/

theorem assess {u : Hist (Duo Film)}
    (hu : Shift w r n @u) (hop : Ev (IsOpen w.site.exterior)) :
    Rate w r n (u w.scale.a) := by
  induction hu with
  | zero =>
    have h := assessRow (w := w) (r := r) (n := n) (m := n) (k := n)
      Row.zero (a := w.scale.a ^ n) .rfl (.inl ⟨le_rfl, le_rfl⟩) hop
    exact h.congr (.of_forall (smul_zero _))
  | @mono m d p f hm hp hf =>
    have t : w.scale.a - w.scale.a ≺[w.scale.poly] 1 := by ugrow []
    have ha := Budget.Bound.mul_right (.refl (w.scale.a ^ m)) ((log_match t).poly hp).left
    exact (assessRow hf ha (.inl ⟨hm, le_rfl⟩) hop).congr (.of_forall (mul_smul ..))
  | add _ _ i j => exact i.add j
  | congr _ e i => exact i.congr (e.mono fun h => congrFun h _)

theorem level {Γ : Hy WaveFn} {bg : Hist Film} {u : Hist (Duo Film)}
    (hu : Form w r Γ bg u) (hop : Ev (IsOpen w.site.exterior)) :
    Level w r Γ (u w.scale.a) := by
  have h := assess hu.u_shift hop
  refine ⟨h.slowRow, h.roll,
    h.loop.mono fun t z hz i => ⟨(t z hz i).periodic, (t z hz i).mean⟩,
    ?_, ?_, ?_, h.even⟩
  · split
    · rename_i hr
      exact (assess (hu.active hr) hop).slow.weaken (by split <;> decide)
    · exact h.slow
  · exact fun hr => (assess (hu.start hr) hop).wave
  · exact fun hr => (assess (hu.active hr) hop).wave.weaken (by split <;> decide)

theorem eval_subst {u : Hist (Duo Film)}
    (hu : Shift w r n @u) (ha : w.scale.a - a' ≺[w.scale.poly] 1)
    (k : ℕ) (hop : Ev (IsOpen w.site.exterior)) :
    ShiftFilm w r k (u w.scale.a - u a') := by
  induction hu with
  | zero => exact ShiftFilm.zero.congr (.of_forall (sub_self _).symm)
  | @mono m d p f _ hp hf =>
    have h : Match w.scale w.scale.a a' := ⟨w.scale.a_sub.bound, ha⟩
    have ht := negligible_power ((h.pow m).mul ((log_match ha).poly hp)).gap (evenCost k)
    refine (assessRow hf ht (.inr le_rfl) hop).shiftFilm.congr (.of_forall ?_)
    intro
    simp only [sub_smul, mul_smul]
  | add _ _ i j => exact (i.add j).congr (.of_forall (add_sub_add_comm ..).symm)
  | congr _ e i => exact i.congr (e.mono fun h => by dsimp; rw [h])

/-! ## Perturbing interpolation weights -/

theorem tiny (hx : ShiftFilm w r 0 x) (ha : a ≺[w.scale.poly] 1) (k : ℕ) :
    ShiftFilm w r k (a • x) := by
  have t (n : ℕ) : a * w.scale.a ^ 0 ≲[w.scale.sub] w.scale.a ^ n := by
    simpa only [pow_zero, mul_one] using negligible_power ha n
  exact ⟨hx.slow.rescale (t _), hx.wave.rescale (t _), hx.even.rescale (t _)⟩

theorem sum {ι : Type*} {f : Hy (ι → Duo Film)} (s : Finset ι)
    (h : ∀ i, ShiftFilm w r k (f i)) : ShiftFilm w r k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (ShiftFilm.zero : ShiftFilm w r k 0)
  | @insert _ _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _).add ih

local notation "G" => Bool → ℝ

theorem weave {g : Grid G} {u : Hy (G → ℝ → Film)}
    (hr : Ev (g.Reps u)) (hu : ∀ i, Shift w .run 1 (twice (u (g.node i))))
    {d e : Hy G} (hd : ‖d‖ ≲ 1) (de : ‖d - e‖ ≺[w.scale.poly] 1)
    (k : ℕ) (hop : Ev (IsOpen w.site.exterior)) :
    ShiftFilm w .run k (fun _ => u d w.scale.a - u e w.scale.a) := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hd
  obtain ⟨z, hz⟩ := exists_near_of_norm_le (x := d) (C := C) (by simpa only [abs_norm] using hC)
  let f : Hy (g.Idx → Duo Film) :=
    fun i => (g.wt i d - g.wt i e) • twice (u (g.node i)) w.scale.a
  have h (i : g.Idx) : ShiftFilm w .run k (f i) :=
    tiny ((assess (hu i) hop).shiftFilm.weaken (by decide))
      (smooth_gap ((g.wt_smooth i).of_le (by simp)).contDiffAt hz de) k
  refine (sum (f := f) Finset.univ h).congr ?_
  filter_upwards [hr] with _ h
  dsimp only [f]
  rw [← h d, ← h e]
  funext b
  simp only [Grid.mix, twice, Finset.sum_apply, Pi.smul_apply, sub_smul, Pi.sub_apply,
    Finset.sum_sub_distrib]

/-! ## Plateau arguments

The assertions combine internal conditions, jet bounds and sub-growth
comparisons (see `Control.Tables`). In `Roll` we also have a universal
quantifier over standard positive widths, but we can restrict to positive
rational widths. The `mk_iff` lemmas let us split conjuncts.
-/

attribute [mk_iff iffSound] Sound
attribute [mk_iff iffSoundFast] SoundFast
attribute [mk_iff iffWide] Wide
attribute [mk_iff iffTape] Tape
attribute [mk_iff iffPhase] Phase
attribute [mk_iff iffRoll] Roll
attribute [mk_iff iffSlowRow] SlowRow
attribute [mk_iff iffEvenFilm] EvenFilm
attribute [mk_iff iffShiftFilm] ShiftFilm
attribute [mk_iff iffLevel] Level

variable (w r)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Cyl

local notation "SlowFn" => Duo (V 4 → E)
local notation "FastFn" => Duo (V 4 × ℝ → E)

theorem price (Ω : Hy (Set (V 4))) (a : Hy ℝ) : Plateau (Price (E := E) w r Ω a) := by
  apply Plateau.countable
  intro b
  apply Plateau.all
  refine Plateau.ev_imp (fun z : SlowFn × V 4 => z.2 ∈ Ω) ?_
  exact Plateau.jet w.scale (fun z : SlowFn × V 4 => a * w.site.weight r.z z.2)
    (fun z y => z.1 b (rad z.2 • y)) (fun z => dir z.2)

theorem sound (Ω : Hy (Set (V 4))) : Plateau (Sound (E := E) w r Ω) := by
  apply Plateau.via (iffSound w r Ω)
  apply Plateau.and
  · exact Plateau.ev (Twist w.site r.z Ω)
  apply Plateau.and
  · exact Plateau.ev fun f : SlowFn => ∀ x ∈ Ω, x ∉ r.cue.shape → ∀ b, f b x = 0
  · have h := price (E := E) w r Ω 1
    unfold Price at h
    simpa only [one_mul] using h

theorem priceFast (Ω : Hy (Set (V 4))) (a : Hy ℝ) : Plateau (PriceFast (E := E) w r Ω a) := by
  apply Plateau.countable
  intro b
  apply Plateau.all
  apply Plateau.all
  refine Plateau.ev_imp (fun z : (FastFn × V 4) × ℝ => z.1.2 ∈ Ω) ?_
  exact Plateau.jet w.scale (fun z : (FastFn × V 4) × ℝ => a * w.site.weight r.z z.1.2)
    (fun z y => z.1.1 b (rad z.1.2 • y.1, y.2)) (fun z => (dir z.1.2, z.2))

theorem soundFast (Ω : Hy (Set (V 4))) : Plateau (SoundFast (E := E) w r Ω) := by
  apply Plateau.via (iffSoundFast w r Ω)
  apply Plateau.and
  · exact Plateau.ev fun f : FastFn =>
      ∀ θ, Twist w.site r.z Ω (fun b x => f b (x, θ))
  apply Plateau.and
  · exact Plateau.ev fun f : FastFn => ∀ x ∈ Ω, x ∉ r.cue.shape → ∀ b θ, f b (x, θ) = 0
  · have h := priceFast (E := E) w r Ω 1
    unfold PriceFast at h
    simpa only [one_mul] using h

theorem wide : Plateau (Wide (E := E) w r) :=
  Plateau.via (iffWide w r) <| (sound w r X).and (Plateau.ev fun f : SlowFn => ∀ b, f b 0 = 0)

theorem tape : Plateau (Tape (E := E) w r) :=
  Plateau.via (iffTape w r) <| (wide w r).and
    (Plateau.ev fun f : SlowFn => ∀ x ∈ w.settle.reserve r.pin, ∀ b, f b x = 0)

theorem phase : Plateau (Phase w r) :=
  Plateau.via (iffPhase w r) <| (sound w r _).and
    (Plateau.ev fun f : Duo (V 4 → ℝ) =>
      ∀ x ∈ w.site.exterior, x ∉ w.site.surround → ∀ b, f b x = 0)

-- The Roll condition of support on any standard width.

def lane (s : Site) (d : ℝ) (f : FastFn) : Prop :=
  ∀ x ∈ s.exterior, x ∉ s.beam d →
    ∀ᶠ y in 𝓝 x, ∀ b θ, f b (y, θ) = 0

omit [NormedSpace ℝ E] in
theorem narrow :
    Plateau (fun f : Hy FastFn => ∀ d, 0 < d → Ev (lane w.site d f)) := by
  have h : Plateau (fun f : Hy FastFn => ∀ q : ℚ, (0 : ℝ) < q → Ev (lane w.site q f)) :=
    Plateau.countable fun q => Plateau.countable fun _ => Plateau.ev (lane w.site q)
  apply h.congr
  intro f
  refine ⟨fun t d hd => ?_, fun t q => t q⟩
  obtain ⟨q, hq, hqd⟩ := exists_rat_btwn hd
  refine (t q hq).mono fun hl x hx hn => hl x hx fun hb => hn ?_
  obtain ⟨_, b, y, i, l, ho, e, hlt, ha⟩ := hb
  exact ⟨hx, b, y, i, l, ho, e, hlt.trans hqd, ha⟩

theorem roll : Plateau (Roll (E := E) w r) := by
  apply Plateau.via (iffRoll w r)
  apply Plateau.and
  · exact soundFast w r _
  apply Plateau.and
  · exact narrow w
  apply Plateau.countable
  intro b
  apply Plateau.countable
  intro c
  apply Plateau.all
  apply Plateau.all
  apply Plateau.all
  let Probe := ((FastFn × UnitID) × V 4) × ℝ
  refine Plateau.ev_imp (fun z : Probe => putAt c z.1.2 ∈ w.site.exterior ∧
    ∃ l, w.site.way.On c z.1.1.2 l z.1.2) ?_
  exact Plateau.jet w.scale
    (fun z : Probe => w.site.weight r.z (putAt c z.1.2) * fading (z.1.1.2.age (z.1.2 0)))
    (fun z v => z.1.1.1 b (rad (putAt c z.1.2) • v.1, v.2))
    (fun z => (dir (putAt c z.1.2), z.2))

theorem faint : Plateau (Faint (E := E) w r) :=
  Plateau.countable fun _ => price w r X _

theorem slowRow : Plateau (SlowRow w r) := by
  apply Plateau.via (iffSlowRow w r)
  apply Plateau.and
  · exact (sound w r _).pull fun f : Duo Film => fun i => (f i).g
  apply Plateau.and
  · exact (phase w r).pull fun f : Duo Film => fun i => (f i).p
  apply Plateau.and
  · exact (tape w r).pull fun f : Duo Film => fun i => (f i).β
  apply Plateau.and
  · exact (tape w r).pull fun f : Duo Film => fun i => (f i).j
  apply Plateau.and
  · exact Plateau.countable fun i =>
      Plateau.sub_bound w.scale (fun f : Duo Film => (f i).q) (fun _ => 1)
  apply Plateau.and
  · exact Plateau.countable fun _ => Plateau.ev (fun f : Duo Film => ∀ i, (f i).β = 0)
  apply Plateau.and
  · exact Plateau.countable fun _ => (faint w r).pull fun f : Duo Film => fun i => (f i).j
  · exact Plateau.countable fun _ => Plateau.ev (fun f : Duo Film => ∀ i, (f i).q = 0)

theorem evenFilm (n : ℕ) : Plateau (EvenFilm w r n) := by
  apply Plateau.via (iffEvenFilm w r n)
  apply Plateau.and
  · exact (price w r _ _).pull fun f : Duo Film => fun i => (f i).g
  apply Plateau.and
  · exact (price w r _ _).pull fun f : Duo Film => fun i => (f i).p
  apply Plateau.and
  · exact (price w r _ _).pull fun f : Duo Film => fun i => (f i).β
  apply Plateau.and
  · exact (price w r _ _).pull fun f : Duo Film => fun i => (f i).j
  · exact Plateau.sub_bound w.scale (fun f => ‖knob f‖) (fun _ => w.scale.a ^ n)

theorem waveFilm (n : ℕ) : Plateau (WaveFilm w r n) :=
  (priceFast w r _ _).pull fun f : Duo Film => fun i => (f i).v

theorem waveEven (n : ℕ) : Plateau (WaveEven w r n) :=
  (priceFast w r _ _).pull fun f : Duo Film => fun i z => (f i).v z + (f i).v (z.1, z.2 + π)

theorem shiftFilm (n : ℕ) : Plateau (ShiftFilm w r n) :=
  Plateau.via (iffShiftFilm w r n) <| (evenFilm w r _).and ((waveFilm w r n).and (waveEven w r _))

theorem plateau : Plateau (fun p : Hy (WaveFn × Duo Film) => Level w r p.1 p.2) := by
  simp only [iffLevel]
  apply Plateau.and
  · exact (slowRow w r).pull Prod.snd
  apply Plateau.and
  · exact (roll w r).pull fun p : WaveFn × Duo Film => fun i => (p.2 i).v
  apply Plateau.and
  · exact Plateau.ev (fun p : WaveFn × Duo Film => ∀ x ∈ w.site.exterior, ∀ i,
      Function.Periodic (fun θ => (p.2 i).v (x, θ)) (2*π) ∧
      circleMean (fun θ => (p.2 i).v (x, θ)) = 0)
  apply Plateau.and
  · exact (evenFilm w r _).pull Prod.snd
  apply Plateau.and
  · exact Plateau.countable fun _ =>
      (waveFilm w r _).pull fun p : WaveFn × Duo Film => p.2 - kick p.1 w.scale.a
  apply Plateau.and
  · exact Plateau.countable fun _ => (waveFilm w r _).pull Prod.snd
  · exact (waveEven w r _).pull Prod.snd

end Assess

public theorem makeEval : EvalAPI where
  eval hu hop := (Assess.assess hu hop).shiftFilm
  level := Assess.level
  eval_subst hu _ ha := Assess.eval_subst hu ha
  weave hr hx _ _ hd _ de := Assess.weave hr hx hd de
  plateau_shiftFilm := Assess.shiftFilm
  plateau_level := Assess.plateau

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Optic.makeEval

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
