module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutPress
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

/-!
# The scaling variation

This supplies the slow station correction used by the coupled iteration
now including the change of vertical scale. Here we combine two responses
at station: one to the small force and one to pure scaling. For the second
we must introduce a *variable* multiplier (the local rate of change in
scale). We do not want a time-history localization estimate for the
station inverse itself. Instead, after multiplying both a solution and
its regular part we freeze the rate. Soft (not past-monotone) envelopes
for the forward map give a small error with exactly the right split
structure.

* A `Kick.Pair` is a direction together with an approximate response
  at a draft. Both have the regular part specified.
* We can make these pairs by solving at station and using the mixed
  Taylor estimates. They are stable to sums and small perturbations.
* Given the station scaling solution we stretch it with a variable
  multiplier. For **each** frozen time we still have a pair with the
  right bounds (using an auxiliary soft envelope). Only the message
  component of the pair depends on the freeze.

See Prescale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.Kick

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Wedge Function Filter Topology
open scoped Accelerate FastAdditive

open scoped Dominance EvRW

variable [Epoch]

/-! ## Acceleration, regular part of acceleration, macro response -/

abbrev Triple := TenF × TenF × TenF

/-- Velocity in the three components of interest. -/
def vel [Cur] (x d : Sample) : Triple :=
  (x.1.dacc d.1, vPart x d, x.1.dlab d.1)

/-- Output control at the indicated price. -/
structure Output (S : Spool) (w : ℋ (ℝ → ℝ)) (o : ℋ Triple) : Prop where
  acc : Splits K.g S.slow kAcc (nTail - 1) w o.1 o.2.1
  read {z : ℋ (X 4)} : Sky z → K.g.Dom (o.2.2 z) (w (z 0))

variable {S : Spool} {u v w : ℋ (ℝ → ℝ)} {o p : ℋ Triple} {x d e : ℋ Sample}

theorem Output.mono (h : Output S u o)
    (h' : ∀ t : ℋ ℝ, K.g.Dom (u t) (v t)) : Output S v o :=
  ⟨h.acc.mono h', fun hz => (h.read hz).trans (h' _)⟩

theorem Output.add (h : Output S w o) (h' : Output S w p) : Output S w (o + p) :=
  ⟨h.acc.add h'.acc, fun hz => (h.read hz).add (h'.read hz)⟩

theorem Output.sub (h : Output S w o) (h' : Output S w p) : Output S w (o - p) :=
  ⟨h.acc.sub h'.acc, fun hz => (h.read hz).sub (h'.read hz)⟩

theorem Output.smul (h : Output S w o) (c : ℋ ℝ) : Output S (fun t => c * w t) (c • o) :=
  ⟨h.acc.const_smul c, fun hz => Gauge.Dom.refl.smul (h.read hz)⟩

theorem vel_smul [Cur] (x d : Sample) (c : ℝ) : vel x (c • d) = c • vel x d :=
  Prod.ext (dacc_scale ..) (Prod.ext (changeAt_scale accPart ..) (dlab_scale ..))

section

variable [Climate] [Ladder]

omit [Ladder] in
theorem zero_germs (ok : S.Ok)
    (hf : ∀ z : ℋ (X 4), Ev (z ∈ S.slow.wedge) → Ev (o.1 =ᶠ[𝓝 z] 0))
    (hr : ∀ z : ℋ (X 4), Ev (z ∈ S.slow.zone) → Ev (o.2.1 =ᶠ[𝓝 z] 0))
    (hm : ∀ z : ℋ (X 4), Sky z → Ev (o.2.2 z = 0)) : Output S w o := by
  have good := ok.good Climate.rim
  refine ⟨?_, fun hz => Gauge.Dom.zero.congr (by evt [hm _ hz] with h; exact h.symm)⟩
  have base : Splits K.g S.slow kAcc (nTail - 1) w 0 o.2.1 := by
    have h : S.Force 0 0 := Split.zero
    refine (Split.replace h good
      (fun z hz => Gauge.Sym.zero.congr (hr z hz)) ?_).mono ?_
    · refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
      evt [hr z (by evt [hz] with h; exact h.1)] with h
      exact h.self_of_nhds.symm
    · intro t
      simp only [Pi.zero_apply, zero_mul]
      exact .zero
  apply base.congr good
  · refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    evt [hf z hz] with h
    exact h.self_of_nhds.symm
  · exact fun z hz => (UCAt.const 0).congr (hf z hz)
  · exact fun z hz => (UCAt.const 0).congr (hf z (by evt [hz] with h; exact h.1))

theorem add_vel (hx : Base S x)
    (hd : Charge S u d) (he : Charge S v e) :
    Output S w (vel x (d + e) - (vel x d + vel x e)) := by
  apply zero_germs hx.ok
  · intro z hz
    evt [dacc_add hx hd he hz] with eqn
    filter_upwards [eqn] with _ h
    exact sub_eq_zero.mpr h
  · intro z hz
    evt [vPart_add hx hd he hz] with eqn
    filter_upwards [eqn] with _ h
    exact sub_eq_zero.mpr h
  · intro z hz
    evt [dlab_add hx hd he hz] with eqn
    exact sub_eq_zero.mpr eqn.self_of_nhds

theorem bound_vel (hx : Base S x) (hd : Charge S w d) :
    Output S w (vel x d) := by
  have h : Segment S 0.60 x x := ⟨hx, le_rfl, by simp only [sub_self]; exact Tiny.zero⟩
  exact ⟨h.acc hd .slope, fun hz => (h.test hd hz .slope).val⟩

theorem vel_turn (hx : Base S x) (hd : Charge S w d) :
    Output S (fun t => w t * ε (0.60 - 0.001)) (vel x d - vel stationary d) :=
  ⟨hx.segment.acc hd .turn, fun hz => (hx.segment.test hd hz .turn).val⟩

end

/-! ## Approximate-response pairs -/

/-- Approximate inverse graph point. Direction `d` and predicted output `o` are
controlled with tiny loss. Comparing `o` with the actual velocity we must gain
half a power of `H`. -/
structure Pair (S : Spool) (x : ℋ Sample) (w : ℋ (ℝ → ℝ)) (d : ℋ Sample) (o : ℋ Triple) :
    Prop where
  tiny : Tiny S (fun t => H.val ^ (0.0005 : ℝ) * w t) d
  bound : Output S (fun t => H.val ^ (0.0005 : ℝ) * w t) o
  error : Output S (fun t => H.val ^ (-0.5 : ℝ) * w t) (vel x d - o)

theorem pos (a : ℝ) : Ev (0 < H.val ^ a) := Ev.all (Real.rpow_pos_of_pos H.pos _)

namespace Pair

theorem mono (h : Pair S x u d o) (hi : ∀ t : ℋ ℝ, K.g.Dom (u t) (v t)) :
    Pair S x v d o :=
  ⟨Tiny.mono h.tiny (fun t => Gauge.Dom.refl.mul (hi t)),
    h.bound.mono (fun t => Gauge.Dom.refl.mul (hi t)),
    h.error.mono (fun t => Gauge.Dom.refl.mul (hi t))⟩

theorem smul (h : Pair S x u d o) (c : ℋ ℝ) :
    Pair S x (fun t => c * u t) (c • d) (c • o) where
  tiny := Tiny.mono (Tiny.smul h.tiny c) (by intro; dominance only)
  bound := (h.bound.smul c).mono (by intro; dominance only)
  error := by
    simp only [vel_smul, ← smul_sub]
    exact (h.error.smul c).mono (by intro; dominance only)

theorem billed (h : Pair S x w d o) (hw : K.g.SoftEnv w) :
    Charge S (fun t => H.val ^ (0.001 : ℝ) * w t) d :=
  ⟨hw.const_mul (pos _), Tiny.mono h.tiny (by intro; unfold trimSmall; dominance only)⟩

variable [Climate] [Ladder]

theorem add (h : Pair S x w d o) (h' : Pair S x w e p) (hw : K.g.SoftEnv w)
    (hx : Base S x) : Pair S x w (d + e) (o + p) := by
  refine ⟨Tiny.add h.tiny h'.tiny, h.bound.add h'.bound, ?_⟩
  have out := (add_vel hx (h.billed hw) (h'.billed hw)).add (h.error.add h'.error)
  have id (a b c f g : Triple) : a - (b + c) + (b - f + (c - g)) = a - (f + g) := by abel
  simpa only [id] using out

theorem of_small (hx : Base S x) (hw : K.g.SoftEnv w)
    (hd : Tiny S (fun t => H.val ^ (-0.55 : ℝ) * w t) d)
    (ho : Output S (fun t => H.val ^ (-0.55 : ℝ) * w t) o) :
    Pair S x w d o where
  tiny := Tiny.mono hd (by intro; dominance only)
  bound := ho.mono (by intro; dominance only)
  error :=
    ((bound_vel hx (charge (hw.const_mul (pos _)) hd)).mono
      (by intro; unfold ε; dominance only)).sub (ho.mono (by intro; dominance only))

end Pair

/-! ## Solving at station and taking the pair to the actual draft -/

section

variable [Climate] [Ladder]

/-- Station solution of a force, at small-enough loss, yields a pair at the new
base with that same force (not merely some representative agreeing on the wedge). -/
theorem at_station (hx : Base S x) (hw : K.g.SoftEnv w)
    {f : ℋ TenF} (hf : S.Force w f)
    (hd : Tiny S (fun t => H.val ^ (0.0003 : ℝ) * w t) d)
    (he : Ev (Set.EqOn (still.dacc d.1) f (drum 100).wedge)) :
    Pair S x w d (f, (vel stationary d).2) := by
  have bill := charge (hw.const_mul (pos _)) hd
  have out := bound_vel (base_stationary hx.ok) bill
  -- Replacing the dacc by f makes a zero-priced error.
  have drop (u : ℋ (ℝ → ℝ)) :
      Output S u (vel stationary d - (f, (vel stationary d).2)) := by
    obtain ⟨_, hf⟩ := hf
    have id (a : Triple) (b : TenF) : a - (b, a.2) = (a.1 - b, 0, 0) :=
      Prod.ext rfl (sub_self _)
    simp only [id]
    refine ⟨?_, fun _ => .zero⟩
    have sub := out.acc.sub (hf.mono (by intro; unfold ε; dominance only))
    refine Splits.zero.congr (hx.ok.good Climate.rim) ?_
      (fun z => (sub z).uc) (fun z => (sub z).smooth)
    evt [he] with h
    exact fun z hz => (sub_eq_zero.mpr (h hz)).symm
  constructor
  · exact Tiny.mono hd (by intro; dominance only)
  · have a := out.sub (drop _)
    simp only [sub_sub_cancel] at a
    exact a.mono (by intro; unfold ε; dominance only)
  · have a := (vel_turn hx bill).add (drop _)
    simp only [sub_add_sub_cancel] at a
    exact a.mono (by intro; unfold ε; dominance only)

/-- Lift a force with zero message. -/
theorem force_pair (inv : Inversion) (hx : Base S x) (hw : K.g.StepEnv w)
    {f : ℋ TenF} (hf : S.Force w f) :
    ∃ d : ℋ Sample, ∃ p : ℋ (TenF × TenF),
      Pair S x w d (f, p) ∧ Ev (d.1.msg = 0) := by
  obtain ⟨a, ⟨B, ha⟩, hm, -, he, -⟩ := inv.right hx.ok hw hf
  exact ⟨(a, B), _, at_station hx hw.soft hf
    (ha.mono (by intro; unfold slowLoss; dominance only)) he, hm⟩

def Orbit (y : ℋ (Aug.Run cfg ℝ)) : Prop :=
  Ev (station.orbit.LinOrbit (.ofProfile station.profile) y)

/-- Lift station message itself with zero force. Macro prediction is known
from `Orbit`. -/
theorem profile_pair (inv : Inversion) (hx : Base S x) :
    ∃ e : ℋ Sample, ∃ p : ℋ (TenF × TenF),
      Pair S x 1 e (0, p) ∧ Ev (e.1.msg = still.msg) ∧
      ∀ y : ℋ (Aug.Run cfg ℝ), Orbit y → ∀ z : ℋ (X 4), Sky z →
        Ev (p.2 z = y.g z) := by
  -- Start with any direction with the right message (here, the station
  -- itself) and cancel its dacc with a station solve.
  have base := base_stationary hx.ok
  have h := base.tiny
  have hf := (bound_vel base (charge .one h)).acc.split
  have size : TraceSize S (-0.0003) stationary :=
    Tiny.mono h (by intro; simp only [ε, Pi.one_apply]; dominance only)
  obtain ⟨v, _, ht, hm⟩ := station_correct inv hx.ok (b := -0.0001) (by norm_num)
    size Climate.fw.periodic (hf.mono (by intro; simp only [ε, Pi.one_apply]; dominance only))
  refine ⟨_, _, at_station hx .one Split.zero
    (by simpa only [ε, neg_neg, Pi.one_apply, mul_one] using! ht.tiny) ht.solved,
    hm, ?_⟩
  intro y hy z hz
  have read := ht.read inv hx.ok hm (Climate.valid.mono fun h => h.profile) hy
  evt [read, hz.station] with eqn loc
  exact eqn (mem_of_mem_nhds loc)

end

/-! ## The soft envelope -/

def cap [Cur] (t r : ℝ) := min H.val (1 + |r - t|)

theorem cap_one [Cur] (t r : ℝ) : 1 ≤ cap t r :=
  le_min H.one_lt.le (le_add_of_nonneg_right (abs_nonneg _))

theorem cap_dom (t r z : ℋ ℝ) :
    K.g.Dom (cap t r) (cap t z * (1 + |r - z|)) := by
  apply Gauge.Dom.of_le
  evt []
  rw [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le (cap_one t r))]
  refine le_trans ?_ (le_abs_self _)
  calc
    cap t r ≤ cap t z + |r - z| := by
      rw [← sub_le_iff_le_add]
      exact le_min ((sub_le_self _ (abs_nonneg _)).trans (min_le_left ..))
        (by linarith only [abs_sub_le r z t, show cap t r ≤ 1 + |r - t| from min_le_right ..])
    _ ≤ _ := by
      rw [mul_add, mul_one]
      gcongr
      exact le_mul_of_one_le_left (abs_nonneg _) (cap_one ..)

theorem cap_soft (t : ℋ ℝ) : K.g.SoftEnv (cap t) where
  pos := Ev.all fun r => zero_lt_one.trans_le (cap_one t r)
  bounded := Ev.all fun _ => ⟨H.val, fun _ _ => min_le_left ..⟩
  near {z r} h := by
    have hd := (Gauge.Dom.total _ _).resolve_left h
    exact (cap_dom t r z).trans (by dominance only [hd])
  power := by
    use 1
    intro z r h
    exact (cap_dom t r z).congr_right (by
      evt [h] with h
      rw [pow_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), add_sub_assoc])

/-- `cap` grows linearly (until saturated) away from the frozen time `t`;
`max` allows either `w r` or `w t` alongside. -/
def cover [Cur] (w : ℝ → ℝ) (t r : ℝ) :=
  w (max r t) * cap t r

theorem cover_soft (hw : K.g.StepEnv w) (t : ℋ ℝ) : K.g.SoftEnv (cover w t) := by
  have step : K.g.StepEnv (fun r => w (max r t)) := by
    exact {
      pos := by evt [hw.pos] with h; exact fun r => h _
      near := fun h => hw.near fun he => h (he.mono (Ev.all (abs_max_sub_max_le_abs ..)))
      past := fun h => hw.past (by evt [h] with h; gcongr)
    }
  exact step.soft.mul (cap_soft t)

theorem cover_at [Cur] (w : ℝ → ℝ) (t : ℝ) : cover w t t = w t := by
  simp [cover, cap, H.one_lt.le]

theorem covered (hw : K.g.StepEnv w) (t r : ℋ ℝ) {z : ℋ ℝ}
    (hz : Ev (z ≤ max r t)) : K.g.Dom (w z) (cover w t r) := by
  have h : K.g.Dom (1 : ℋ ℝ) (cap t r) :=
    .of_le (by evt []; rw [norm_one]; exact (cap_one t r).trans (le_abs_self _))
  unfold cover
  dominance only [hw.past hz, h]

/-! ## Freezing slow variation -/

/-- A step envelope `w` and a slowly drifting scale rate `s` of that size. -/
structure Variation (S : Spool) (w s : ℋ (ℝ → ℝ)) : Prop where
  step : K.g.StepEnv w
  val (t : ℋ ℝ) : K.g.Dom (s t) (w t)
  drift (t : ℋ ℝ) : K.g.Drift ⊤ s t (fun _ => S.R) (H.val ^ (-1 : ℝ) * w t)

abbrev SoftSymbol (S : Spool) (w s : ℋ (ℝ → ℝ)) :=
  ∀ t : ℋ ℝ, K.g.Sym ⊤ s t (fun _ => S.R) (w t)

variable {s : ℋ (ℝ → ℝ)}

namespace Variation

variable (h : Variation S w s)
include h

/-- After freezing at `t`, price the variation of `s` at a gain in `cover w t`:
use direct estimates in the saturated case, MVT otherwise. -/
theorem freeze [Ladder] (ok : S.Ok) (t : ℋ ℝ) :
    SoftSymbol S (fun r => H.val ^ (-0.9 : ℝ) * cover w t r) (fun r => s r - s t) := by
  intro r
  have hs := covered h.step t r (Ev.all (le_max_left ..))
  refine (((h.drift r).sub (.const (s t))).mono (by dominance only [hs])).sym ?_
  rcases Ev.or_iff.mp (Ev.all (le_total H.val (1 + |r - t|))) with hfar | hnear
  · have bd := ((h.val r).trans (h.step.past (Ev.all (le_max_left r t)))).sub
      ((h.val t).trans (h.step.past (Ev.all (le_max_right r t))))
    have eqn : Ev (cap t r = H.val) := by evt [hfar] with h; exact min_eq_left h
    unfold cover
    evrw [eqn]
    exact bd.trans (by dominance! only)
  · have dist : K.g.Dom (r - t) (cap t r) := by
      apply Gauge.Dom.of_le
      evt [hnear] with h
      rw [Real.norm_eq_abs, cap, min_eq_right h]
      exact (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)
    have along (z : ℋ ℝ) (hz : Ev (z ∈ _root_.segment ℝ t r)) :=
      h.step.past (s := z) (t := max r t) (by
        evt [hz] with hz
        rw [segment_eq_uIcc, Set.uIcc_comm] at hz
        exact hz.2)
    have bd := Gauge.drift_segment (x := t) (y := r)
      (fun z hz => ((h.drift z).mono (Gauge.Dom.refl.mul (along z hz))).lower le_top)
      (fun _ => ok.rate.mul dist)
    unfold cover
    unfold RSolver σSolver at bd
    dominance only [bd]

end Variation

/-! ## Stretching directions and responses -/

def stretch (s : ℝ → ℝ) (f : TenF) (z : X 4) := s (z 0) • f z

/-- Scale a direction by a function of time, with message replaced. -/
def swing (s : ℝ → ℝ) (msg : Source.Profile) (d : Sample) : Sample :=
  ((((fun t => s t • d.1.frame t), stretch s d.1.rem), msg), stretch s d.2)

/-- Scale the predicted response similarly. -/
def swell (s : ℝ → ℝ) (p : Triple) : Triple :=
  (stretch s p.1, stretch s p.2.1, stretch s p.2.2)

theorem swing_diff (s : ℝ → ℝ) (msg : Source.Profile) (d : Sample) (c : ℝ) :
    swing s msg d - c • d = swing (fun t => s t - c) (msg - c • d.1.msg) d :=
  Prod.ext (Prod.ext (Prod.ext (funext fun _ => (sub_smul ..).symm)
    (funext fun _ => (sub_smul ..).symm)) rfl) (funext fun _ => (sub_smul ..).symm)

omit [Epoch] in
theorem swell_diff (s : ℝ → ℝ) (p : Triple) (c : ℝ) :
    swell s p - c • p = swell (fun t => s t - c) p :=
  Prod.ext (funext fun _ => (sub_smul ..).symm)
    (Prod.ext (funext fun _ => (sub_smul ..).symm) (funext fun _ => (sub_smul ..).symm))

variable {m : ℋ Source.Profile}

theorem tiny_swing (h : Tiny S u d) (hs : SoftSymbol S v s)
    (hw : ∀ t : ℋ ℝ, K.g.Dom (v t * u t) (w t)) (hm : S.Msg w m) :
    Tiny S w (swing s m d) where
  frame t := ((hs t).smul (h.frame t)).mono (hw t)
  rem z := ((h.rem z).time_smul (w' := v) (hs _)).mono (hw _)
  msg := hm

theorem Output.swell (h : Output S u p) (hs : SoftSymbol S v s) :
    Output S (fun t => v t * u t) (swell s p) where
  acc z := (h.acc z).time_smul (hs _)
  read hz := (hs _).val.smul (h.read hz)

/-- Stretch an existing unit-envelope pair by `s`. Use the frozen coefficient
on the message; that message may also be adjusted from the unit-envelope message by
an error of size `ε 0.60` before scaling. Gives a new pair because
* `freeze` makes the difference from a constant stretch small;
* `Pair.of_small` shows this difference is itself a pair. -/
theorem Variation.pair [Climate] [Ladder] (h : Variation S w s)
    (hx : Base S x) (he : Pair S x 1 e p)
    (hm : S.Msg (fun _ => ε 0.60) (m - e.1.msg)) (t : ℋ ℝ) :
    Pair S x (cover w t) (swing s (s t • m) e) (swell s p) := by
  have val' (r : ℋ ℝ) := (h.val t).trans (covered h.step t r (Ev.all (le_max_right ..)))
  have soft := cover_soft h.step t
  have diff : Pair S x (cover w t)
      (swing s (s t • m) e - s t • e) (swell s p - s t • p) := by
    simp only [swing_diff, swell_diff, ← smul_sub]
    have rate := h.freeze hx.ok t
    refine Pair.of_small hx soft (tiny_swing he.tiny rate ?_ ?_) ?_
    · intro r; simp only [Pi.one_apply]; dominance only
    · exact (hm.const_smul (s t)).mono (by intro r; unfold ε; dominance only [val' r])
    · exact (he.bound.swell rate).mono (by intro; simp only [Pi.one_apply]; dominance only)
  have sum := diff.add ((he.smul (s t)).mono (fun r => by simpa using val' r)) soft hx
  simpa only [sub_add_cancel] using sum

/-! ## Assembling the two pairs -/

def putMsg (d : Sample) (m : Source.Profile) : Sample :=
  ((d.1.conf, m), d.2)

/-- A single response works with any freeze of the message multiplier,
at the corresponding soft envelope. -/
def FrozenPair (S : Spool) (x : ℋ Sample) (w s : ℋ (ℝ → ℝ)) (m : ℋ Source.Profile)
    (d : ℋ Sample) (o : ℋ Triple) :=
  ∀ t : ℋ ℝ, Pair S x (cover w t) (putMsg d (s t • m)) o

namespace FrozenPair

variable (h : FrozenPair S x w s m d o)
include h

theorem tiny : Tiny S (fun t => H.val ^ (0.0006 : ℝ) * w t) (putMsg d 0) where
  frame t := ((h t).tiny.frame t).mono (by simp only [cover_at]; dominance only)
  rem z := ((h (z 0)).tiny.rem z).mono (by simp only [cover_at]; dominance only)
  msg := Spool.Msg.zero

theorem splits :
    Splits K.g S.slow kAcc (nTail - 1) (fun t => H.val ^ (0.001 : ℝ) * w t) o.1 o.2.1 :=
  fun z => ((h (z 0)).bound.acc z).mono (by simp only [cover_at]; dominance only)

theorem residual (z : ℋ (X 4)) :
    let r : ℋ Triple := vel x (putMsg d (s (z 0) • m)) - o
    SplitAt K.g S.slow kAcc (nTail - 1) (fun t => H.val ^ (-0.50 : ℝ) * w t) r.1 r.2.1 z :=
  ((h (z 0)).error.acc z).mono (by simp only [cover_at]; dominance only)

end FrozenPair

/-- Final macro prediction: local scaling `s` times station reading (force contribution
small enough to absorb). -/
def Reads (x : ℋ Sample) (w s : ℋ (ℝ → ℝ)) (m : ℋ Source.Profile) (d : ℋ Sample) :=
  ∀ {y : ℋ (Aug.Run cfg ℝ)}, Orbit y → ∀ {z : ℋ (X 4)}, Sky z →
    K.g.Dom (y.g z) (H.val ^ (0.001 : ℝ)) ∧
    K.g.Dom ((vel x (putMsg d (s (z 0) • m))).2.2 z - s (z 0) • y.g z)
      (H.val ^ (-0.015 : ℝ) * w (z 0))

variable [Climate] [Ladder] {f : ℋ TenF}

/-- Lift a varying scale rate together with a smaller force. `m` will be the actual
message of the uncut base (need only its proximity). -/
theorem Variation.scale (h : Variation S w s)
    (inv : Inversion) (hx : Base S x)
    (hm : S.Msg (fun _ => ε 0.60) (m - still.msg))
    (hf : S.Force (fun t => H.val ^ (-0.02 : ℝ) * w t) f) :
    ∃ D : ℋ Sample, ∃ g : ℋ (TenF × TenF),
      FrozenPair S x w s m D (f, g) ∧ Reads x w s m D := by
  obtain ⟨d, a, hd, hm₁⟩ := force_pair inv hx (h.step.const_mul (pos _)) hf
  obtain ⟨e, b, he, hm₂, hr⟩ := profile_pair inv hx
  let D : ℋ Sample := d + swing s 0 e
  let g : ℋ (TenF × TenF) := a + (swell s (0, b)).2
  have frozen : FrozenPair S x w s m D (f, g) := by
    have split : Ev ((f, g) = (f, a) + swell s (0, b)) := Ev.all (Prod.ext
      (funext fun z => show f z = f z + s (z 0) • 0 by simp) rfl)
    evrw [split]
    intro t
    have id : Ev (putMsg D (s t • m) = d + swing s (s t • m) e) := by
      evt [hm₁] with hm
      exact Prod.ext (Prod.ext rfl (show _ = d.1.msg + s t • m by rw [hm, zero_add]; rfl)) rfl
    evrw [id]
    exact Pair.add
      (hd.mono (by
        intro r
        dominance only [covered h.step t r (Ev.all (le_max_left ..))]))
      (h.pair hx he (by evrw [hm₂]; exact hm) t)
      (cover_soft h.step t) hx
  refine ⟨D, g, frozen, ?_⟩
  intro y hy z hz
  evrw [← hr y hy z hz]
  refine ⟨(he.bound.read hz).trans (by simp only [Pi.one_apply]; dominance only), ?_⟩
  have err : K.g.Dom
      ((vel x (putMsg D (s (z 0) • m))).2.2 z - (a.2 z + s (z 0) • b.2 z))
      (H.val ^ (-0.015 : ℝ) * w (z 0)) :=
    ((frozen (z 0)).error.read hz).trans (by simp only [cover_at]; dominance only)
  exact (err.add ((hd.bound.read hz).trans (by dominance only))).congr (by evt []; abel)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.Kick
