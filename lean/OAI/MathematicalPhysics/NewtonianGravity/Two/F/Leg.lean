module

public import OAI.MathematicalPhysics.NewtonianGravity.LegBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes

import OAI.MathematicalPhysics.NewtonianGravity.Reverse
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UMonad

/-!
# Leg supply

Producing legs from fixed and moving families of genuine passages, from
high-precision steering, and from the sensitivity test. Together with
the joining argument this gives the promised leg tools.
-/

/-! ## Interface -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg
open Ul
open scoped Gauge Pair

/-! ### Steering and sensitivity -/

section
variable [World]

/-- Steering to precision given by a target height `h`.
The attenuation uses the steering coefficient 25.5. -/
structure Aimed (T : Setup) (c : Clock) (h u : Ul ℝ)
    (x y : Ul Pair) (M N : Ul Pair.End) (L : Leg ℝ) : Prop where
  valid : L.Valid c.l (atZero u x)
  center : un (L.center (atZero u x) - y) ≼⟦⊥⟧ exp (-h)
  east : un (L.east (atZero u x) - M) ≼⟦⊥⟧ exp (-h)
  north : un (L.north (atZero u x) - N) ≼⟦⊥⟧ exp (-h)
  wet {z} : un (z - atZero u x) ≺⟦c.l⟧ 1 → L.Wet T z.fst z
  cost {z} : un (z - atZero u x) ≺⟦c.l⟧ 1 →
    L.q z ≍⟦c.g⟧ Gauge.Scale.ofHeight h 25.5

/-- A fixed passage, from `x` to `y` at relative spin 1. -/
structure Fixed (T : Setup) (x y : Ul Pair) (L : Leg ℝ) : Prop where
  valid : L.Valid ⊥ (atZero 1 x)
  center : L.center (atZero 1 x) = y
  wet {z} : un (z - atZero 1 x) ≺⟦⊥⟧ 1 → L.Wet T z.fst z
  cost {z} : un (z - atZero 1 x) ≺⟦⊥⟧ 1 → L.q z ≍⟦⊥⟧ 1

/-- A leg ending at zero center with nonvanishing odd sensitivity
(the `Detect` test). -/
structure Sensitive (T : Setup) (x : Ul Pair) (L : Leg ℝ) : Prop extends Fixed T x 0 L where
  inside : un x < std T.r
  odd : (ud L.center (atZero 1 x) (pair 0 (pair 0 (pair 0 1)))).fst ≍⟦⊥⟧ 1

/-- Sensitive leg and a reverse one; the response to varying the
intermediate binding will be nonzero. -/
structure Probe (T : Setup) (x y : Ul Pair) (L R : Leg ℝ) : Prop where
  forward : Sensitive T x L
  reverse : Fixed T 0 y R
  inside : un y < std T.r
  response :
    let b := std (Wind.factor T.par 0 0)
    let z := ud L.f (atZero 1 x) (pair 0 (pair 0 (pair 0 b)))
    un (ud R.center (atZero 1 0) (pair 0 (pair z.fst (pair b 0)))) ≍⟦⊥⟧ 1

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

end
end

/-!
## Genuine passages as legs

* Actual passages on a monad with continuous fees give valid legs
  (provided we also have the Good estimates). The symplectic and
  planar properties are automatic here.
* Convert spin-dependent Cross families to legs. We retain the
  chosen fee.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul Filter
open scoped Gauge Close Pair Topology ContDiff FastNormed

variable {T : Setup}

/-! ### Families on a monad -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma actual_path {x y : E → Dock} {fee : E → Pair} {u : ℝ} {p : E}
    (h : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ x z ∧ DifferentiableAt ℝ y z ∧
      ContinuousAt fee z ∧ Sail T u .past .future (x z) (y z) (fee z)) :
    ((x p).1.2 = 0 ↔ (y p).1.2 = 0) ∧ ∀ v w,
      portForm 3 (fderiv ℝ y p v) (fderiv ℝ y p w) = portForm 3 (fderiv ℝ x p v) (fderiv ℝ x p w) := by
  have path : PortPath T.main T.main (fun _ => T.m) (fun _ => T.h)
      (fun _ => T.spin u) x y (𝓝 p) :=
    ⟨h.mono fun _ ⟨x', y', _⟩ => ⟨continuousAt_const, continuousAt_const,
       continuousAt_const, x'.continuousAt, y'.continuousAt⟩,
     h.mono fun _ ⟨_, _, _, a, b, _⟩ => ⟨a, b⟩,
     fee, h.mono fun _ ⟨_, _, c, _, _, f⟩ => ⟨c, f⟩⟩
  exact ⟨path.planar_iff.self_of_nhds, path.form h.self_of_nhds.1 h.self_of_nhds.2.1⟩

variable [World] {g : Gauge (Ul ℝ)} {u : Ul ℝ}

lemma monad_path {x y : Ul E → Ul Dock} {fee : Ul E → Ul Pair} {p : Ul E}
    (hg : SmallGauge g)
    (hx : Good g ⊤ x p 1) (hy : Good g ⊤ y p 1)
    (hp : ∀ z, z ≈⟦g⟧ p → Sails T u .past .future (x z) (y z) (fee z) ∧ Cts fee z) :
    ((x p).fst.snd = 0 ↔ (y p).fst.snd = 0) ∧ ∀ v w,
      uport (ud y p v) (ud y p w) = uport (ud x p v) (ud x p w) := by
  obtain ⟨r, hr, hrp⟩ := hg.monad_ball p
  have h (z) (hz : un (z - p) < r) := by
    have hn := hrp z hz
    exact And.intro ((hx.shift hn).ucont.differentiable le_top) <|
      And.intro ((hy.shift hn).ucont.differentiable le_top) <|
      And.intro (hp z hn).2.cont (hp z hn).1
  obtain ⟨_, rfl⟩ := hx.internal
  obtain ⟨_, rfl⟩ := hy.internal
  obtain ⟨_, rfl⟩ := (hp _ .nrefl).2.internal
  transfer [hr, h]
  intro hr ha
  exact actual_path (Metric.eventually_nhds_iff.mpr ⟨_, hr, fun _ hz =>
    ha _ (by rwa [← dist_eq_norm])⟩)

public lemma Leg.valid_of_wet {L : Leg E} {x} (spin : Ul E → Ul ℝ)
    (hg : SmallGauge g) (hx : un x ≼⟦g⟧ 1)
    (hf : Good g ⊤ L.f x 1)
    (hw : ∀ y, y ≈⟦g⟧ x → L.Wet T (spin y.fst) y) : L.Valid g x := by
  have h {y} (hy : y ≈⟦g⟧ x) :
      (y.snd.fst.snd = 0 ↔ (L.f y).fst.snd = 0) ∧ ∀ v w,
        uport (ud L.dst y (pair 0 v)) (ud L.dst y (pair 0 w)) =
          uport (ud L.src y (pair 0 v)) (ud L.src y (pair 0 w)) := by
    let j (z : Ul Dock) := pair y.fst z
    have e : j y.snd = y := pair_fst_snd _
    have gj : Good g ⊤ j y.snd 1 :=
      ((Good.const _).mono (hy.nbound hx).vfst).pair (Good.id (hy.nbound hx).vsnd)
    have s : Good g ⊤ L.src (j y.snd) 1 := by
      rw [e]
      unfold Leg.src
      ujet! [hf.shift hy]
      exact hy.nbound hx
    have d : Good g ⊤ L.dst (j y.snd) 1 := by
      rw [e]
      unfold Leg.dst
      ujet! [hf.shift hy]
      exact hy.nbound hx
    obtain ⟨plan, form⟩ := monad_path (u := spin y.fst) (fee := fun z => L.fee (j z)) (T := T)
      hg (gj.post s le_top) (gj.post d le_top) fun z hz => by
        have hn := gj.vcont hz
        rw [e] at hn
        have w := hw _ (hn.ntrans hy)
        rw [show (j z).fst = y.fst from fst_pair ..] at w
        exact ⟨w.wet, w.cont.comp (gj.shift hz).cts⟩
    constructor
    · simpa only [e, Leg.src, Leg.dst, fst_pair] using plan
    · intro v w
      specialize form v w
      unfold j at form
      udiff [s, d] at form
      simpa only [j, pair_fst_snd] using form
  exact ⟨hx, hf, fun hy => (h hy).1.mp, fun hy => (h hy).2⟩

end

/-! ### Lifting a spin-dependent family -/

namespace Leg

section

abbrev Family := ℝ → Cross 3

abbrev Fee := ℝ × Dock → Pair

def flatten (F : Family) (z : ℝ × Dock) := F z.1 z.2

structure Receipt (T : Setup) (F : Family) (δ : Fee) (z : ℝ × Dock) : Prop where
  smooth : ContDiffAt ℝ ∞ (flatten F) z
  cont : ContinuousAt δ z
  sail : Sail T z.1 .past .future ((F z.1).src z.2) ((F z.1).dst z.2) (δ z)

lemma receipt {F : Family} {l} (h : T.Realizes F l) : ∃ δ, ∀ᶠ z in l, Receipt T F δ z := by
  have path := h.path
  simp only [portScale_one] at path
  obtain ⟨δ, hd⟩ := path.flow
  refine ⟨δ, ?_⟩
  filter_upwards [h.smooth, hd, path.safe] with z hs hm hp
  exact ⟨hs, hm.1, hp.1, hp.2, hm.2⟩

lemma Receipt.spatial {F : Family} {z : ℝ × Dock} {δ}
    (h : Receipt T F δ z) (v : Dock) :
    fderiv ℝ (flatten F) z (0,v) = fderiv ℝ (F z.1) z.2 v := by
  rcases z with ⟨u,z⟩
  have a := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have b := (hasFDerivAt_const (𝕜 := ℝ) u z).prodMk (hasFDerivAt_id z)
  have e := (a.comp z b).fderiv
  exact (DFunLike.congr_fun e v).symm

variable [World]

def onboard (F : Ul Family) (δ : Ul Fee) : Leg ℝ :=
  ⟨std flatten F, δ⟩

@[ultra] def Stamp (T : Setup) (F : Ul Family) (δ : Ul Fee) (z : Ul (ℝ × Dock)) : Prop :=
  std (Receipt T) F δ z

namespace Stamp

variable {F : Ul Family} {δ : Ul Fee} {z : Ul (ℝ × Dock)}

lemma wet (h : Stamp T F δ z) : (onboard F δ).Wet T z.fst z := by
  constructor
  · simp only [src, dst, onboard]
    transfer [h]
    exact fun h => h.sail
  · refine ⟨internal_app δ, ?_⟩
    simp only [onboard, pack_app]
    transfer [h]
    exact fun h => h.cont

lemma spatial (h : Stamp T F δ z) (v) :
    ud (onboard F δ).f z (pair 0 v) =
      std (fun f : Family => fun (z : ℝ × Dock) v => fderiv ℝ (f z.1) z.2 v) F z v := by
  dsimp only [onboard]
  transfer [h]
  exact fun h => h.spatial _

lemma q (h : Stamp T F δ z) :
    (onboard F δ).q z =
      std (fun F : Family => fun z : ℝ × Dock => (F z.1).transit z.2) F z := by
  rw [Leg.q, h.spatial]
  transfer
  rfl

lemma valid {g : Gauge (Ul ℝ)} (hg : SmallGauge g) (hz : un z ≼⟦g⟧ 1)
    (hf : Good g ⊤ (std flatten F) z 1)
    (hw : ∀ y, y ≈⟦g⟧ z → Stamp T F δ y) :
    (onboard F δ).Valid g z :=
  valid_of_wet (T := T) id hg hz hf (fun y hy => (hw y hy).wet)

/-- Crossing a frame with identity matrices. -/
lemma push {u : Ul ℝ} {x : Ul Pair} (h : Stamp T F δ (atZero u x)) :
    let L := onboard F δ
    let z := atZero u x
    pair (L.center z) (pair (L.east z) (L.north z)) =
      std (fun F : Family => fun u x => (F u).push (x,1) 0) F u x := by
  dsimp only [east, north]
  unfold atZero at h ⊢
  simp only [h.spatial]
  simp only [center, onboard]
  transfer
  simp only [Cross.push, mul_one, Frm.pt, flatten, ← Cross.block_apply,
    ← FrmLin.east, ← FrmLin.north, Pair.cols_recover]

end Stamp
end
end Leg
end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-!
## Steering passages on the calibration scales

We want genuine legs reaching target frames to high precision
`exp (-h)`, for heights `h` positive infinite and at most on the
order of `K`. The steering theorem gives this with control of
any fixed number of derivatives, at cost and inverse domain
radius at most `h^ε` for arbitrarily small standard `ε > 0`. By
overspill we can have all finite orders, with sub-power costs,
hence good estimates at the very fine gauge `l`. Also the
transmission rate has a specific exponent 25.5.

This file deduces these properties of a steering leg from
`Frame.CanSteer`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

open Ul Filter Metric
open scoped Pair FastNormed Gauge Close Topology

variable [World]

namespace Steering

/-! ### Overspill -/

def eps (n : ℕ) := ((n : ℝ) + 1)⁻¹

lemma spill {h : Ul ℝ} (hp : 0 < h) (hi : 1 ≺⟦⊥⟧ h)
    (P : Ul (ℕ → Prop)) (hw : ∀ n, P (std n)) :
    ∃ k, (∀ n, std n ≤ k) ∧ std eps k ≺⟦⊥⟧ 1 ∧ P k := by
  obtain ⟨k, hk, hmax⟩ : ∃ k, P k ∧
      ∀ j, std (fun n : ℕ => (n : ℝ)) j ≤ h → P j → j ≤ k := by
    transfer [hw 0]
    intro ho
    classical
    exact ⟨Nat.findGreatest _ ⌊Ul.rep h _⌋₊, Nat.findGreatest_spec (Nat.zero_le _) ho,
      fun _ hj w => Nat.le_findGreatest (Nat.le_floor hj) w⟩
  have ge (n : ℕ) : std n ≤ k := by
    refine hmax _ ?_ (hw n)
    have hge : std (n : ℝ) ≤ h := by trop [hi, hp]
    transfer [hge]; exact id
  refine ⟨k, ge, ?_, hk⟩
  intro he
  obtain ⟨n, hn⟩ := Gauge.bot_le_iff.mp he
  transfer [ge n, hn]
  intro hge hn
  rw [eps, abs_one, abs_of_pos (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), one_mul] at hn
  exact (not_le_of_gt (lt_add_one _)) (hn.trans (Nat.cast_le.mpr hge))

/-! ### Comparing scales -/

variable {c : Clock} {h ε : Ul ℝ}

lemma power_unit (hp : 1 < h) (hk : h ≼⟦⊥⟧ c.K) (he : ε ≺⟦⊥⟧ 1) :
    0 < h ^ ε ∧ h ^ ε ≍⟦c.l⟧ 1 := by
  have hh : h < c.K ^ (2 : ℕ) := by trop [hk, c.inf]
  have hl : 0 < log h ∧ log h ≤ 2 * log c.K := by
    transfer [hp, hh]
    intro hp hh
    have hc := Real.log_le_log (zero_lt_one.trans hp) hh.le
    rw [Real.log_pow, Nat.cast_ofNat] at hc
    exact ⟨Real.log_pos hp, hc⟩
  have eq : h ^ ε = exp (log h * ε) := by
    transfer [hp]
    exact fun a => Real.rpow_def_of_pos (zero_lt_one.trans a) _
  rw [eq]
  exact ⟨by transfer; exact Real.exp_pos _,
    Gauge.Scale.exp_tiny c.log_pos c.log_inf (by trop [he, hl])⟩

lemma rate (hk : h ≼⟦⊥⟧ c.K) (he : ε ≺⟦⊥⟧ 1) :
    exp ((-25.5 + ε) * h) ≍⟦c.g⟧ Gauge.Scale.ofHeight h 25.5 := by
  have eq : exp ((-25.5 + ε) * h) = Gauge.Scale.ofHeight h 25.5 * exp (ε * h) := by
    rw [Gauge.Scale.ofHeight_apply]
    transfer
    rw [add_mul, Real.exp_add]
    norm_num
    ring_nf
  rw [eq]
  have hu : exp (ε * h) ≍⟦c.g⟧ 1 :=
    Gauge.Scale.exp_tiny c.pos c.inf (by trop [hk, he, c.pos])
  trop [hu]

/-! ### Applying steering -/

variable {T : Setup} {u : Ul ℝ}

lemma apply_inf (hs : Frame.CanSteer T)
    (hp : 0 < h) (hi : 1 ≺⟦⊥⟧ h) (hu : u - 1 ≺⟦⊥⟧ 1)
    {M : ℝ} {p q : Ul Frm} (p_in : p ∈ std (Frm.ballSet T.r M))
    (q_in : q ∈ std (Frm.ballSet T.r M)) :
    ∃ k ε F, (∀ n, std n ≤ k) ∧ ε ≺⟦⊥⟧ 1 ∧
      std (Frame.Steered T) k ε h u p q F := by
  obtain ⟨s, hs, steer⟩ := hs
  have u_in : std (· ∈ s) u :=
    lift_near (by rw [show std (1 : ℝ) = 1 by transfer; rfl]; exact hu.vnorm) hs
  let P := std (fun h u p q k => ∃ F, Frame.Steered T k (eps k) h u p q F) h u p q
  have each (k : ℕ) : P (std k) := by
    obtain ⟨H, hH⟩ := eventually_atTop.mp
      (steer k M (eps k) (by unfold eps; positivity))
    have high : std H ≤ h := by trop [hi, hp]
    unfold P
    transfer [high, u_in, p_in, q_in]
    exact fun high hu h₁ h₂ => hH _ high _ hu _ h₁ _ h₂
  obtain ⟨k, hk, he, hw⟩ := spill hp hi P each
  unfold P at hw
  have ex : ∃ F, std (Frame.Steered T) k (std eps k) h u p q F := by
    transfer [hw]; exact id
  obtain ⟨F, hF⟩ := ex
  exact ⟨_, _, _, hk, he, hF⟩

lemma in_set {x y : Ul Pair} {M N : Ul Pair.End}
    (hx : un x ≤ std T.r) (hy : un y ≤ std T.r)
    (hm : udet M = 1) (hn : udet N = 1)
    (bm : un M ≼⟦⊥⟧ 1) (bn : un N ≼⟦⊥⟧ 1) :
    ∃ H, pair x (std (1 : FrmLin)) ∈ std (Frm.ballSet T.r H) ∧
      pair y (pair M N) ∈ std (Frm.ballSet T.r H) := by
  obtain ⟨n, hn'⟩ := Gauge.bot_le_iff.mp (bm.vpair bn)
  refine ⟨max (n : ℝ) ‖(1 : FrmLin)‖, ?_⟩
  transfer [hx, hy, hm, hn, hn']
  intro hx hy hm hn h
  rw [abs_one, mul_one] at h
  exact ⟨⟨⟨Pair.det_one, Pair.det_one⟩, hx, le_max_right ..⟩,
    ⟨⟨hm, hn⟩, hy, le_max_of_le_left ((le_abs_self _).trans h)⟩⟩

end Steering

open Steering

public theorem steer {T : Setup} (c : Clock) {h u x y M N}
    (hs : Frame.CanSteer T)
    (hp : 0 < h) (hi : 1 ≺⟦⊥⟧ h) (hk : h ≼⟦⊥⟧ c.K)
    (hu : u - 1 ≺⟦⊥⟧ 1) (hx : un x ≤ std T.r) (hy : un y ≤ std T.r)
    (hm : udet M = 1) (hn : udet N = 1)
    (bm : un M ≼⟦⊥⟧ 1) (bn : un N ≼⟦⊥⟧ 1) :
    ∃ L, Aimed T c h u x y M N L := by
  obtain ⟨_, p, q⟩ := in_set hx hy hm hn bm bn
  obtain ⟨k, ε, F, large, tiny, st⟩ := apply_inf hs hp hi hu p q
  have neg : -ε ≺⟦⊥⟧ 1 := by trop [tiny]
  have hh : 1 < h := by trop [hp, hi]
  let B := std (closedBall (α := ℝ × Dock)) (atZero u x) (h ^ (-ε))
  have inside {z} (hz : z ≈⟦c.l⟧ atZero u x) : z ∈ B := by
    have hb : un (z - atZero u x) ≤ h ^ (-ε) := by trop [hz, power_unit hh hk neg]
    unfold B
    transfer [hb]
    exact fun hb => mem_closedBall.mpr (by rwa [dist_eq_norm])
  obtain ⟨δ, hw⟩ : ∃ δ, ∀ z ∈ B, Stamp T F δ z := by
    unfold B
    transfer [st]
    intro st
    obtain ⟨δ, w⟩ := receipt st.realizes
    exact ⟨δ, fun z hz => (eventually_nhdsSet_iff_forall.mp w z hz).self_of_nhds⟩
  have stamp z (hz : z ≈⟦c.l⟧ atZero u x) := hw z (inside hz)
  have good : Good c.l ⊤ (std flatten F) (atZero u x) 1 := by
    intro z hz
    refine ⟨⟨internal_app _, fun j _ => ?_⟩, fun j _ => ?_⟩
    · transfer [stamp z hz]
      exact fun w => w.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
    · have hb : un (uiterated j (std flatten F) z) ≤ h ^ ε := by
        have mem := inside hz
        unfold B at mem
        transfer [st, mem, large j]
        exact fun st mem le => (st.bound _ mem).bound _ le
      trop [hb, power_unit hh hk tiny]

  let L := onboard F δ
  let z := atZero u x
  have aim : un (pair (L.center z) (pair (L.east z) (L.north z)) - pair y (pair M N))
      ≼⟦⊥⟧ exp (-h) := by
    apply Gauge.of_le _ (un_nonneg _)
    unfold L z
    rw [(stamp _ .nrefl).push]
    transfer [st]
    rw [← dist_eq_norm]
    exact fun st => st.error
  have bound : un (atZero u x) ≼⟦⊥⟧ 1 := by unfold atZero; trop [hx, hu]
  refine ⟨L, Stamp.valid c.small_l (bound.mono bot_le) good stamp, ?_, ?_, ?_,
      fun hz => (stamp _ hz).wet, ?_⟩
  · simpa only [fst_pair] using aim.nfst
  · simpa only [snd_pair, fst_pair] using aim.nsnd.nfst
  · simpa only [snd_pair] using aim.nsnd.nsnd
  · intro z hz
    have hq : exp ((-25.5 + -ε) * h) ≤ |L.q z| ∧ |L.q z| ≤ exp ((-25.5 + ε) * h) := by
      unfold L
      rw [(stamp z hz).q, ← sub_eq_add_neg]
      have mem := inside hz
      unfold B at mem
      transfer [st, mem]
      exact fun st mem => st.transit _ mem
    have pos : 0 < exp ((-25.5 + -ε) * h) := by transfer; exact Real.exp_pos _
    trop [hq, rate hk tiny, rate hk neg, pos]

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

/-! ## Sensitivity

From the fixed genuine test with nonzero east-position sensitivity,
we can also make a block with a dial: use the test and its reverse,
with a wind between them. This is useful at the terminal end.

Why does it give a center response to changing the intermediate
binding? The test has nonzero response in the position that changes
sign on reversal. Across the intermediate wind the position is not
reflected. The chain thus exchanges the reversed tangent for another
with the position reflected; that gives a nonzero response.

Here we give just the two legs for that construction, with the
tangent condition. We will join with the dial later.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

open Ul Filter
open scoped Pair FastNormed Gauge Close Topology

variable {T : Setup}

/-- Dock argument at planar x and zero binding. -/
@[expose] public def origin (x : Pair) : Dock := ((x, 0), 0)

lemma response {S : Station} {F G : Cross 3} {z z' : Dock} {j b : ℝ}
    (hF : S.Passes j F (𝓝 z)) (hG : S.Passes j G (𝓝 z'))
    (he : ∀ᶠ w in 𝓝 z, F.IsReverse G w) (back : F.back z = z')
    (hz : z'.1.2 = 0)
    (hodd : (fderiv ℝ F z (0,0,1)).1.1.1 ≠ 0) (hb : b ≠ 0) :
    let c := (fderiv ℝ F z (0,0,b)).1
    (fderiv ℝ G z' (c,b,0)).1.1 ≠ 0 := by
  intro c
  have hc : c.1.1 ≠ 0 := by
    unfold c
    rw [show ((0,0,b) : Dock) = b • (0,0,1) by simp, map_smul]
    exact mul_ne_zero hb hodd

  -- With the reversed tangent the response would be zero.
  have back_zero : (fderiv ℝ G z' (Center.back 3 c, b, 0)).1 = 0 := by
    subst z'
    have hr := Cross.tangent_reverse he hF.sympAt.diff hG.sympAt.diff (0,0,b)
    simpa only [Cross.tangent, Cross.back, Cross.reversed, map_zero, c] using
      congrArg Prod.fst hr

  -- The difference has nonzero east input, and so nonzero east output.
  let v := c - Center.back 3 c
  have hv : v.1 ≠ 0 := by
    intro h
    have e := congrArg Prod.fst h
    unfold v at e
    rw [Center.back_three] at e
    change c.1.1 - -c.1.1 = 0 at e
    exact hc (by linarith only [e])
  obtain ⟨D, H⟩ := hG.diag hz
  have clash : ((G.block z') v).1 ≠ 0 := by
    rw [← D, FrmLin.full_apply]
    intro h
    dsimp only at h
    have e := DFunLike.congr_fun (Pair.adj_mul_cancel H.1) v.1
    rw [mul_apply_eq_comp, one_apply_eq_self, h, map_zero] at e
    exact hv e.symm
  rw [show ((c, b, 0) : Dock) = (v, 0) + (Center.back 3 c, b, 0) by simp [v],
      map_add, Prod.fst_add, back_zero, add_zero, ← Cross.block_apply]
  exact clash

variable [World]

/-- Convert a fixed physical passage to a leg. -/
public lemma fixed {x y : Pair} {F : ℝ → Cross 3} (hg : SmallGauge (⊥ : Gauge (Ul ℝ)))
    (hf : T.Realizes F (𝓝 (1, origin x))) (hy : (F 1 (origin x)).1.1 = y) :
    ∃ L : Leg ℝ, Fixed T (std x) (std y) L ∧
      L.f = std (fun z : ℝ × Dock => F z.1 z.2) ∧
      ∀ v, ud L.f (atZero 1 (std x)) (pair 0 v) =
        std (fun w => fderiv ℝ (F 1) (origin x) w) v := by
  obtain ⟨δ, hd⟩ := receipt hf
  let L := onboard (std F) (std δ)
  let z := atZero (1 : Ul ℝ) (std x)
  have ez : z = std (1, origin x) := by unfold z; transfer; rfl
  have stamp w (hw : w ≈⟦⊥⟧ z) : Stamp T (std F) (std δ) w := by
    rw [ez] at hw
    transfer [lift_near hw hd]
    exact id
  have valid : L.Valid ⊥ z := by
    refine Stamp.valid hg (by rw [ez]; trop) ?_ stamp
    rw [ez, show std flatten (std F) = std (flatten F) by transfer; rfl]
    exact Good.std hd.self_of_nhds.smooth

  -- Phase transmission is a unit for any such fixed passage.
  have gq : Good ⊥ ⊤ L.q z 1 :=
    (valid.good.vgood (by trop)).snd.fst
  have eq : L.q z = std ((F 1).transit (origin x)) := by
    unfold L
    rw [(stamp z .nrefl).q, ez]
    transfer
    rfl
  have nz : std ((F 1).transit (origin x)) ≠ 0 := by
    transfer
    exact hf.passes.transit_ne
  refine ⟨L, ⟨valid, ?_, fun hw => (stamp _ hw).wet, ?_⟩, ?_, ?_⟩
  · simp only [L, onboard, center]
    transfer
    exact hy
  · intro w hw
    trop [eq, nz, gq.vcont hw]
  · funext w
    dsimp only [L, onboard]
    transfer
    rfl
  · intro v
    change ud L.f z _ = _
    unfold L
    rw [(stamp z .nrefl).spatial, ez]
    transfer
    rfl

lemma unit {a : ℝ} (ha : a ≠ 0) {x : Ul ℝ} (hx : x = std a) : x ≍⟦⊥⟧ 1 := by
  have hn : std a ≠ 0 := by transfer; exact ha
  trop [hn, hx]

public theorem probe (hg : SmallGauge (⊥ : Gauge (Ul ℝ))) (hT : T.Good) (hd : T.Detect) :
    ∃ x y : Pair, ∃ L R, Probe T (std x) (std y) L R := by
  obtain ⟨x, hx, F, hF, zero, odd⟩ := hd
  change T.Realizes F (𝓝 (1, origin x)) at hF
  change (F 1 (origin x)).1 = 0 at zero
  obtain ⟨G, hG', inv, _⟩ := hF.reverse
  have he : ∀ᶠ z in 𝓝 (origin x), (F 1).IsReverse (G 1) z :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually inv
  have back : (F 1).back (origin x) = origin 0 := by
    rw [Cross.back, zero, map_zero]
    rfl
  have hG : T.Realizes G (𝓝 (1, origin 0)) := by
    rw [← back]
    exact hG'

  let y : Pair := (-x.1, x.2)
  have hy : (G 1 (origin 0)).1.1 = y := by
    have e := he.self_of_nhds
    rw [Cross.IsReverse, back, Cross.reversed, Center.back_three] at e
    rw [e]
    rfl
  have bnd : ‖y‖ < T.r := by simpa only [y, Prod.norm_def, norm_neg] using hx

  obtain ⟨L, l, _, dl⟩ := fixed (y := 0) hg hF (by rw [zero]; rfl)
  obtain ⟨R, r, _, dr⟩ := fixed hg hG hy
  rw [show std (0 : Pair) = 0 by transfer; rfl] at l r dr
  refine ⟨x, y, L, R, ⟨l, ?_, ?_⟩, r, ?_, ?_⟩
  · transfer; exact hx
  · rw [l.valid.ud_center, dl]
    apply unit odd
    transfer
    rfl
  · transfer; exact bnd
  · dsimp only
    rw [r.valid.ud_center, dr, dl]
    have ne := response (S := T.toStation) hF.passes hG.passes he back rfl odd
      hT.par_pos.regular_zero.factor_pos.ne'
    apply unit (norm_ne_zero_iff.mpr ne)
    transfer
    rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg
