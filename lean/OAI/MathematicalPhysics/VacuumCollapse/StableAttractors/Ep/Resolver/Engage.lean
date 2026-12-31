module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Box
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.HasShade
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInjAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCoupleAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Foot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.SlotLink -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstStrike -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumTime -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTaper -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Offset -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Spine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeVirtualAPI

-- internal

/-!
# Resolver atomic assembly

From the coupled clip estimates of `Canvas` to atomic resolution.
Main results at end:

* `step`: for input in the box, produce an atom. Its nominal output
  (acceleration minus injection, frame jump, scale discrepancy)
  matches the input up to a contracted box residual and allowed errors.
* `mix`: resolve pairs of atoms to a looser accuracy in high mode.
* `engine`: the whole `Atomic` package plus shape information.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

noncomputable section

open scoped Dominance Epoch EvRW Price Tactic.Generic
open ER Wedge Packet Filter Topology Function Fourth.I

public section
variable [Epoch]

/-- A single first response available for mixed resolution. Beyond the bound,
remember only that metric came from a played stroke and the scale matches. -/
structure Atom (m : Mode) (γ : ℋ ℝ) (x : ℋ XState) : Prop where
  band : Bounded γ 0.0001 x
  plot : ∃ s Q, Fabric m γ s Q ∧ Ev (x.h = s.h Q [0] ∧ x.M = (s 0).M)

/-- Extra soft caps in low mode, and the shade structure after hull construction. -/
structure Clearance : Prop where
  soft {x : ℋ XState} :
    Atom .low 0 x → ((wed 50 0).restrict Clear).Band 0 Region.interior.soft 0.0001 x.h
  shade {x : ℋ XState} : Served Atom .low @x → HasShade 0.02 x

end

-- begin internal

open scoped Accelerate

section
variable [Epoch]

/-! ## Preparation -/

/-- Interpolated scalar channel for input. Sign chosen to advance scalar
memory exactly. -/
structure Dial (m : Mode) (γ : ℋ ℝ) (y : ℋ XState) (M : ℋ (ℤ → ℝ))
    (σ : ℋ Wage) : Prop extends Gradual γ σ where
  drift (t : ℋ ℝ) : K.g.Drift ⊤ σ t (fun _ => m.cap) (H.val ^ (-1 : ℝ) * envelope γ t)
  recur : Ev (∀ i, σ (mark i) = σ (mark (i-1)) + M (i-1) + y.F i .scalar)
  law : Ev (∀ i, M i = y.M i - scaleFee * σ (mark i))

/-- A launch package; contains the stroke plot and auxiliary data
for aligning with the jump and pulse operators. -/
structure Cast where
  s : Strokes
  Q : Bobbin
  σ : Wage
  z : Cfg cfg
  reply : Coal.Reply

namespace Cast
variable [Cur] (c : Cast)

/-- Uncut configuration on axis 0, augmented by the taper lift. -/
def augment (u : ℝ) :=
  let r := c.s.atQ (Pi.single 0 u)
  r.draft.anchor r.rawB + u • c.z

/-- Its frame path. -/
def path (u : ℝ) := (c.augment u).frame

def vel (t : ℝ) := deriv (fun u => c.path u t) 0

/-- Frame channel: geometric part from early readings of the path derivative,
scalar memory from the dial. -/
def frame (i : ℤ) : FVec :=
  .mk (travel c.vel i) (c.σ (mark i))

/-- Response to input. -/
def x : XState :=
  (c.s.h c.Q [0], c.frame, (c.s 0).M)

end Cast

/-- Preparation on all channels. -/
structure SetUp (m : Mode) (γ : ℋ ℝ) (y : ℋ XState) (f : ℋ TenF)
    (c : ℋ Cast) : Prop where
  fabric : Fabric m γ c.s c.Q
  scale : Dial m γ y (c.s 0).M c.σ
  chosen : Selected m γ (c.s 0) c.σ f
  lift : ∃ d : ℋ (ℝ → Source.Frame cfg),
    TaperKit y.F d ∧ m.spool.Lift (fun t => trimOut⁻¹ * rate γ (-0.01) t)
      ((uDraftOn tuned).anchor (uPartOn tuned)) d c.z
  correction : Ev ((c.s 0).bump = c.z.rem)
  answers : Coal.Answers γ (y.h - f ∘ chartInv) c.reply
  sends : Ev ((c.s 0).extra = c.reply.extra ∧
    ∀ i, (c.s 0).sent i = c.σ (birth i).slot • letter i + c.reply.letter i)

end

epoch_bundle Rack where
  period := station_period
  good := station_good
  exists_ := station_scale
  senses := ampSensor_senses
  sub := onSensor_sub
  point := ink_good
  mesh := taper
  press := prescale
  lift := virtualFacts
  answer := strike
  rule := couple
  slot := Fill.slotLink
  sky := Fill.clearSky
  discrete := frameBand.and injectSpec
  m := variationBounds 1 zero_lt_one

/-! ## Admitting residuals to the box -/

section
variable [Epoch] [IsChorale]
  {m : Mode} {γ : ℋ ℝ} {c : ℝ} {y : ℋ XState} {f : ℋ TenF}

lemma normalize {r : ℋ ℝ} (hy : Sized m γ c y f) (hr : K.Bd (-c) r) :
    Box m γ (r • y) := by
  refine ⟨r • f, ?_, ?_, (hy.jump.const_smul hr).mono (by price only),
    (hy.scale.const_smul hr).mono (by price only)⟩
  · obtain ⟨_, h⟩ := hy.ice
    refine ⟨_, (h.split.const_smul r).mono ?_, ?_⟩
    · intro
      unfold rate pay
      dominance only [hr]
    · evt [h.germ] with hg
      exact fun x hx => (hg x hx).mono fun _ h => congrArg (r • ·) h
  · change Slot _ _ (r • y.h - r • (f ∘ chartInv))
    simp only [← smul_sub]
    exact (hy.slot.smul hr).grow (by price only)

variable [Ladder]

lemma box_narrow (hy : Input γ y) : Box m γ (pay (-0.01) • y) := by
  refine normalize (c := 0.01) (f := 0)
    ⟨⟨0, .zero, .all (fun _ _ => .refl _ _)⟩, ?_,
      hy.jump.mono (by price only), hy.scale.mono (by price only)⟩
    (by unfold pay; dominance only)
  change Slot _ _ (y.h - 0)
  simp only [sub_zero]
  exact hy.accel.grow (by price only)

omit [Ladder] [IsChorale] in
lemma slot_congr {g : ℋ TenF} (h : Slot γ c f) (he : Ev (f = g)) : Slot γ c g := by
  obtain ⟨r, h, w⟩ := h
  exact ⟨r, (he.and h).mono (fun hh => hh.1.symm.trans hh.2), w⟩

variable [Basis] [Buffer]

lemma box_wide (hy : Wide γ y) : Box .high γ (pay (-0.01) • y) := by
  obtain ⟨f, hf, h⟩ := hy
  refine normalize (c := 0.01) (f := f ∘ chart)
    ⟨⟨f ∘ chart, ?_, .all (fun _ _ => .refl _ _)⟩,
      slot_congr (h.accel.grow (by price only)) ?_, ?_, ?_⟩
    (by unfold pay; dominance only)
  · intro x
    refine .of_sym fun hx => ?_
    have : Full x := (Ev.or_iff.mp hx).elim Wet.full Zoned.full
    refine this.aligned_sym Mode.high.fair
      ((hf.sym (by price only) (chart x) trivial).cost (fun _ => ?_) |>.mono ?_)
    · change K.g.Dom _ (H.val ^ σSolver)
      dominance only
    · change K.g.Dom (envelope γ (chart x 0) * _) _
      simp only [chart_time]
      unfold rate pay
      dominance only
  · evt [chart_right] with e
    exact funext fun x => congrArg (y.h x - ·) (congrArg f (e x).symm)
  · refine (h.jump.mono (by price only)).congr (.all ?_)
    exact sub_zero _
  · refine (h.scale.mono (by price only)).congr (.all ?_)
    exact sub_zero _

lemma box_bd (hy : Box m γ y) : Bounded γ 1 y := by
  obtain ⟨f, hy⟩ := hy
  obtain ⟨_, hf⟩ := hy.ice
  have h : (wed 50 γ).Band root (2*p) 1 (f ∘ chartInv) :=
    wedge_band (fun _ hx => hx.on.wet.full.lab_rich (hf.rich hx.on.wet)) le_rfl (by
      rw [show root - highN = 0 by unfold highN; omega]
      price only)
  have g : (wed 50 γ).Band root (2*p) 1 (y.h - f ∘ chartInv) :=
    (hy.slot.band_growth le_rfl).weaken (fun _ _ => ⟨trivial, .refl⟩)
      (by omega) le_rfl (by price only)
  exact ⟨(g.add h).congr (.all <| sub_add_cancel _ _),
    hy.jump.mono (by price only), hy.scale.mono (by price only)⟩

/-- Put a residual back into the box after splitting it into:
ice (through a `Rebate`), slot, jump, scale, and allowed errors.
Used both for single and mixed responses. -/
lemma reenter {m : Mode} {γ : ℋ ℝ} {x y : ℋ XState} {c d : ℝ} {f v : ℋ TenF} :
    Bounded γ c x →
    Rebate m γ (iceSize+d) f →
    Slot γ (slotSize+d) v →
    (wed 50 γ).Band root (2*p) (-200*theta) ((nominal x - y).h - f - v) →
    (streamV γ).Bd (-0.01+d) (nominal x - y).F →
    (streamV γ).Bd (-0.01+d) (nominal x - y).M →
    ∃ z : ℋ XState, Box m γ z ∧ Works γ c (-200*theta) x (y - pay d • z) := by
  intro bx reb slot high hf hm
  obtain ⟨r, _, ice, tiny⟩ := reb
  let q : ℋ XState := nominal x - y
  let u : ℋ XState := (v + r ∘ chartInv, q.F, q.M)
  have su : Sized m γ d u r :=
    ⟨⟨_, ice⟩, slot_congr slot (.all <| (add_sub_cancel_right v _).symm), hf, hm⟩
  have small : Bounded γ (-200*theta) (q-u) := by
    refine ⟨(high.add (tiny.grow (by price only))).congr ?_, ?_, ?_⟩
    · evt []
      change q.h - f - v + (f - _) = q.h - (v + r ∘ chartInv)
      abel
    · exact View.Bd.zero.congr (.all <| (sub_self _).symm)
    · exact View.Bd.zero.congr (.all <| (sub_self _).symm)
  refine ⟨-(pay d)⁻¹ • u, normalize su (by unfold pay; dominance only), bx, small.congr ?_⟩
  evt [pay_pos d] with hp
  rw [neg_smul, smul_neg, smul_inv_smul₀ hp.ne']
  dsimp only [q]
  abel

end

/-! ## Scalar dial -/

namespace Dial

/-! The scalar component of the echo data. Once memory levels are chosen it is only
their *differences* that feed back through the jump. Discount past levels with
ratio `1 - scaleFee`; the resulting loss is allowed on levels but crucially
there is no such loss on the differences. -/

def accumulate (k : ℝ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' n : ℕ, (1-k)^n * f (i - n)

lemma accumulate_spec {k : ℝ} {f w : ℤ → ℝ} (hk : k ∈ Set.Ioo 0 1)
    (hw : Monotone w) (hf : ∀ i, ‖f i‖ ≤ k * w i) (i : ℤ) :
    accumulate k f i = f i + (1-k) * accumulate k f (i-1) ∧
    ‖accumulate k f i‖ ≤ w i := by
  have r := (sub_pos.mpr hk.2).le
  have major : HasSum (fun n : ℕ => (1-k)^n * (k * w i)) (w i) := by
    simpa [← mul_assoc, hk.1.ne'] using
      (hasSum_geometric_of_lt_one r (sub_lt_self _ hk.1)).mul_right (k * w i)
  have bound (n : ℕ) : ‖(1-k)^n * f (i - n)‖ ≤ (1-k)^n * (k * w i) := by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg r _)]
    exact mul_le_mul_of_nonneg_left ((hf _).trans
      (mul_le_mul_of_nonneg_left (hw (by omega)) hk.1.le)) (pow_nonneg r _)
  refine ⟨?_, tsum_of_norm_bounded major bound⟩
  rw [accumulate, (major.summable.of_norm_bounded bound).tsum_eq_zero_add]
  simp [pow_succ', accumulate, mul_assoc, ← tsum_mul_left, sub_sub, add_comm (1 : ℤ)]

variable [Epoch]

def interp (S : ℤ → ℝ) (t : ℝ) : ℝ :=
  S 0 + ∫ u in 0..t, scaleZ (fun i => S i - S (i+1)) u

lemma interp_deriv (S : ℤ → ℝ) (t : ℝ) :
    HasDerivAt (interp S) (scaleZ (fun i => S i - S (i+1)) t) t :=
  let hc := (scaleZ_smooth (fun i => S i - S (i+1))).continuous
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

lemma interp_mark (S : ℤ → ℝ) (i : ℤ) : interp S (mark i) = S i := by
  have step (i : ℤ) : interp S (mark (i+1)) = interp S (mark i) - (S i - S (i+1)) := by
    have hc := (scaleZ_smooth (fun i => S i - S (i+1))).continuous
    unfold interp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (mark i))
      (hc.intervalIntegrable _ _), scaleZ_integral _ i (a := mark i), ← add_assoc]
    · rfl
    all_goals constructor <;> unfold mark <;> push_cast <;> linarith only [one_le_Δ]
  induction i using Int.induction_on with
  | zero => simp [interp, mark]
  | succ i h => rw [step, h]; ring
  | pred i h =>
    have a := step (-i - 1)
    rw [sub_add_cancel, h] at a
    linarith only [a]

lemma interp_cd (S : ℤ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (interp S) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (interp_deriv S t).differentiableAt, ?_⟩
  rw [show deriv (interp S) = _ from funext fun t => (interp_deriv S t).deriv]
  exact scaleZ_smooth _

lemma interp_drift {S : ℋ (ℤ → ℝ)} {t b : ℋ ℝ}
    (h : K.g.Sym ⊤ (scaleZ (fun i => S i - S (i+1))) t 1 b) :
    K.g.Drift ⊤ (interp S) t 1 b := by
  refine .of_pd_top (.of_ev (.all (interp_cd S).contDiffAt)) fun i => ?_
  have e : ∀ [Cur], pd i (interp S) = scaleZ (fun i => S i - S (i+1)) :=
    fun {_} => funext fun x => (interp_deriv S x).deriv
  simpa only [Pi.one_apply, mul_one, e] using h

variable [Basis] [Ladder] [Buffer] {γ : ℋ ℝ}

lemma interp_diff {S : ℋ (ℤ → ℝ)} (hw : Weight γ)
    (h : ∀ v : ℋ ℝ, K.g.Sym ⊤ (scaleZ (fun i => S i - S (i+1))) v 1
      (scaleFee * envelope γ v)) {t u : ℋ ℝ} (htu : K.Bd 0 (t-u)) :
    K.g.Dom (interp S t - interp S u)
      (pay (-0.009) * (envelope γ t + envelope γ u)) := by
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp
    (.all (mvt_uIcc (a := u) (b := t) (fun x _ => interp_deriv S x)))
  evrw [hv.mono And.right]
  have pos := (wage hw).positive
  have ht := pos (t := t)
  have hu := pos (t := u)
  have hz := (h v).val
  unfold scaleFee at hz
  unfold pay
  rcases Ev.or_iff.mp (hv.mono fun p => le_max_iff.mp p.1.2) with l | l <;>
    dominance only [hz, (wage hw).past l, htu, ht, hu]

lemma accumulate_weight {f : ℋ (ℤ → ℝ)} (hw : Weight γ)
    (hf : ∀ i : ℋ ℤ, K.g.Dom (f i) (scaleFee * envelope γ (mark i))) :
    ∃ S : ℋ (ℤ → ℝ),
      Ev (∀ i, S i = f i + (1-scaleFee) * S (i-1)) ∧
      ∀ i : ℋ ℤ, K.g.Dom (S i) (envelope γ (mark i)) := by
  obtain ⟨c, hc, hf⟩ := Gauge.Dom.uniform (x := f)
    (a := fun i => scaleFee * envelope γ (mark i)) (p := fun _ => True) (fun i _ => hf i)
  let S : ℋ (ℤ → ℝ) := accumulate scaleFee f
  have kpos : Ev (0 < scaleFee) := pay_pos _
  have klt : Ev (scaleFee < 1) := by unfold scaleFee; dominance only
  have ok : Ev (∀ i, S i = f i + (1-scaleFee) * S (i-1) ∧ ‖S i‖ ≤ c * envelope γ (mark i)) := by
    evt [hf, kpos, klt, (wage hw).pos, hw.nonneg] with hf kpos klt pos nn
    apply accumulate_spec (w := fun i => c * envelope γ (mark i)) ⟨kpos, klt⟩
    · intro i j hij
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hij) Δ_pos.le) nn)) (zero_le_one.trans hf.1)
    · intro i
      exact (hf.2 i trivial).trans_eq (by rw [abs_of_pos (mul_pos kpos (pos _))]; ring)
  refine ⟨S, ok.mono (fun h i => (h i).1), fun i => ?_⟩
  dominance only [ok.mono (fun h => (h i).2), hc]

lemma make {m : Mode} {y : ℋ XState}
    (hw : Weight γ) (hF : (streamV γ).Bd (-0.01) y.F) (hM : (streamV γ).Bd (-0.01) y.M) :
    ∃ M σ, Dial m γ y M σ := by
  let f : ℋ (ℤ → ℝ) := fun i => y.M (i-1) + y.F i .scalar
  have w := wage hw
  have hf (i : ℋ ℤ) : K.g.Dom (f i) (scaleFee * envelope γ (mark i)) := by
    have a : K.g.Dom (y.M (i-1)) (envelope γ (mark (i-1)) * scaleFee) := hM _ trivial
    have b : K.g.Dom (y.F i .scalar) (envelope γ (mark i) * scaleFee) :=
      (hF i trivial).mono_left (.all (norm_le_pi_norm _ _))
    have l : Ev (mark (i-1) ≤ mark i) :=
      .all (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) Δ_pos.le)
    dsimp only [f]
    dominance only [a, b, w.past l]
  obtain ⟨S, e, d⟩ := accumulate_weight hw hf
  have hz (t : ℋ ℝ) : K.g.Sym ⊤ (scaleZ (fun i => S i - S (i+1))) t 1
      (scaleFee * envelope γ t) := by
    refine scaleZ_sym fun i hi => ?_
    have l := hi.mono fun h => h.window.1
    have c : Close (mark (i+1)) t := by
      have b : Ev (|mark (i+1) - t| ≤ 1) :=
        hi.mono fun h => abs_le.mpr (by constructor <;> linarith only [h.1, h.2])
      dominance only [b]
    have : Ev (S i - S (i+1) = scaleFee * S i - f (i+1)) := by
      evt [e]
      rw [e (i+1), add_sub_cancel_right]
      ring
    dominance only [this, d i, hf (i+1), w.near c, w.past l]
  refine ⟨fun i => y.M i - scaleFee * interp S (mark i), interp S,
    ⟨?_, interp_diff hw hz⟩, ?_, ?_, .all (fun _ => rfl)⟩
  · intro t
    let i : ℋ ℤ := ⌊t / Δ⌋
    have l : Ev (mark i ≤ t) := .all (sub_nonneg.mp (Int.sub_floor_div_mul_nonneg t Δ_pos))
    have h : Ev (t - mark i < Δ) := .all (Int.sub_floor_div_mul_lt t Δ_pos)
    have nn := l.mono fun l => sub_nonneg.mpr l
    have v := interp_diff hw hz (t := t) (u := mark i) (by dominance only [nn, h])
    simp only [interp_mark, pay] at v
    dominance only [v, d i, w.past l]
  · intro t
    exact ((interp_drift (hz t)).cost (fun _ => m.cap_big)).mono
      (by unfold scaleFee; dominance only)
  · evt [e]
    intro i
    simp only [interp_mark]
    rw [e i]
    dsimp only [f]
    ring

end Dial

/-! ## Scale fee matching -/

section
variable [Epoch] [Rack]

def Reference (y : ℋ (Aug.Run cfg ℝ)) : Prop :=
  Ev (station.orbit.LinOrbit (.ofProfile station.profile) y)

lemma Reference.unit {y : ℋ (Aug.Run cfg ℝ)} (hy : Reference y) (i : ℋ ℤ) :
    Ev (scaleCoeff y.g i = -scaleFee) := by
  obtain ⟨_, _, _, hu⟩ := Rack.senses
  evt [hy, Rack.period, hu] with hy e hu
  have hp : Cyl.Periodic y.g Δ := e ▸ hy.g
  have hs : shift (mark i) y.g = y.g := by
    funext x
    have h := Function.Periodic.zsmul hp i x
    rw [← Int.cast_smul_eq_zsmul ℝ, ← X.cons_smul, smul_zero] at h
    exact h
  rw [scaleCoeff_eq, hs, hu.unit y hy, mul_one]

variable [Basis] [Ladder] [Buffer]

lemma sensor_in (i : ℋ ℤ) : Ev (onSensor i ⊆ wedge 50) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx =>
    port_50 (hx.mono fun hx => Rack.sub i hx)

variable [cfg.Ready]

lemma Reference.continuous {y : ℋ (Aug.Run cfg ℝ)} (hy : Reference y) (i : ℋ ℤ) :
    Ev (ContinuousOn y.g (onSensor i)) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have hl := (cleat_inv (((sensor_in i).and hx).mono fun h => h.1 h.2)).on.wet.full.lab
  evt [hy, hl, chart_right, Rack.good] with hy hl e g
  rw [e x] at hl
  exact (hy.lin.reg.g x (by rw [g.lab]; exact ⟨hl, trivial⟩)).continuousAt.continuousWithinAt

variable [ScaleOK] {γ : ℋ ℝ} {σ : ℋ Wage} {h : ℋ TenF}

/-- Sensor to the actual scale coefficient. Window delay is bounded;
the scalar dial is gradual on that window. -/
lemma Detects.coeff (det : Detects γ σ h) (hw : Weight γ)
    (hs : Gradual γ σ) (hb : (wed 50 γ).Band root (2*p) 0.0001 h) (i : ℋ ℤ) :
    K.g.Dom (scaleCoeff h i - σ (mark i) * -scaleFee)
      (scaleFee * rate γ (-gain) (mark i)) := by
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp Rack.exists_
  change Reference y at hy
  let f : ℋ TenF := σ (mark i) • y.g
  have e : Ev (scaleCoeff f i = σ (mark i) * -scaleFee) := by
    evt [hy.unit i] with hu
    dsimp only [f]
    rw [scaleCoeff_smul, Pi.smul_apply, hu, smul_eq_mul]
  evrw [← e]
  refine scaleCoeff_diff ?_ ((hy.continuous i).mono fun hc => continuousOn_const.smul hc) ?_
  · refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    exact (hb.uc x (((sensor_in i).and hx).mono fun h => h.1 h.2)).continuous.mono
      fun h => h.continuousWithinAt
  · intro x hx
    obtain ⟨g, d⟩ := det y hy x (hx.mono fun h => Rack.sub i h)
    have b : Ev (|x 0 - mark i| ≤ Δ) := by
      evt [hx]
      have ⟨l, r⟩ := onSensor_window hx
      exact abs_le.mpr (by constructor <;> linarith only [l, r])
    have c : Close (x 0) (mark i) := by dominance only [b]
    have s := hs.diff (t := x 0) (u := mark i) (by dominance only [b])
    have a : Ev (h x - f x = h x - σ (x 0) • y.g x + (σ (x 0) - σ (mark i)) • y.g x) := by
      evt []
      simp [sub_smul, f, ← add_sub_assoc]
    evrw [a]
    unfold pay at s
    unfold rate pay at d ⊢
    apply Gauge.Dom.add
    · exact d.trans ((wage hw).near c |>.mul (by dominance only))
    · dominance only [g, s, (wage hw).near c]

lemma fee {m : Mode} {y : ℋ XState} {M : ℋ (ℤ → ℝ)}
    (hw : Weight γ) (dial : Dial m γ y M σ) (det : Detects γ σ h)
    (hb : (wed 50 γ).Band root (2*p) 0.0001 h) :
    (streamV γ).Bd (-0.01 - gain) (M - scaleCoeff h - y.M) := by
  intro i _
  have k := det.coeff hw dial.toGradual hb i
  have e : Ev ((M - scaleCoeff h - y.M) i = -(scaleCoeff h i - σ (mark i) * -scaleFee)) := by
    evt [dial.law] with l
    simp only [Pi.sub_apply, l]
    ring
  evrw [e]
  change K.g.Dom _ (envelope γ (mark i) * _)
  unfold rate pay scaleFee at k
  unfold scaleFee
  dominance only [k]

end

/-! ## Launching a stroke -/

section
variable [Epoch]

abbrev ReadsAt (i : ℋ ℤ) (t : ℋ ℝ) :=
  Ev (t ∈ Set.Icc (earlyTime (i-1)) (earlyTime i))

lemma reads_end (i : ℋ ℤ) : ReadsAt i (earlyTime i) :=
  .all ⟨by unfold earlyTime mark; push_cast; linarith [Δ_pos], le_rfl⟩

lemma reads_all (t : ℋ ℝ) : ∃ i, ReadsAt i t := by
  let u : ℋ ℝ := t - printTime false
  refine ⟨⌊u / Δ⌋ + 1, ?_⟩
  evt []
  rw [add_sub_cancel_right]
  unfold earlyTime mark
  push_cast
  have l := Int.sub_floor_div_mul_nonneg u Δ_pos
  have r := Int.sub_floor_div_mul_lt u Δ_pos
  dsimp only [u] at *
  constructor <;> linarith only [l, r]

variable [Rack]

lemma ReadsAt.close {i : ℋ ℤ} {t : ℋ ℝ} (h : ReadsAt i t) : Close t (mark i) := by
  obtain ⟨_, _, ok⟩ := Rack.point
  have e : Ev (|t - mark i| ≤ Δ) := by
    evt [h, ok]
    have ⟨l, r⟩ := h
    unfold earlyTime mark at l r
    unfold mark
    push_cast at l
    exact abs_le.mpr (by
      constructor <;> linarith only [l, r, (ok.window false).1, (ok.window false).2])
  dominance only [e]

variable [Ladder] [Basis] [Buffer] {γ : ℋ ℝ} {m : Mode}

lemma prepare_mesh {J : ℋ (ℤ → FVec)} (hw : Weight γ)
    (h : (streamV γ).Bd (-0.01) J) :
    ∃ d z, TaperKit J d ∧ m.spool.Lift (fun t => trimOut⁻¹ * rate γ (-0.01) t)
      ((uDraftOn tuned).anchor (uPartOn tuned)) d z := by
  obtain ⟨d, mesh⟩ := Rack.mesh J
  have w := wage_rate hw (-0.01)
  have frame : m.spool.Frame (rate γ (-0.01)) d := by
    intro t
    obtain ⟨i, hi⟩ := reads_all t
    refine ((mesh.sym hi).cost (fun _ => m.cap_big)).mono ?_
    exact (h i trivial).norm.trans (w.near hi.close.symm')
  obtain ⟨z, lift⟩ := Rack.lift.lift (Buffer.roll_ok m)
    ((tapes.inner m.bounds).close.mono (fun _ => by unfold trimSmall; dominance only))
    w.step.soft frame
  exact ⟨d, z, mesh, lift⟩

/-- Prepare one stroke:
dial for the scale/jump channels, taper and lift for the geometric jump,
draft from ice input, reply to slot input. Vary the incoming letters with
both dial modulation and reply. Then duplicate the stroke to play it. -/
lemma launch [Canvas] [IsChorale] {y : ℋ XState} {f : ℋ TenF}
    (hw : Weight γ) (hy : Sized m γ 0 y f) : ∃ c, SetUp m γ y f c := by
  obtain ⟨cold, slot, jump, scale⟩ := hy
  simp only [add_zero] at cold slot jump scale
  obtain ⟨M, σ, dial⟩ := Dial.make (m := m) hw jump scale
  obtain ⟨d, z, mesh, lift⟩ := prepare_mesh (m := m) hw jump
  obtain ⟨dx, dB, _, out⟩ := Rack.press _ _ tuned_unit stories tapes.part
    (Buffer.roll_ok m) (tapes.inner m.bounds) _ _ f
    ⟨(wage hw).step, dial.size, dial.drift, by
      obtain ⟨_, hi⟩ := cold
      exact ⟨_, (hi.split.lower le_top).mono (fun _ => by unfold rate pay; dominance only)⟩⟩
  obtain ⟨r, answer⟩ := Rack.answer γ hw _ (slot.grow (by unfold Coal.toll; price only))
  let s : ℋ Stroke := ((dx, dB), (z.rem, M),
    (fun i => σ (birth i).slot • letter i + r.letter i), r.extra)
  have sends : Sends γ s σ := by
    refine ⟨dial.toGradual, fun {i} h => ?_⟩
    simp only [Stroke.sent, s, add_sub_cancel_left]
    exact (answer.letter h).widen (by
      unfold Stitch.margin slotWeight Coal.toll envelope
      dominance only)
  have sew : Sew m γ s := by
    have w := wage_cost hw 0
    have M_bd (i : ℋ ℤ) : K.g.Dom (M i) (rate γ (-0.01) (mark i)) := by
      evrw [dial.law.mono fun e => e i]
      refine (scale i trivial).sub ?_
      change K.g.Dom _ (envelope γ (mark i) * _)
      unfold scaleFee
      dominance only [dial.size (mark i)]
    refine ⟨⟨w.step, w.near, out.tiny.mono (fun _ => ?_), out.msg,
      fun x => (lift.rem x).mono ?_, fun i => (M_bd i).trans ?_⟩,
      fun x => (lift.rem x).mono ?_, fun i => (M_bd i).trans ?_, ⟨σ, sends⟩, answer.extra⟩
    all_goals
      simp only [trimSmall, trimOut, rate, pay, Winding.cost, Winding.slack]
      dominance only
  let ss : ℋ Strokes := fun _ => s
  obtain ⟨Q, p⟩ := Basis.wind.play (Canvas.playable (s := ss) hw (fun _ => sew))
  exact ⟨⟨ss, Q, σ, z, r⟩, ⟨hw, fun _ => sew, p⟩, dial, ⟨sends, cold, _, out⟩, ⟨_, mesh, lift⟩,
    .all rfl, answer, .all ⟨rfl, fun _ => rfl⟩⟩

end

/-! ## Interpreting tangent equations on stroke plots -/

section
variable [Epoch] {m : Mode} {γ : ℋ ℝ} {s : ℋ Strokes} {Q : ℋ Bobbin}

def SameGerm (f g : ℋ TenF) : Prop := Ev (∀ x ∈ wedge 50, f =ᶠ[𝓝 x] g)

lemma SameGerm.sub_right {f g : ℋ TenF} (h : SameGerm f g) (k : ℋ TenF) :
    SameGerm (f-k) (g-k) := h.mono fun h x hx => (h x hx).sub (.refl _ _)

lemma Rebate.same {f g : ℋ TenF} {c : ℝ} (h : Rebate m γ c f) (e : SameGerm f g) :
    Rebate m γ c g := by
  obtain ⟨r, B, a, b⟩ := h
  refine ⟨r, B, a, b.germ ?_⟩
  intro x hx
  change Ev (x ∈ wedge 50) at hx
  evt [e.sub_right (r ∘ chartInv), hx] with e hx
  exact e x hx

lemma wedge_wider [Basis] {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (le : a ≤ b)
    {x : ℋ (X 4)} (hx : Ev (x ∈ wedge a)) : Ev (x ∈ wedge b) := by
  obtain ⟨_, hg⟩ := Basis.wedge.geom
  evt [hx, hg]
  exact hg.mono ha hb le hx

variable [Canvas]

lemma Fabric.smooth (hs : Fabric m γ s Q) :
    Ev (∀ x ∈ wedge 50, CAt 6 (uncurry (s.clip Q)) (0, x)) :=
  Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    (Canvas.weft hs).smooth x hx 6 le_top

variable [Basis] [Rack]

lemma Fabric.offset (hs : Fabric m γ s Q) : Gap (gStar - s.clip Q 0) := by
  refine View.Null.trans (Rack.slot.change.restrict ?_) (Canvas.weft hs).base
  exact fun _ hx => ⟨wedge_wider (levN 50) (levN 60) (by norm_num) hx, .refl⟩

/-- Use a constant offset on the cloth to identify its base with the actual
metric. Then the recorded acceleration variations are exactly single and
mixed operators, even if we only identify the field responses as germs. -/
lemma Fabric.derivatives (hs : Fabric m γ s Q) {d : ℋ (Fin 2 → XState)}
    (hd : Ev (∀ i, (d i).M = (s i).M ∧
      ∀ x ∈ wedge 50, (d i).h =ᶠ[𝓝 x] s.h Q [i])) :
    SameGerm (s.acc Q (gStar - s.clip Q 0) [0]) (varF (d 0).h (d 0).M) ∧
    SameGerm (s.acc Q (gStar - s.clip Q 0) [0, 1])
      (varF (s.h Q [0, 1]) 0 + crossF (d 0) (d 1)) := by
  let r : ℋ TenF := gStar - s.clip Q 0
  have reg : Ev (∀ x ∈ wedge 50, CAt 6 r x) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
      View.Null.uc hs.offset x hx 6 le_top
  refine Ev.and_iff.mp ?_
  evt [hd, reg, hs.smooth, Rack.rule] with hd reg h rule
  let g := fun q => s.clip Q q + r
  have pd_g (i x) : pd i (fun q => g q x) = pd i (fun q => s.clip Q q x) := by
    ext q : 1
    simp only [g, Pi.add_apply, pd, fderiv_add_const]
  specialize rule g d (add_sub_cancel _ _) (fun i x hx =>
    ((hd i).2 x hx).mono fun y e => by rw [pd_g]; exact e) (fun x hx => ?_)
  · exact (h x hx).add ((reg x hx).comp _ contDiffAt_snd)
  have m_eq : pairAmp d = fun q => (s.atQ q).M := by
    funext q
    rw [pairAmp, (hd 0).1, (hd 1).1]; rfl
  constructor
  · intro x hx
    have a := rule.first 0 x hx
    rw [m_eq] at a
    exact a
  · intro x hx
    have a := rule.mixed x hx
    have e : (fun x => pds [0, 1] (fun q => g q x) 0) = s.h Q [0, 1] := by
      funext x
      change pd 0 (pd 1 (fun q => g q x)) 0 = _
      rw [pd_g]; rfl
    rw [m_eq, e] at a
    exact a

lemma one_axis {y : ℋ XState} {f : ℋ TenF} {c : ℋ Cast}
    (h : SetUp m γ y f c) :
    Rebate m γ (-0.03*a) (varF c.x.h c.x.M - c.s.pulse [0] - f ∘ chartInv) ∧
      Detects γ c.σ c.x.h := by
  let d : ℋ (Fin 2 → XState) := fun i => (c.s.h c.Q [i], c.frame, (c.s i).M)
  have e := h.fabric.derivatives (d := d) (.all (fun _ => ⟨rfl, fun _ _ => .refl _ _⟩))
  obtain ⟨u, v⟩ := Canvas.tangent h.fabric h.fabric.offset h.chosen
  exact ⟨u.same ((e.1.sub_right _).sub_right _), v⟩

end

/-! ## Pairing strokes -/

lemma pd_axis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 2 → E}
    (h : DifferentiableAt ℝ f 0) (i : Fin 2) :
    HasDerivAt (fun t => f (Pi.single i t)) (pd i f 0) 0 := by
  have a : HasDerivAt (fun t => Pi.single i t) (axis (X 2) i) (0 : ℝ) :=
    (ContinuousLinearMap.single ℝ (fun _ => ℝ) i).hasFDerivAt.hasDerivAt
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)

lemma pd_axis_prod {f : X 2 → TenF} {x : X 4}
    (d : DifferentiableAt ℝ (uncurry f) (0, x)) (i : Fin 2) :
    deriv (fun u => f (Pi.single i u) x) 0 = pd i (fun q => f q x) 0 :=
  (pd_axis (d.comp (f := fun q => (q, x)) 0
    (differentiableAt_id.prodMk (differentiableAt_const _))) i).deriv

section
variable [Epoch]

lemma Strokes.h_deriv [Cur] {s : Strokes} {Q : Bobbin} {x : X 4}
    (h : CAt 6 (uncurry (s.clip Q)) (0, x)) (i : Fin 2) :
    ∀ᶠ y in 𝓝 x, s.h Q [i] y = deriv (fun t => s.clip Q (Pi.single i t) y) 0 := by
  have hy : ∀ᶠ y in 𝓝 x, CAt 6 (uncurry (s.clip Q)) (0, y) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (CAt.ev_nat (n := 6) h)
  filter_upwards [hy] with y hy
  exact (pd_axis_prod (hy.diff (by norm_num)) i).symm

variable [Buffer] [Basis] [Ladder]

lemma Sew.promote {m : Mode} {γ : ℋ ℝ} {s : ℋ Stroke}
    (h : Sew m γ s) : Sew .high γ s := by
  have le : K.g.Dom m.cap Mode.high.cap := m.cap_solver
  exact { h with
    rig := { h.rig with
      tiny := h.rig.tiny.cost (m.good.le Mode.high.good (.all rfl) le (fun _ _ => .refl))
      small := fun x => (h.rig.small x).cost fun _ => le }
    small := fun x => (h.small x).cost fun _ => le }

variable [Canvas]

/-- Replay two strokes as the axes of a single fabric. Axis clips match
as plotted fields; differentiability identifies the germs. -/
lemma pair {m : Fin 2 → Mode} {d : ℋ (Fin 2 → XState)}
    (h : ∀ i, Atom (m i) 0 (d i)) :
    ∃ s Q, Fabric .high 0 s Q ∧ Ev (∀ i, (d i).M = (s i).M ∧
      ∀ x ∈ wedge 50, (d i).h =ᶠ[𝓝 x] s.h Q [i]) := by
  choose t F hf he using fun i => (h i).plot
  let s : ℋ Strokes := fun i => t i 0
  have sew (i) : Sew .high 0 (s i) := ((hf i).sew 0).promote
  obtain ⟨Q, play, links⟩ := Basis.wind.pair (Canvas.playable weight_zero sew)
    (fun i => (hf i).played) (fun i => (m i).bounds.mono And.right) (fun i => by
      evt []
      simp only [Strokes.shuttle, Strokes.at_single, s]
      exact fun _ => trivial)
  have fabric : Fabric .high 0 s Q := ⟨weight_zero, sew, play⟩
  refine ⟨s, Q, fabric, ?_⟩
  apply eventually_all.mpr
  intro i
  evt [he i, (hf i).smooth, fabric.smooth, links i] with ed ht hs link
  refine ⟨ed.2, fun x hx => ?_⟩
  rw [ed.1]
  filter_upwards [Strokes.h_deriv (ht x hx) 0, Strokes.h_deriv (hs x hx) i] with y e f
  rw [e, f]
  simp only [Strokes.clip, Strokes.at_single, link, s]

/-- Mixed equation: the slot term is just the mixed pulse. -/
lemma paired [Rack] [IsChorale] {m n : Mode} {x y : ℋ XState} :
    Atom m 0 x → Atom n 0 y →
    ∃ h flare : ℋ TenF, (wed 50 0).Band root (2*p) 0.0001 h ∧
      Slot 0 0.0001 flare ∧
      Rebate .high 0 0.0001 (varF h 0 + crossF x y - flare) := by
  intro hx hy
  let d : ℋ (Fin 2 → XState) := fun i => if i = 0 then x else y
  obtain ⟨s, Q, h, dt⟩ := pair (m := fun i => if i = 0 then m else n) (d := d)
    (by intro i; fin_cases i; exact hx; exact hy)
  obtain ⟨hb, r⟩ := Canvas.cross h h.offset
  refine ⟨_, _, hb, ?_, r.same ((h.derivatives dt).2.sub_right _)⟩
  have a := (Basis.coal.supply h.weight (Canvas.weft h).basket).charges [0, 1] le_rfl
  refine a.relax (fun _ _ _ _ => ?_)
  simp only [slotWeight, zero_mul, Real.exp_zero]
  dominance only

end

/-! ## Jump comparison and seal memory -/

section
open Gauge

lemma along {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : X 2 × E → F} {k : ℕ∞} {x : E} (h : CAt k f (0, x)) :
    CAt k (fun p : ℝ × E => f (Pi.single 0 p.1, p.2)) (0, x) :=
  ContDiffAt.comp (0, x) (by simpa using h)
    ((((ContinuousLinearMap.single ℝ (fun _ => ℝ) (0 : Fin 2)).contDiff.comp
      contDiff_fst).prodMk contDiff_snd).contDiffAt)

lemma axial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 2 × ℝ → E)} {t V : ℋ ℝ} {pc : ℋ ((Fin 2 ⊕ Unit) → ℝ)}
    (h : K.g.Sym ⊤ f (0, t) pc V) :
    Ev (DifferentiableAt ℝ (fun q => f (q, t)) 0) ∧
    K.g.Dom (pd 0 (fun q => f (q, t)) 0) (V * pc (.inl 0)) := by
  have d := h.uc.diff le_top
  exact ⟨d.mono (fun a => a.comp 0 (differentiableAt_id.prodMk (differentiableAt_const _))),
    ((h.pd (l := ⊤) (.inl 0) le_top).val).congr (d.mono (pd_inl 0))⟩

lemma axial_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ (X 2 → ℝ → E)} {t V : ℋ ℝ} {pc : ℋ ((Fin 2 ⊕ Unit) → ℝ)}
    (h : K.g.Sym ⊤ (uncurry fun q => f q - g q) (0, t) pc V)
    (j : Ev (DifferentiableAt ℝ (fun q => g q t) 0)) :
    K.g.Dom (pd 0 (fun q => f q t) 0 - pd 0 (fun q => g q t) 0) (V * pc (.inl 0)) := by
  obtain ⟨d, v⟩ := axial h
  refine v.congr ?_
  evt [d, j]
  exact eq_sub_iff_add_eq.mpr (by rw [← pd_add _ d j]; simp)

variable [Epoch]

lemma fvec_bd {x : ℋ FVec} {w : ℋ ℝ} (a : K.g.Dom x.low w) (b : K.g.Dom (x .scalar) w) :
    K.g.Dom x w := by
  let e := FVec.coords.toContinuousLinearEquiv
  have h : K.g.Dom (e x) w := a.prodMk b
  simpa using h.clm e.symm.toContinuousLinearMap

lemma acting [Basis] {d : ℋ (Source.Frame cfg)} {w : ℋ ℝ} (t : ℋ ℝ) (h : K.g.Dom d w) :
    K.g.Dom (Source.project ((uframe t).action d)) w := by
  refine Dom.clm ?_ Source.projectL
  obtain ⟨s, ks, vs, m⟩ := tapes.part.frame_compact
  obtain ⟨C, b⟩ := (ks.prod (isCompact_sphere 0 1)).exists_bound_of_continuousOn
    (f := uncurry Source.Frame.action)
    (fun x mx => ((vs _ mx.1).smooth_frameAction _).continuousAt.continuousWithinAt)
  have r : Ev (‖(uframe t).action d‖ ≤ |C| * ‖d‖) := by
    evt [m]
    have v : (uframe t).Valid := vs _ (m t)
    rw [← v.frameIso_apply]
    refine v.frameIso.toContinuousLinearMap.le_of_opNorm_le
      (ContinuousLinearMap.opNorm_le_of_unit_norm (abs_nonneg _) (fun x hx => ?_)) d
    change ‖v.frameIso x‖ ≤ _
    rw [v.frameIso_apply]
    exact (b (uframe t, x) ⟨m t, by simpa⟩).trans (le_abs_self _)
  dominance only [r, h]

def Cast.refs [Cur] (c : Cast) (t : ℝ) (q : X 2) := (c.s.atQ q).reference.slots t

namespace SetUp
open StableAttractors.Extensions

/-! Sampling geometry. -/

lemma axle_eq [Cur] (t : ℝ) : axle t = chart (X.cons t Cyl.focus) := by
  simp [axle, chart, chartOn, Source.chart, Source.Pose.event, Source.Pose.center]

abbrev Window (x : ℋ Event) (t : ℋ ℝ) :=
  K.Bd (-z) (chartInv x - X.cons t Cyl.focus)

lemma window_axis [Basis] [Ladder] [Buffer] (t : ℋ ℝ) : Window (axle t) t := by
  have v : Ev (chartInv (axle t) - X.cons t Cyl.focus = 0) := by
    evt [chart_left] with e
    rw [axle_eq, e _, sub_self]
  unfold Window; dominance only [v]

lemma window_place [Buffer] [Ladder] {t : ℋ ℝ} {x : ℋ Event} (w : Window x t) :
    Zoned (chartInv x) ∧ Close (x 0) t := by
  constructor
  · have a := w.dom.clm (X.tailL 3)
    simp only [map_sub, X.tailL_apply, X.tail_cons] at a
    apply zone_of_near
    refine mt far_iff.mp ?_
    change ¬ K.g.Dom _ ‖X.tail (chartInv x) - Cyl.focus‖
    dominance only [a]
  · have d : K.Bd (-z) (x 0 - t) :=
      .of_dom (w.dom.clm (ContinuousLinearMap.proj 0))
    unfold Close
    dominance only [d]

lemma air_sample [Basis] [Ladder] {b : ℋ Birth} {t : ℋ ℝ} (a : Air b t) {x : ℋ Event}
    (hx : Ev (x ∈ readSamples t)) : K.Lo (-1.15*p) (b.d (x 0)) := by
  have v : Ev (b.d t ≤ Real.exp rates.κ * b.d (x 0)) := by
    have e : Ev (K.val ^ (-z) ≤ 1) := by dominance only
    evt [hx, e]
    unfold Birth.d depth
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hx.1.2.trans e) Basis.good.pos.le]
  have pos (s : ℋ ℝ) : Ev (0 < b.d s) := .all (Real.exp_pos _)
  dominance only [v, a.2, pos t, pos (x 0)]

/-- Samples in the backward reading cone lie below (the angular
radius costs a smaller power than depth). -/
lemma sample_below [Basis] [Ladder] [Buffer] [IsEar]
    {t : ℋ ℝ} {x : ℋ Event} (hx : Ev (x ∈ readSamples t)) :
    Below (chartInv x) := by
  let y : ℋ Event := chartInv x
  have near : Ev (‖ocean.rel y‖ ≤ K.val ^ (-z)) := hx.mono fun m => m.2.2
  have v : Ev (0.1 * K.val ^ (-z) ≤ |ocean.v y|) :=
    hx.mono fun m => (le_neg.mpr m.2.1).trans (neg_le_abs _)
  suffices w : Wet y by
    change Below y
    refine bottom_of_near (mt far_iff.mp (by dominance only [near])) w (fun a => ?_)
    have wr : Weights rates := by obtain ⟨_, ok⟩ := ocean_sound.exists; exact ok.weights
    have r : K.Bd (-2*z) (ocean.ρ y) := by
      refine .of_dom ((wr.rho_dom_coord (θ := ocean.θ y)
        (.all (Real.rpow_nonneg K.pos.le _))).mpr ?_)
      intro i
      have d : Ev (‖ocean.θ y i‖ ≤ K.val ^ (-z)) :=
        near.mono fun e => (norm_le_pi_norm (ocean.rel y) i.succ).trans e
      dominance only [d, show αs rates i ≤ 0.1 from (rates_alpha i).2]
    dominance only [ocean_good.v_dom a, r, v, show (0 : ℝ) < 0.1 by norm_num]
  exact Basis.wedge.to_uncut (levN 20) level_top (by norm_num)
    (by evt [hx, readSamples_geom] with m g; exact (g _).2 m)

/-! Path and memory in the regular fields. -/

def g [Cur] (c : Cast) (u : ℝ) := c.s.regular (Pi.single 0 u)
def gd [Cur] (c : Cast) : TenF := fun x => deriv (fun u => g c u x) 0

open Cast (augment)

lemma augment_lab [Cur] {c : Cast} (p : c.z.pose = 0) (b : (c.s 0).bump = c.z.rem)
    (u : ℝ) : (augment c u).lab = g c u := by
  let r := c.s.atQ (Pi.single 0 u)
  have e : (augment c u).back = r.draft.back := by
    rw [← Draft.back_trim]
    have : (augment c u).pose = r.draft.trim.conf.pose := by
      change _ + u • c.z.pose = _
      rw [p, smul_zero, add_zero]
      rfl
    exact congrArg Source.unchart this
  have e' : (augment c u).rem = r.regular := by
    have rb : r.bump = u • (c.s 0).bump := by unfold r; rw [Strokes.at_single]; rfl
    rw [Stroke.regular, rb, b]
    rfl
  rw [Cfg.lab, e, e']
  rfl

variable [Ladder] [Buffer] [Basis] {m : Mode} {γ : ℋ ℝ} {y : ℋ XState}
  {f : ℋ TenF} {c : ℋ Cast} (h : SetUp m γ y f c)
include h

lemma refs (t : ℋ ℝ) :
    Ev (DifferentiableAt ℝ (c.refs t) 0) ∧
    K.g.Dom (pd 0 (c.refs t) 0) (1 * Winding.cost γ t 0) :=
  (axial (h.fabric.rig.healthy.direct.slots t) :)

lemma vel (t : ℋ ℝ) :
    Ev (c.vel t = (pd 0 (c.refs t) 0).1 + c.z.frame t) := by
  have d := (h.refs t).1
  evt [d]
  have z : HasDerivAt (fun u => u • c.z.frame t) (c.z.frame t) (0 : ℝ) := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (c.z.frame t)
  exact (((pd_axis d 0).fst_val.add z).deriv :)

lemma atom [Rack] [Canvas] : Atom m γ c.x := by
  refine ⟨⟨(Canvas.weft h.fabric).band 0, ?_, ?_⟩, _, _, h.fabric, .all ⟨rfl, rfl⟩⟩
  · intro i _
    let t : ℋ ℝ := earlyTime i
    apply fvec_bd
    · apply acting (d := c.vel t)
      evrw [h.vel t]
      obtain ⟨_, _, lift⟩ := h.lift
      refine Dom.trans (a := rate γ 0.0001 t) ?_
        ((wage_rate h.fabric.weight _).near (reads_end i).close)
      apply Dom.add
      · refine (((h.refs t).2.clm (ContinuousLinearMap.fst ..)).trans ?_)
        unfold rate pay Winding.cost Winding.slack
        dominance only
      · refine (lift.frame t).val.trans ?_
        unfold rate pay trimOut
        dominance only
    · refine (h.scale.size (mark i)).trans ?_
      change K.g.Dom _ (envelope γ (mark i) * _)
      dominance only
  · intro i _
    refine ((h.fabric.sew 0).scale i).trans ?_
    unfold rate pay
    change K.g.Dom _ (envelope γ (mark i) * _)
    dominance only

/-- Memory as seen from the birth slot agrees approximately with the
frame channel. Compare both to the reference slots, paying at the
(later) birth slot time for errors measured at early time. -/
lemma memory [Rack] {i : ℋ BID} (hi : Born i) :
    K.g.Dom ((c.s.coal i).memory 0 i (c.σ (birth i).slot) - c.x.F i.1)
      (rate γ (-10*p) (birth i).slot) := by
  let b : ℋ Birth := birth i
  let t : ℋ ℝ := b.early
  let a : ℋ ℝ := mark i.1
  let u : ℋ ℝ := b.slot
  let r : ℋ ℝ := rate γ (-10*p) u
  let v : ℋ (X 2 → Stage) := (c.s.coal i).stage
  let dv : ℋ (Source.Frame cfg) := (pd 0 (fun q => (v q).slots t) 0).1
  have timed : Timed b := Basis.roster_.timed hi
  have et : Ev (t = earlyTime i.1) := by evt [hi, Basis.roster_.early] with h l; exact l i h

  have past : K.g.Dom (envelope γ t) (envelope γ u) :=
    (wage h.fabric.weight).past (by
      evt [timed.time] with l
      exact le_add_of_nonneg_right (by linarith only [l.1]))
  have win : Harness.window b t := by
    have air : Air b t := timed.flight (by
      evt [timed.time] with l
      unfold t
      constructor <;> linarith only [l.1])
    unfold Harness.window
    dominance only [air.1]
  have vt := (h.fabric.rig.healthy.virtual b).time win
  apply fvec_bd
  · -- Slot geometry: virtual minus reference and lift correction are both cheap.
    have d : K.g.Dom (dv - c.vel t) r := by
      evrw [h.vel t]
      simp only [← sub_sub]
      obtain ⟨_, _, lift⟩ := h.lift
      refine Dom.sub ?_ ((lift.frame t).val.trans ?_)
      · have ds := axial_diff vt.slots (h.refs t).1
        refine (ds.clm (ContinuousLinearMap.fst ..)).trans ?_
        dsimp only [Sum.elim_inl, r, rate, Winding.cost, Winding.slack, pay]
        dominance only [past]
      · unfold r rate pay trimOut
        dominance only [past]
    obtain ⟨_, _, valid, m⟩ := tapes.part.frame_compact
    refine (acting t d).congr ?_
    evt [m, et]
    change Source.projectL ((uframe t).action (dv - c.vel t)) =
      Source.projectL ((uframe t).action dv) -
      Source.projectL ((uframe (earlyTime i.1)).action (c.vel (earlyTime i.1)))
    have V := valid _ (m t)
    rw [← et, ← map_sub]
    simp only [← V.frameIso_apply, map_sub]
  · -- Scalar part: slow dial and small virtual amplitude variation.
    change K.g.Dom (c.σ u + pd 0 (fun q => (v q).amp t) 0 - c.σ a) r
    have close : Close t a := by evrw [et]; exact (reads_end i.1).close
    have dist : K.Bd 0 (u-a) := by
      have d : K.Bd 0 (u-t) := by
        unfold u t Birth.slot slotLag
        simp only [add_sub_cancel_left]
        dominance only [K.log_mag]
      simpa using d.add (show K.Bd 0 (t-a) by dominance only [close])
    simp only [add_sub_right_comm]
    apply Dom.add
    · have past' := ((wage h.fabric.weight).near close.symm').trans past
      refine (h.scale.diff dist).trans ?_
      unfold r rate pay
      dominance only [past']
    · have d := axial_diff vt.amp (.all (differentiableAt_const _))
      simp only [Pi.one_apply, pd_const, sub_zero] at d
      refine d.trans ?_
      dsimp only [Sum.elim_inl, r, rate, Winding.cost, Winding.slack, pay]
      dominance only [past]

lemma regular {x : ℋ Event} (w : Zoned (chartInv x)) :
    K.g.Sym ⊤ (uncurry c.s.regular) (0, x)
      (Sum.elim (Winding.cost γ (x 0)) (fun _ => m.cap)) 1 := by
  have v : K.g.Sym ⊤ (uncurry c.s.regular) (0, chart (chartInv x))
      (Sum.elim (Winding.cost γ (x 0)) (fun _ => m.cap)) 1 := h.fabric.rig.regular w
  evrw [chart_right.mono (fun e => e x)] at v
  exact v

/-- Run the taper mesh comparison through the launched path. The exact
error derivative comes from lift action: augmenting the path does not
change pose, and its lab field uses exactly the lift bump. -/
lemma path :
    ∃ d : ℋ (ℝ → Source.Frame cfg), TaperKit y.F d ∧ Ev (MeshPath d (g c) c.path c.frame) := by
  obtain ⟨d, mesh, lift⟩ := h.lift
  have act := lift.act (Buffer.roll_ok m) h.fabric.rig.healthy.plot (.all (by
    intro
    rw [Strokes.at_zero, draft_zero]
    congr 1
    exact add_zero _))
  have gg : Ev (∀ t, CAt (cfg.N+4) (uncurry (g c)) (0, axle t)) := by
    refine Ev.forall_iff.mpr fun t => ?_
    have u := (h.regular (window_place (window_axis t)).1).uc (cfg.N+4) le_top
    push_cast at u
    exact u.mono fun b => along b
  have zz : Ev (∀ t, CAt 2 (uncurry c.path) (0, t)) := by
    refine Ev.forall_iff.mpr fun t => ?_
    have b := (h.fabric.rig.healthy.direct.frame t).uc 2 le_top
    evt [b, (lift.frame t).uc 2 le_top] with b z
    exact (along b).add (contDiffAt_fst.smul (z.comp (0, t) contDiffAt_snd))
  refine ⟨@d, mesh, ?_⟩
  evt [gg, zz, act, tapes.part.trim, Strokes.regular_zero c.s, tapes.part.axis_tape,
    lift.pose, h.correction]
    with gOk zOk line trim reg axis p b
  refine ⟨gOk, zOk, ?_, ?_, fun _ => rfl, ?_⟩
  · simp only [Cast.path, augment, Pi.single_zero, Strokes.at_zero, zero_smul, add_zero, draft_zero]
    change (uDraftOn tuned).trim.frame = _
    rw [trim]; rfl
  · intro t
    rw [g, Pi.single_zero, reg, axle_eq]
    have le : cfg.N + 2 ≤ kHost := by simp only [cfg, kHost]; price only
    funext l
    exact congrFun (axis t).symm ⟨l.1, l.2.trans le⟩
  · intro t
    specialize line t (Pi.single 0 1)
    have e (u : ℝ) : u • (Pi.single 0 1 : X 2) = Pi.single 0 u := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    simp only [zero_add, e] at line
    change HasDerivAt (fun u => (augment c u).error rates t) _ _ at line
    simp only [Cfg.error, augment_lab p b] at line
    exact line

/-! Comparison with actual readings. -/

/-- Through the order needed for moment cancellation we can absorb
all differentiation costs into price 1 on the window. -/
lemma regular_gd {t : ℋ ℝ} {x : ℋ Event} (w : Window x t) :
    K.g.Sym (root / 5 : ℕ) (gd c) x 1 (rate γ 1 t) := by
  obtain ⟨z, cl⟩ := window_place w
  let pc : ℋ (X 2) := Winding.cost γ (x 0)
  have a := h.regular z
  have s : K.g.Sym ⊤ (gd c) x (fun _ => m.cap) (1 * pc 0) := by
    refine ((a.pd (.inl 0) le_top).curryRight (fun _ _ => trivial)).congr ?_
    evt [a.uc 1 le_top] with d
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually d.ev_nat] with y dy
    exact (pd_axis_prod dy.diff1 0).trans (pd_inl 0 dy.diff1).symm
  refine .of_one_cost (s.uc.lower le_top) (fun l hl _ => (s.bound_iso l le_top).trans ?_)
  have le : l.length ≤ root / 5 := by exact_mod_cast hl
  have fee := (m.cap_glint.pow l.length).trans (Rich.fee_ok (by unfold highN; omega))
  unfold pay at fee
  unfold pc rate pay Winding.cost Winding.slack
  dominance only [fee, (wage h.fabric.weight).near cl]

variable [Canvas] [IsEar]

lemma hear {t : ℋ ℝ} {x : ℋ Event} (hx : Ev (x ∈ readSamples t)) :
    Ev (c.x.h x = pd 0 (fun q => c.s.regular q x) 0) := by
  evt [(Canvas.weft h.fabric).inner, sample_below hx] with a b
  change pd 0 (fun q => c.s.clip c.Q q x) 0 = _
  apply pd_congr
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (a x b)] with q h using h

/-- Moment cancellation: tape from the regular lab field variation
agrees to high accuracy with tape from the actual packet reading. The
atom field matches that variation at samples by the exact inner identity. -/
lemma compare (t : ℋ ℝ) :
    Ev (CAt (cfg.N+2) (packetRead c.x.h) (axle t)) ∧
      K.g.Dom (tape (cfg.N+2) (gd c) (axle t) - tape (cfg.N+2) (packetRead c.x.h) (axle t))
        (rate γ (-0.01 - gain) t) := by
  have ax : Ev (axle t ∈ readZone) := by evt [readZone_axis] with a; rw [axle_eq]; exact a _
  have e : Ev (Set.EqOn c.x.h (gd c) (readSamples t)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have d := (h.regular (sample_below hx).zoned).uc.diff le_top
    evt [h.hear hx, d] with a b
    exact a.trans (pd_axis_prod b 0).symm
  obtain ⟨s, r⟩ := packetRead_cmp (s := t) ax (.all rfl) e (fun _ w => h.regular_gd w)
  refine ⟨by simpa using s.uc (cfg.N+2) le_top, Dom.pi ?_⟩
  rintro ⟨l, hl⟩
  have le : (l.length : ℕ∞) ≤ (cfg.N+5 : ℕ) := by exact_mod_cast (show l.length ≤ cfg.N+5 by omega)
  refine ((r.bound_one l le).neg.congr ?_).trans ?_
  · evt [s.uc l.length le_top, r.uc l.length le] with a b
    have g' : CAt l.length (gd c) (axle t) := by simpa using! a.sub b
    exact (congrArg Neg.neg (pds_sub l a g')).trans (neg_sub ..)
  · unfold rate pay
    dominance only

variable [Rack]

lemma jumps : (streamV γ).Bd (-0.01-gain) (jump c.x - y.F) := by
  intro i _
  obtain ⟨d, m, path⟩ := h.path
  apply fvec_bd
  · refine m.advance path (h := c.x.h) (i := i) (fun t e => ?_) c.x.M
    exact ⟨(h.compare t).1, (h.compare t).2.trans
      ((wage_rate h.fabric.weight _).near (ReadsAt.close e))⟩
  · refine Dom.zero.congr ?_
    evt [h.scale.recur] with r
    change 0 = c.σ (mark i) - c.σ (mark (i-1)) - (c.s 0).M (i-1) - y.F i .scalar
    rw [r i]; ring

/-- Seal the slot response: the exact virtual-stage samples and laws
on the flight are the ones played here. -/
lemma matches_coal {i : ℋ BID} (hi : Born i) :
    Coal.Match γ c.reply c.x 0 i (c.s.coal i) (c.σ (birth i).slot) := by
  have time := Basis.roster_.timed hi
  have vir := h.fabric.rig.healthy.virtual (birth i)
  refine ⟨?_, ?_, ?_, ?_, h.memory hi⟩
  · refine (h.scale.size _).trans ?_
    unfold Coal.charge envelope
    dominance only
  · evt [h.sends] with e
    intro z
    simp only [Strokes.coal, Strokes.at_single, Stroke.msg]
    rw [← e.2 i, ← e.1]
    exact ⟨rfl, rfl⟩
  · refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht =>
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    evt [h.hear hx, vir.turn (air_sample (time.flight ht) hx)] with e t
    exact e.trans (congrArg (fun f => pd 0 f 0)
      (funext fun q => (t.self_of_nhds q x rfl).1.symm))
  · refine Ev.forall_iff.mpr fun z => Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have l : K.Lo (-1.15*p) ((birth i).d (x 0)) := by dominance only [(time.flight hx).2]
    evt [vir.turn l, vir.frozen, Basis.align.base] with t f g
    let q : X 2 := Pi.single 0 z
    have g' : (c.s.atQ 0).stage (birth i) = hearth := by rw [Strokes.at_zero]; exact g.2.1 _
    have base : hearth.fr.lam = 0 ∧ hearth.fr.f = 0 := by rw [← g']; exact f 0
    exact ⟨(t.self_of_nhds q x rfl).2.trans (by
      change hearth.fr.a x + scaleAux (c.s.atQ (Pi.single 0 z)).M x = _
      rw [Strokes.at_single]
      change hearth.fr.a x + scaleAux (z • c.x.M) x = _
      rw [scaleAux_smul]; rfl), congrFun ((f q).2.trans base.2.symm) _,
      congrFun ((f q).1.trans base.1.symm) _⟩
end SetUp
end

/-! ## Soft bounds and shade -/

section
open Fourth.Opt
variable [Epoch] [IsChorale]

lemma HasShade.add {x y : ℋ XState} {c : ℝ}
    (hx : HasShade c x) (hy : HasShade c y) : HasShade c (x+y) := by
  obtain ⟨b, B, h, m, s, v, p⟩ := hx
  obtain ⟨b', B', h', m', s', v', p'⟩ := hy
  refine ⟨b+b', B+B', h+h', ?_,
    ⟨fun _ z => (s.regular _ z).add (s'.regular _ z), ?_, ?_, ?_⟩,
    v.add v',
    fun _ z => (p.host_bulk _ z).add (p'.host_bulk _ z),
    fun _ z => (p.host_front _ z).add (p'.host_front _ z), ?_, ?_⟩
  · change CPDisp _ (x.h + y.h - _)
    simp only [add_sub_add_comm]
    exact m.add m'
  · evt [s.under, s'.under] with e f
    exact fun _ z => congrArg₂ (·+·) (e _ z) (f _ z)
  · evt [s.inner, s'.inner] with e f
    exact fun _ z => congrArg₂ (·+·) (e _ z) (f _ z)
  · intro x h k l
    simp only [add_sub_add_comm]
    exact (s.deep x h k l).add (s'.deep x h k l)
  · intro x z
    evt [p.off x z, p'.off x z] with e f
    exact fun z => congrArg₂ (·+·) (e z) (f z)
  · intro l hl
    obtain ⟨a, s⟩ := p.trace l hl
    obtain ⟨a', s'⟩ := p'.trace l hl
    refine ⟨⟨a.p+a'.p, a.h+a'.h⟩, fun x hx z => ?_⟩
    have t := s x hx z
    have u := s' x hx z
    refine ⟨?_, ?_, ?_, t.p.add u.p, fun θ n => (t.h θ n).add (u.h θ n)⟩
    · evt [t.value, u.value] with e f
      simp only [Pi.add_apply, add_sub_add_comm, e, f]
      abel
    · evt [t.periodic, u.periodic] with e f
      exact fun θ => congrArg₂ (·+·) (e θ) (f θ)
    · evt [t.zero, u.zero] with e f
      intro hz
      simp [(e hz).1, (e hz).2, (f hz).1, (f hz).2]

lemma HasShade.smul {x : ℋ XState} {c d c' : ℝ} {r : ℋ ℝ}
    (hx : HasShade c x) (hr : K.Bd d r) (le : c+d ≤ c') : HasShade c' (r • x) := by
  obtain ⟨b, B, h, m, s, v, p⟩ := hx
  have dom : K.g.Dom (K.val ^ d * K.val ^ c) (K.val ^ c') := by dominance only [le]
  have hr' : K.g.Dom r (K.val ^ d) := by dominance only [hr]
  refine ⟨r • b, r • B, r • h, ?_,
    ⟨fun _ z => (Gauge.Sym.smul (.const hr') (s.regular _ z)).mono dom, ?_, ?_, ?_⟩,
    (v.const_smul hr).grow (add_comm c d ▸ le),
    fun _ z => (Gauge.Sym.smul (.const hr') (p.host_bulk _ z)).mono dom,
    fun _ z => (Gauge.Sym.smul (.const hr') (p.host_front _ z)).mono dom, ?_, ?_⟩
  · change CPDisp _ (r • x.h - _)
    simp only [← smul_sub]
    exact (m.smul hr).grow le
  · evt [s.under] with e
    exact fun _ z => congrArg (r • ·) (e _ z)
  · evt [s.inner] with e
    exact fun _ z => congrArg (r • ·) (e _ z)
  · intro x h k l
    simp only [← smul_sub]
    exact (Gauge.Sym.smul (.const hr') (s.deep x h k l)).mono (by dominance only [le])
  · intro x z
    evt [p.off x z] with e
    exact fun z => congrArg (r • ·) (e z)
  · intro l hl
    obtain ⟨a, s⟩ := p.trace l hl
    refine ⟨⟨r • a.p, r • a.h⟩, fun x hx z => ?_⟩
    have t := s x hx z
    refine ⟨?_, ?_, ?_, (Gauge.Sym.smul (.const hr') t.p).mono dom,
      fun θ n => (Gauge.Sym.smul (.const hr') (t.h θ n)).mono (by dominance only [le])⟩
    · evt [t.value] with e
      simp only [Pi.smul_apply, ← smul_sub, e, smul_add]
    · evt [t.periodic] with e
      exact fun θ => congrArg (r • ·) (e θ)
    · evt [t.zero] with e
      intro hz
      simp [(e hz).1, (e hz).2]

variable [Canvas]

lemma shaded [Ladder] {x : ℋ XState} (hs : Served Atom .low @x) : HasShade 0.02 x := by
  obtain ⟨v, hv, rfl⟩ := hs
  refine HasShade.smul (c := 0.0001) (d := 0.01) ?_ (by unfold pay; dominance only) (by price only)
  change Hull _ @v at hv
  induction hv with
  | add _ _ a b => exact a.add b
  | scale _ a => exact a.smul (d := -gain) (by unfold pay; dominance only) (by price only)
  | @basic v h =>
    obtain ⟨s, Q, f, e⟩ := h.plot
    obtain ⟨b, B, g, m, o⟩ := (Canvas.shape f).2
    refine ⟨b, B, g, ?_, o⟩
    evrw [e.mono And.left]
    refine m.relax (fun _ _ _ _ => ?_)
    unfold envelope slotWeight
    dominance only

end

section
variable [Epoch] [Basis] [Ladder] [Buffer] [Rack]

lemma lit {x : ℋ (X 4)} (hx : Ev (x ∈ wedge 50)) (hc : Clear x) : Light x := by
  obtain ⟨δ, hp, hl, h⟩ := hc
  have hoff := (Basis.wedge.off_iff x (levEv 55)).mpr
    ⟨δ, hp, hl, h.mono fun h y hy => h y (.inl hy)⟩
  refine ⟨⟨(cleat_inv hx).on, ((Basis.wedge.off_actual x).mp hoff).norm⟩, ?_⟩
  obtain ⟨_, hm, hs⟩ := Basis.wedge.margin (levN 50) (levN 58) (by norm_num) hx hoff
  have hsml : Ev (shutter ^ (0.8 : ℝ) ≤ δ) := by unfold shutter; dominance only [hp, hl]
  refine ((Rack.sky .interior _ hm x hs ?_).unseen x (by simp only [sub_self]; exact .zero)).mono
    fun h bad => h ⟨trivial, bad⟩
  evt [hsml, h]
  exact fun l hl t ht => hsml.trans (h _ (.inr ⟨l, hl, t, ht, rfl⟩))

lemma clearance [Canvas] [IsChorale] : Clearance := by
  refine ⟨?_, shaded⟩
  intro x hx
  obtain ⟨s, Q, f, e⟩ := hx.plot
  refine (((Canvas.shape f).1.weaken ?_ le_rfl le_rfl le_rfl).congr (e.mono fun h => h.1.symm))
  intro y hy
  have l := lit hy.1 hy.2
  refine ⟨⟨l.1.1, l⟩, ?_⟩
  change K.g.Dom 1 (Real.exp (0 * y 0))
  simp only [zero_mul, Real.exp_zero]
  exact .refl

end

/-! ## End of construction -/

section
variable [Epoch] {γ : ℋ ℝ}

lemma Rebate.mono {m : Mode} {c d : ℝ} {f : ℋ TenF}
    (h : Rebate m γ c f) (le : c ≤ d) : Rebate m γ d f := by
  obtain ⟨r, B, hi, he⟩ := h
  refine ⟨r, B, ⟨hi.split.mono ?_, hi.germ⟩, he⟩
  intro
  unfold rate pay
  dominance only [le]

lemma field_sub : (wed 50 γ).Sub (globalV γ) :=
  fun _ _ => ⟨trivial, .refl⟩

lemma lossless [Basis] : (wedS 20 γ).Sub (wedS 50 γ) := by
  -- Abstract first to avoid a defeq slowdown in fresh kernel replay.
  have sub {d e : View K (X 4)} (h : ∀ x : ℋ (X 4), d.has x → e.has x) :
      ((stateV d).growth γ).Sub ((stateV e).growth γ) :=
    ⟨fun x hx => ⟨h x hx, .refl⟩, .refl, .refl⟩
  apply sub
  intro x hx
  exact wedge_wider (levN 20) (levN 50) (by norm_num) hx

end

section
variable [Epoch] [Canvas] [Ladder] [Basis] [Buffer] [IsChorale] [IsEar] [ScaleOK]
  [cfg.Ready] [Rack]

/-- Atomic step. Shot cancellation uses the reply strike once we've
established matching. Then re-enter a contracted box. -/
lemma step {m : Mode} {γ : ℋ ℝ} {y : ℋ XState} (hw : Weight γ) (hy : Box m γ y) :
    ∃ x z : ℋ XState, Atom m γ x ∧ Box m γ z ∧
      Works γ 0.0001 (-200*theta) x (y - pay (-gain) • z) := by
  obtain ⟨f, hf⟩ := hy
  obtain ⟨c, hc⟩ := launch hw hf
  have cast := Canvas.weft hc.fabric
  have ax := hc.atom
  obtain ⟨r, detect⟩ := one_axis hc
  have scale := fee hw hc.scale detect ax.band.h
  obtain ⟨v, sv, e⟩ := hc.answers.strike (u := c.x) 0
    (ax.band.cap.weaken lossless (by price only)) cast.basket (fun _ hi => ⟨_, hc.matches_coal hi⟩)
  have admitted := reenter (d := -gain) (y := y) ax.band
    (r.mono (by price only)) (sv.grow (by unfold Coal.toll; price only))
  have eqn := e.weaken field_sub (n' := root) (by omega) le_rfl
    (b' := -200*theta) (by price only)
  specialize admitted (eqn.congr ?_) hc.jumps scale
  · evt []
    symm
    change varF c.x.h c.x.M - shot c.x - y.h -
      (varF c.x.h c.x.M - c.s.pulse [0] - f ∘ chartInv) - v =
      c.s.pulse [0] - (y.h - f ∘ chartInv) - shot c.x - v
    abel
  obtain ⟨z, hz, e⟩ := admitted
  exact ⟨_, z, ax, hz, e⟩

end

section
variable [Epoch] [Buffer] [Canvas] [Rack] [Ladder] [Basis] [IsChorale]

/-- Mixed response. Take just the metric from the paired response,
leaving all other channels (and shot) as residual. -/
lemma mix {m n : Mode} {s t : ℋ XState} (hs : Atom m 0 s) (ht : Atom n 0 t) :
    ∃ x z : ℋ XState, Box .high 0 z ∧
      Works 0 0.001 (-200*theta) x (-crossState s t - pay 0.011 • z) := by
  obtain ⟨h, flare, hb, hp, r⟩ := paired hs ht
  let x : ℋ XState := State.field h
  have hw : Weight 0 := weight_zero
  have bx : Bounded 0 0.0001 x := .field hb
  have loose : (wedS 20 0).Band 0 2 0.0001 x :=
    bx.weaken lossless (Nat.zero_le _) (by price only) le_rfl
  have jump_ : (streamV 0).Bd (-0.01+0.011) (nominal x - -crossState s t).F :=
    ((Rack.discrete.1 hw loose).mono (by price only)).congr (Ev.all <| by
      intro
      change jump x = jump x - -0
      simp)
  have scale_ : (streamV 0).Bd (-0.01+0.011) (nominal x - -crossState s t).M :=
    ((Rack.m.coeff hw loose.h.bd).neg.mono (by price only)).congr (Ev.all <| by
      intro
      change -scaleCoeff x.h = 0 - scaleCoeff x.h - -0
      simp)
  have hp' : Slot 0 (slotSize+0.011) (flare + (-1 : ℝ) • shot x) :=
    (hp.grow (by price only)).add
      (((Rack.discrete.2.slot hw loose).smul (r := -1) (c' := 0) (by dominance only)).grow
        (by price only))
  refine ⟨x, reenter (bx.grow (by price only)) (r.mono (by price only)) hp' ?_ jump_ scale_⟩
  refine View.Band.zero.congr ?_
  evt []
  change 0 = varF h 0 - shot x - -crossF s t -
    (varF h 0 + crossF s t - flare) - (flare + (-1 : ℝ) • shot x)
  rw [neg_smul, one_smul]
  abel

end

-- end internal

/-- Canvas suffices for atomic resolution and the extra shape conclusions. -/
public theorem engine : Usually (Canvas → Atomic Box Atom ∧ Clearance) := /-impl-/ by
  generic e =>
    intro hc
    have : Basis := demand% Basis.usually
    have : Ladder := demand% ladder
    have : Buffer := demand% buffer
    have : IsChorale := demand% isChorale
    have : IsEar := demand% isEar
    have : ScaleOK := demand% scaleOK
    have : cfg.Ready := demand% ready
    have : Rack := demand% Rack.usually
    exact ⟨⟨box_narrow, fun _ => box_wide, fun _ => box_bd, fun _ hx => hx.band,
      clearance.soft, step, mix⟩, clearance⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
