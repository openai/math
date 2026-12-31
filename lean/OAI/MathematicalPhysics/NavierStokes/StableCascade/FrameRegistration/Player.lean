module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Circuit
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Survey
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
import OAI.Analysis.AsymptoticField.ValuationHistory.Slice
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Geometry

/-!
# Posing during play

Make the stage in the model. The pose rule is pointwise on its readouts,
but here inputs and outputs are full histories.

* Finish checking hardware: wind identities. Put the hardware
  together. Representative fidelity on snapshots grants existence
  of output histories in the model.
* Prefix agreements: check directly, using programmability.
* Differentiable stage calculus follows from the Survey by a norming-set
  argument. We get differentiation on the whole input bench (slightly
  larger than the required domain). Indeed the jet estimates on each
  snapshot imply Taylor estimates uniform in timestamp; so differentiability
  can be tested by arbitrary snapshots.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Wind check

The Slot plays regular and singular (from cavity child's issue)
slot winds; how do they appear in Main? Two steps:

1. In current coordinates: regular by the explicit boosted pull
   in the pose rule; singular by composition of placements and
   hence just the child packet placed through C alone.
2. In intrinsic coordinates: both by similarity, including a
   velocity subtraction on the regular term again. In the
   intrinsic frame Main thus encounters precisely regular
   (both narrow and wide versions) and singular as predicted
   in the feed. This uses the synchronized rate and the exact
   axis motion.

Finishes all required gear identities for the hardware.
-/

namespace StableCascade.FrameRegistration.Raw.OnAir
open Analysis.AsymptoticField Set Ribbon
open scoped FastVector

variable [Scale] [Params] [Score] [Registry]
variable {i : ℕ} {s : Radio i} {x : Input} {t : ℝ} {b : Bundle}
local notation "shot" => snap s x

/-! ### What Main sees -/

variable (h : OnAir s x b)
include h

lemma pull (ht : t ∈ main i) (v y) :
    (mainRide b t).plan (α b t • v) y =
      a b t • (m b)⁻¹ • ((F b t).vel v (z b t + m b • y) - zBoost b t) := by
  obtain ⟨_, l, R, c⟩ := h.axis ht
  have place : (P b t).seat.place y = (F b t).space (z b t + m b • y) := by
    rw [Frame.seat_place,
      Frame.space, l, R, c, Frame.space_add, map_smul, mul_smul]
  simp only [Ride.plan, Pi.smul_apply, Ride.boost, mainRide, zero_apply, zero_add]
  rw [place, Frame.seat_inv, l, R, sub_add_eq_sub_sub, ← smul_sub, smul_apply,
    map_sub, map_smul, map_smul, (F b t).rot.transpose_apply]
  have e : ((F b t).l * m b)⁻¹ * (a b t * (F b t).l) = a b t * (m b)⁻¹ := by
    rw [mul_inv]
    field_simp [(F b t).ne]
  have d : ((F b t).l * m b)⁻¹ * α b t = a b t * (m b)⁻¹ * (F b t).l := by
    rw [h.speed ht, sq, mul_comm _ (a b t), ← mul_assoc (a b t), ← mul_assoc, e]
  rw [smul_sub, smul_smul, d, smul_smul, e, smul_smul, smul_sub, mul_smul _ (F b t).l]
  rfl

/-! ### Singular feed -/

lemma center (ht : t ∈ cavity i) :
    WithLp.toLp 2 ((feed b).2.2.1 t) = (C i b t).c - z b t := by
  rw [h.child_pos ht, h.z_eq (main_active (cavity_main ht))]
  change WithLp.toLp 2 ((lookFeed (feed b) t).2.2.1) = _
  rw [h.feeds]
  exact congrArg _ (ite_eq_left ht)

lemma singular_eq (ht : t ∈ main i) (y) :
    (m b)⁻¹ • (F b t).pull (singular i b t) (z b t + m b • y) =
      mainSingular i (feed b) t y := by
  unfold singular mainSingular
  split
  · rw [Frame.pull_zero, Pi.zero_apply, smul_zero, Pi.zero_apply]
  next ht' =>
    have at_y :
        z b t + m b • y =
          (C i b t).space
            (Age.R.n i • (m b • y - WithLp.toLp 2 ((feed b).2.2.1 t))) := by
      rw [h.center ⟨not_lt.mp ht', ht.2⟩, Frame.space]
      change _ = (C i b t).c + (Age.R.n i)⁻¹ • Age.R.n i • (m b • y - ((C i b t).c - z b t))
      rw [inv_smul_smul₀ (Age.R.good i).pos.ne']
      abel
    rw [arm, Frame.symm_comp, Frame.pull_comp,
      Frame.pull_pull_symm, at_y,
      Frame.pull_symm_space, show (C i b t).l = (Age.R.n i)⁻¹ from rfl,
      inv_inv, smul_smul, div_eq_inv_mul]
    rfl

/-! ### Regular feeds -/

lemma visc :
    (feed b).2.1.2 = ((m b)⁻¹ ^ 2, (m b)⁻¹ ^ 2) := by
  have e : (feed b).2.1.2 = (viscosity (s.σ x.1), viscosity (s.σ x.1 + x.2.2.2.1)) :=
    congrArg (fun p => p.2.1.2) (h.feeds 0)
  rw [e, h.m_eq, h.dry, Prod.fst_zero, add_zero]
  rfl

lemma output (ht : t ∈ main i) :
    atSmall i ((feed b).1.1 t) = atLarge i (shot t).wide := by
  have narrow : (feed b).1.1 t = (shot t).narrow :=
    (congrArg (fun p => p.1.1) (h.feeds t)).trans (ite_eq_left ht)
  have offset : (shot t).offset = 0 := by simp [snap, h.dry]
  rw [narrow, Sample.narrow, offset]
  simp only [Mask.cut, ite_self, add_zero]
  change atSmall i (resize i _) = _
  funext y
  rw [atSmall, atLarge, resize, VJet.eval_scale, div_eq_inv_mul, mul_smul,
    smul_inv_smul₀ (scalePower_pos ..).ne']

lemma wide (ht : t ∈ main i) (h_wide : wideStart i ≤ t) :
    atLarge i ((feed b).1.2 t) = atSmall i ((feed b).1.1 t) := by
  have wide : (feed b).1.2 t = (shot t).wide :=
    (congrArg (fun p => p.1.2) (h.feeds t)).trans (ite_eq_left ⟨h_wide, ht.2⟩)
  rw [wide, h.output ht]

lemma seen (ht : t ∈ main i) :
    current b t = (shot t).current :=
  congrArg Prod.fst (h.first (main_active ht))

variable [HarmTheory] [HarmColAlgebra]

omit [Score] [Registry] h in
private lemma oriented (r : ℝ) (ω l c u j y) :
    atLarge i (r • reorient (rc i)⁻¹ (ω, l, c, u) j) y =
      r • transp (rot ω) (atLarge i j (WithLp.toLp 2 c + l • rot ω y) - WithLp.toLp 2 u) := by
  rw [atLarge, show ∀ (k : HighJet) z, (r • k).eval z = r • k.eval z from
    fun k z => map_smul (VJet.evalL z) _ _, eval_reorient]
  rfl

lemma current_eq (ht : t ∈ main i) :
    atLarge i (current b t) = (F b t).vel (atLarge i (regular b t)) := by
  have ac := main_active ht
  funext y
  rw [Frame.vel, Frame.space, h.F_l ac, h.F_view ac,
    (h.slot_life (main_life ht)).1, h.seen ht]
  exact oriented ..

lemma regular_feed (ht : t ∈ main i) (y) :
    (m b)⁻¹ • (atLarge i (current b t) (z b t + m b • y) - zBoost b t) =
      atSmall i ((feed b).1.1 t) y := by
  have ac := main_active ht
  rw [h.output ht, Sample.wide, h.after, mul_zero, zero_smul, add_zero, h.z_eq ac, h.zBoost_eq ac,
    h.seen ht, ← h.size t]
  have e := oriented (i := i) (shot t).m⁻¹ 0 (shot t).m (shot t).z (shot t).zBoost (shot t).current y
  simpa using! e.symm

lemma narrow (ht : t ∈ main i) :
    (mainRide b t).plan (α b t • Air i b t) =
      a b t • (atSmall i ((feed b).1.1 t) + mainSingular i (feed b) t) := by
  funext y
  rw [h.pull ht, Air, Frame.vel_add, ← h.current_eq ht,
    Pi.add_apply, add_sub_right_comm,
    smul_add, h.singular_eq ht, h.regular_feed ht]
  rfl

/-! ## Hardware conclusion -/

theorem geared (floor : ∀ t ∈ main i, 1 / 2 ≤ a b t) : Geared i x b where
  phase := h.phase
  regular_eq := h.regular_eq
  portJ_eq := by
    intro t ht
    rw [h.issue]
    simp only [cargo, Mask.cut, ht.2, and_true, ← not_le, ite_not]
  slow := fun ht => (h.dawn ⟨ht.1, ht.2.trans
    (lt_trans (by norm_num) (Age.R.good i).one_lt_last)⟩ ht.2.le).1
  speed := h.speed
  rate := h.rate
  current_eq := h.current_eq
  fixed := h.fixed
  viscosity := h.visc
  axis := h.axis
  narrow := h.narrow
  wide := h.wide
  moves := h.moves floor
  issue := h.issue_center
  issued := h.issued
  armMoves := h.arm_moves floor
  toMainMoves := h.landing.1
  toMainRefl := h.landing.2 _
  sideMoves := h.handing.1
  sideRefl := h.handing.2 _

end StableCascade.FrameRegistration.Raw.OnAir

/-! ## Running the motor -/

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField StableCascade

namespace Raw

open scoped FastCol FastNormed FastRealJet Strings.FastTriple FastVector

variable [Scale] [pr : Params] [Score] [Beacon] [Registry]
  [Anchor] [Beacon.Price] [Registry.Law]
  [HarmTheory] [HarmColShift] [HarmColAlgebra]

set_option synthInstance.maxSize 2000 in
private theorem engine :
    ∃ _ : Motor, ∃ _ : Motor.Transmits, ∃ f : FrameRegistration.Input.X → FrameRegistration.Bundle.X,
      (∀ x t, FrameRegistration.look (f x) t = display x t) ∧
      RepOn Motor.run f Set.univ ∧
      (Ev i, Motor.Service i) := by
  obtain ⟨s, hs⟩ := tunable_exists
  choose run show_run using transmit_packs hs
  have tr := transmit_signal hs
  let : Motor := ⟨run⟩

  have snap {x₀ x} (hx : Represents x₀ x) (t : RepresentativeSequence ℝ) :
      Represents (fun i => look (run i (x₀ i)) (t i)) (display x (Hyper.mk t)) := by
    simp only [show_run]
    exact tr.rep hx rfl

  -- Read off the model output on every input
  choose f _ eq using fun x => reads.lift (snap (represents_reprSeq x))
  refine ⟨inferInstance, ⟨s, hs, show_run⟩, f, eq, fun {x₀ x} _ hx => ?_, ?_⟩
  · obtain ⟨b, hb, he⟩ := reads.lift (snap hx)
    have : b = f x := reads.ext fun t => (he t).trans (eq x t).symm
    exact this ▸ hb

  -- Raw guarantees
  filter_upwards with i

  have on {x : Input} (hx : x.2.2.2 = 0) : OnAir (s i) x (run i x) := ⟨hx, show_run _ _⟩
  refine ⟨?_, fun hx hy => (on hx).rates (on hy),
    fun hx hy => (on hx).currents (on hy),
    fun hx hy => (on hx).whole (on hy), ?_⟩
  · exact fun hx floor => (on hx).geared (fun t _ => floor t)
  intro ε he
  have h := (tr.flick i).congr (show_run i)
  obtain ⟨c, hc⟩ := h.osc ε he
  refine ⟨c, fun x hx small t ht u hu agree match_ => ?_⟩
  rw [← dist_eq_norm]
  exact (hc x ⟨hx, small⟩ t u ⟨ht, hu, match_⟩ agree).le

end Raw

end StableCascade.FrameRegistration

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField Set RegularStages Score Beacon Registry Mask
open scoped FastCol FastNormed FastRealJet Strings.FastTriple

variable [Scale] [Params] [Score] [Beacon] [Registry]

/-- The pose stage runs the pose rule snapshot by snapshot. -/
public class Plays [Ops] : Prop where
  look (x t) : look (Ops.pose.out x) t = display x t

namespace Player

/-! ## Delivery -/

variable {x y : Input.X} {t : Tm}

public lemma early (ht : t ∈ Ico 0 0.055) (x : Input.X) :
    (shoot x t).slotting = (H t + x.1 t, 0, 0) := by
  have lt : t < 1 := ht.2.trans (by norm_num)
  have live : t ∈ Age.life := ⟨ht.1, lt.trans Age.good.one_lt_last⟩
  have hcol : t.col ≤ 0.126 :=
    (Age.slow_of_life live).moderate.represents.le (Hyper.projectsTo_ofScientific ..)
      (ht.2.le.trans (by norm_num))
  obtain ⟨e, e'⟩ := Ramp.rise_off (show (0 : 𝓡) < 0.002 by norm_num) hcol
  unfold Sample.slotting cut
  simp [Sample.regular, Sample.excess, Sample.warp, Sample.step, Sample.step', shoot, cut,
    live.1, live.2, not_le.mpr lt, e, e']

section
variable {bx by' : Bundle.X}
variable (dx : ∀ t, look bx t = display x t) (dy : ∀ t, look by' t = display y t)
include dx dy

private lemma first_two (h : ∀ t ∈ Ico 0 0.055, (shoot x t).slotting = (shoot y t).slotting) :
    bx.2.1 = by'.2.1 := by
  apply (jetReads.pair jetReads).ext
  intro s
  change (look bx s).2.1 = (look by' s).2.1
  rw [dx, dy]
  simp only [display, Sample.print, bundle, Sample.gear]

  apply Prod.ext
  · exact cut_eq fun hs => congrArg _ (h s ⟨le_trans (by norm_num) hs.1, hs.2⟩)
  · exact cut_eq fun hs => congrArg _ (h s ⟨hs.1, hs.2.trans (by norm_num)⟩)

private lemma delivery (hk : EqOn x.1 y.1 (Ico 0 0.055)) : Delivery bx by' := by
  have h s (hs : s ∈ Ico 0 0.055) : (shoot x s).slotting = (shoot y s).slotting := by
    rw [early hs, early hs, hk hs]
  refine ⟨first_two dx dy h, ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩⟩
  · change (look bx s).1.1.1 = (look by' s).1.1.1
    rw [dx, dy]
    exact h s hs
  · change (look bx s).1.2.1 = (look by' s).1.2.1
    rw [dx, dy]
    change (shoot x s).note = (shoot y s).note
    have e : ¬ 0.129 ≤ s := not_le.mpr (hs.2.trans (by norm_num))
    have e' : ¬ 1 ≤ s := not_le.mpr (hs.2.trans (by norm_num))
    simp [Sample.note, patch, cut, Sample.one, shoot, e, e']

  · change (look bx s).1.1.2.2.2.2.1 = (look by' s).1.1.2.2.2.2.1
    rw [dx, dy]
    change cut 1 Age.last s (foreign x s) = cut 1 Age.last s (foreign y s)
    exact cut_eq fun he => False.elim ((not_lt.mpr he.1) (hs.2.trans (by norm_num)))

end

/-! ## Issue

At a cavity issue the common prefix is long enough that all shot
arguments agree on the prefix.
-/

section

variable [Anchor] [Price] [Law]

open View MCad

private lemma registration {k j : Fields} (ht : 1 ≤ t)
    (hk : EqOn k j (Ico 0 t)) :
    beat k = beat j ∧ ∀ s ∈ stamp, s < t →
      TF k s = TF j s ∧ TF' k s = TF' j s := by
  have late : 0.12 ≤ t := le_trans (by norm_num) ht
  have hb := Price.congr (hk.mono (Ico_subset_Ico (by norm_num) late))
  refine ⟨hb, ?_⟩
  have hl := Law.launch (hk.mono (Ico_subset_Ico (by norm_num) late))
  have kk (s) (hs : s ∈ stamp) (hst : s < t) := hk ⟨(stamp_life hs).1, hst⟩
  have integral (s) (hs : s ∈ stamp) (hst : s < t) {f g : Trail}
      (e : ∀ u ∈ stamp, u < t → f u = g u) :
      ii (0.102 : Tm).col s.col f = ii (0.102 : Tm).col s.col g := by
    apply ii_congr_hyper (View.moderate seal_stamp) (View.moderate hs)
    rw [uIoo_of_le hs.1]
    exact fun u hu => e u ⟨hu.1.le, hu.2.trans hs.2⟩ (hu.2.trans hst)

  have velocity (s) (hs : s ∈ stamp) (hst : s < t) : T' k s = T' j s := by
    obtain ⟨_, _, P⟩ := Law.program
    obtain ⟨f, p, q⟩ := P.formula k
    obtain ⟨g, r, w⟩ := P.formula j
    have e := integral s hs hst (f := f) (g := g)
      (fun u hu h => by rw [p _ hu, r _ hu, kk _ hu h, hb])
    rw [seal_rep.col] at e
    rw [q _ hs, w _ hs, e, kk _ hs hst, hb, hl]
  intro s hs hst
  have pos := integral s hs hst velocity
  rw [← Law.T_prim _ _ seal_stamp _ hs, ← Law.T_prim _ _ seal_stamp _ hs, hl] at pos
  simp [TF, TF', hb, velocity s hs hst, sub_left_inj.mp pos]

private lemma synchronized (ht : 1 ≤ t)
    (hk : EqOn x.1 y.1 (Ico 0 t))
    (hd : EqOn x.2.1 y.2.1 (Ico 0 (Age.up t)))
    (hj : EqOn x.2.2.1 y.2.2.1 (Ico 0 (Age.up t)))
    (ho : x.2.2.2 = y.2.2.2) :
    ∀ s ∈ Ico 0 t, display x s = display y s := by
  obtain ⟨hb, hf⟩ := registration ht hk
  intro s hs
  have child (h : s ∈ Ico 1 Age.last) : Age.up s ∈ Ico 0 (Age.up t) :=
    ⟨((Age.good.up_lifespan s).mpr h).1, Age.good.up_strict hs.2⟩
  have he (h : s ∈ Ico 1 Age.last) : lag x.2.1 s = lag y.2.1 s := by
    have ha := (Age.slow_of_life ((Age.good.up_lifespan s).mpr h)).moderate
    have e : ii (X := 𝓡) (0 : Tm).col (Age.up s).col x.2.1 =
        ii (X := 𝓡) (0 : Tm).col (Age.up s).col y.2.1 := by
      refine ii_congr_hyper (Hyper.slow_zero.moderate) ha ?_
      rw [uIoo_of_le (child h).1]
      exact fun u hu => hd ⟨hu.1.le, hu.2.trans (child h).2⟩
    rw [Hyper.col_zero] at e
    simp [lag, h.1, e]
  have port (h : s ∈ Ico 1 Age.last) :=
    congrArg (J (Age.up s) + ·) (hj (child h))
  simp only [display, shoot, foreign, hk hs, hb, ho, cut_eq (fun h => (hf s h hs.2).1),
    cut_eq (fun h => (hf s h hs.2).2),
    cut_eq he, cut_eq (fun h => hd (child h)),
    cut_eq port]

end

private lemma issue {b c : Bundle.X} (dx : ∀ s, look b s = display x s)
    (dy : ∀ s, look c s = display y s)
    (ht : 1 ≤ t) (h : ∀ s ∈ Ico 0 t, display x s = display y s) :
    Issue t b c := by
  have e (s) (hs : s ∈ Ico 0 t) : look b s = look c s := by rw [dx, dy, h s hs]
  refine ⟨?_, ⟨fun s hs => congrArg (·.1.1.1) (e s hs), fun s hs => congrArg (·.1.2.1) (e s hs),
    fun s hs => congrArg (·.1.1.2.2.2.2.1) (e s hs)⟩, fun s hs => congrArg (·.1.1.2) (e s hs)⟩
  let hs := (jetReads.pair jetReads).pair (feed1Reads.pair feed2Reads)
  apply hs.ext
  intro s
  change (look b s).2 = (look c s).2
  by_cases hs : 0 ≤ s ∧ s < t
  · rw [e s hs]
  rw [dx, dy]
  have off {X : Type} [Zero X] {a b} {x y : X} (ha : 0 ≤ a) (hb : b ≤ 1) :
      cut a b s x = cut a b s y ↔ True :=
    iff_true_intro (cut_eq fun p => (hs ⟨ha.trans p.1, p.2.trans_le (hb.trans ht)⟩).elim)
  have time (z) : (shoot z s).t = s := rfl
  simp (disch := norm_num) only [display, Sample.print, bundle, time, Prod.mk.injEq, off,
    true_and, and_true]
  exact show viscosity (beat x.1).sigma = viscosity (beat y.1).sigma from
    congrArg (·.1.1.2.2.1.2.1) (h 0 ⟨le_rfl, zero_lt_one.trans_le ht⟩)

/-! ## Putting the stage together -/

open StableCascade Metric

omit [Score] [Beacon] [Registry] in
/-- Make the pose map into a regular stage. Thanks to the slice estimates
we can test higher regularity at each instant to get differentiation as
a map into full histories. -/
private theorem by_slices [FarApart] (A B C : VS) (L : Tm → B.X →L[𝓡] C.X)
    (norms : ∀ {x a}, (∀ t, ‖L t x‖ ≤ a) → ‖x‖ ≤ a)
    (f : A.X → B.X)
    (h : Slice.Good L {x | ‖x‖ ≤ rangeLimit} rangeLimit allowance f) :
    let f' := Arrow.byDiff A B (fun x => ‖x‖ ≤ (stepFee 549)⁻¹) f
    f'.Reg (stepFee 550) ∧
    (∀ x, f'.Ok x → ‖f'.out x‖ ≤ stepFee 550) ∧
    (∀ x, f'.Ok x → ‖f'.out x - f'.out 0‖ ≤ (stepFee 500)⁻¹) ∧
    (∀ v t, L t (f'.push 0 v) = dirDerivWithin univ v (fun x => L t (f x)) 0) := by
  intro f'
  have stay {x y : A.X} {a} (hx : ‖x‖ ≤ a) (d : ‖y - x‖ ≤ a) : ‖y‖ ≤ a := by
    rw [← sub_add_cancel y x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hx)
  have small {x} (hx : f'.Ok x) : ‖x‖ ≤ rangeLimit :=
    (show ‖x‖ ≤ (stepFee 549)⁻¹ from hx).trans (by trop)
  have p : 0 < rangeLimit := inv_pos.mpr (Real.exp_pos _)
  have first {x} (hx : ‖x‖ ≤ rangeLimit) := h.first norms
    (fun _ ha _ hb => stay ha (by rw [← dist_eq_norm]; exact le_of_lt hb)) p p hx
  have at0 := first (x := 0) (by rw [norm_zero]; exact p.le)
  refine ⟨?_, fun x hx => norms (fun t => (h.jetNorm t x (small hx)).norm.trans (by trop)),
    ?_, fun v t => (at0.read v t).trans (dirDerivWithin_univ ..).symm⟩
  · refine ⟨by trop, h.ni.mono (fun _ => small),
      fun hx d => stay hx (d.trans (by trop)), ?_, ?_⟩
    · intro x hx
      refine ⟨_, rfl, ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (fun v => ?_)⟩
      exact ((first (small hx)).bound v).trans
        (mul_le_mul_of_nonneg_right (by trop) (norm_nonneg _))
    · intro x y hx d
      exact ((first (small hx)).taylor (d.trans_lt (by trop))).trans
        (mul_le_mul_of_nonneg_right (by trop) (sq_nonneg _))
  · intro x hx
    change ‖x‖ ≤ (stepFee 549)⁻¹ at hx
    have e := at0.taylor (y := x) (by rw [sub_zero]; exact hx.trans_lt (by trop))
    rw [sub_zero] at e
    rw [← sub_add_cancel (f'.out x - f'.out 0) (fderiv 𝓡 f 0 x)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (e.trans (by trop [hx])) ((at0.bound x).trans (by trop [hx])))

variable [Anchor] [Law] [Price] [Valid] [FarApart]
variable [HarmCol] [HarmColShift] [HarmColAlgebra] [HarmGauge] [HarmColRecovery]

set_option synthInstance.maxSize 2000 in
private lemma build [Rest.Law] [HarmTheory] :
    ∃ _ : Raw.Motor, ∃ _ : Raw.Motor.Transmits,
      ∃ _ : Ops, ∃ _ : Stage, ∃ _ : TangentLaw, ∃ _ : Raw.Motor.Law, Plays := by
  obtain ⟨_, tx, f, plays, rep, good⟩ := Raw.engine
  have ni : NearlyInternal f := ⟨_, rep⟩
  let : Ops := ⟨Arrow.byDiff Input Bundle (fun x => ‖x‖ ≤ (stepFee 549)⁻¹) f⟩
  have seen (t) : (fun x => reads.lin t (f x)) = fun x => display x t :=
    funext (plays · t)
  have zero : Ops.pose.out 0 = rest H J := reads.ext fun t => by
    rw [Rest.Law.look]
    exact (plays 0 t).trans (Survey.survey 0 t).value
  obtain ⟨reg, norm, near, push⟩ := by_slices Input Bundle GlimpseAt reads.lin reads.bound_of f
    ⟨ni.mono (subset_univ _), fun t => seen t ▸ (Survey.survey 0 t).reg, fun t x hx => by
      rw [seen, show closedBall 0 rangeLimit = bench by ext; simp [bench]]
      exact (Survey.survey 0 t).jet x hx⟩
  have stage : Stage :=
    ⟨fun _ => Iff.rfl, reg, zero, norm _, fun hx => zero ▸ near _ hx,
      fun _ _ => delivery (plays _) (plays _),
      fun _ _ ht hk hd hj ho => issue (plays _) (plays _) ht.1 (synchronized ht.1 hk hd hj ho)⟩
  refine ⟨_, tx, _, stage, ⟨?_⟩, ⟨good, fun hx _ => rep trivial hx⟩, ⟨plays⟩⟩
  exact fun v t => (push v t).trans (seen t ▸ (Survey.survey v t).diff.eqn)

end Player

end StableCascade.FrameRegistration

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField StableCascade

public theorem pose_stage [HarmTheory] [HarmCol] [HarmColShift] [HarmColAlgebra] [HarmGauge]
    [HarmColRecovery] :
    WStep (FarApart Rest.Law Score.Valid Beacon.Price Registry.Law)
      (Raw.Motor Raw.Motor.Transmits Ops Stage TangentLaw Raw.Motor.Law : Plays) := by
  filter_upwards
  intros
  exact Player.build

end StableCascade.FrameRegistration

end OAI.MathematicalPhysics.NavierStokes
