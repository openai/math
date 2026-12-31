module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.ChannelDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBoundsDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Base hosts and slow trials

Station input, and the stitched initial pair for EXLow. Raw and
finalized trial hosts. This file prepares for the wave part next.
See `ChannelDefs` for trial definitions.

* `root_foot`: apply `Pair`'s smoothing of station, then `Stitch` to
  adjust the inner chart at the collar.
* `TrialOK.finish`: apply `Pair`'s finishing to a trial; for the
  final host we'll have smaller bandwidth than general trials, and
  `finish_through` gives correspondingly more low derivatives.
* `Step.booked`: along a path of trials changing little, keep an
  extra parameter and control its derivatives (for later stability).
* `Payload.finish`: variant of finishing with waves on the trial host.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price

open ER Cyl Set Filter Topology

variable [Epoch]

/-- Background data for assembly. Generic by `ChannelAPI`. -/
class Bed : Prop where
  bounds : StationBounds
  mark : MarkersX
  period : Ev (station.L = Δ)
  good : Ev station.Good
  cvg : Station.Cvg station flatStation
  stitch : ∀ f : ℋ TenF, Cuffs f →
    ∃ g : ℋ TenF, Stitched g ∧ Ev (EqOn g f (work 40)ᶜ)

attribute [local instance] Bed.bounds

/-! ## Orders and background bounds -/

def bevelOrder : ℕ := Epoch.num 28_000_000

section
variable [Ladder]

lemma bevel_ok (s : Side) : bevelOrder ≤ stationLevel s := by
  have h : 100 * bevelOrder ≤ root := by price only
  cases s
  · change bevelOrder ≤ 65 * root / 100
    omega
  · change bevelOrder ≤ root / 3
    omega

lemma cuff_le : cuffOrder ≤ bevelOrder := by price only

lemma cuff_big : 10000 ≤ cuffOrder := by price only

lemma bevel_margin :
    0 - ((bevelOrder : ℝ) - cuffOrder) * (0.1 * hostX) ≤ -0.1 := by
  price only

end

section
variable [Bed]

lemma stat_cycle : Ev (Cocycle Δ station.g) := by
  evt [Bed.period, Bed.good, StationBounds.good] with e h hg
  rw [← e]
  refine ⟨h.bg.geometry.periodic, fun s x hx => ?_⟩
  have hem := hg.agree_side s hx
  apply unpack_injective
  exact hem.trans (tensor_pullTen _ _ _).symm

lemma stat_ord [Ladder] (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym bevelOrder (station.g s) x 1 1 :=
  (StationBounds.g s x hx).lower (by exact_mod_cast bevel_ok s)

lemma stat_low [Ladder] (s : Side) :
    (View.of H (tube 1)).Low bevelOrder 0 (station.g s) := by
  intro x hx
  simpa only [View.of, Real.rpow_zero, one_mul] using!
    (stat_ord s x hx).of_ordinary (P := H.g)

lemma stat_cvg (s : Side) :
    TubeCv (stationLevel s) (station.g s) (flatStation.g s) := by
  cases s
  · exact Bed.cvg.inner
  · exact Bed.cvg.outer

lemma stat_limit {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) (s : Side) :
    ∃ y ∈ tube 1, y 0 ∈ Icc 0 Δ ∧
      Cv (station.g s x) (flatStation.g s y) ∧ Cv (mix s x) (mix s y) := by
  obtain ⟨j, hj, y, hy, hc⟩ := (PeriodCompact.tube Δ_pos 1).slip_cv hx
  refine ⟨y, hy.1, hy.2, ?_, ?_⟩
  · apply (stat_cvg s _ _ hc (hj.mono fun h => h.1)).val.congr_ev
    evt [stat_cycle] with he
    exact (he.periodic s).int_mul j x
  · apply (hc.post (mix_reg (k := 0) s y).continuousAt).congr_ev
    evt []
    exact mix_periodic _ _ _

lemma flat_temporal (s : Side) {x : X 4} (hx : x ∈ tube 1) :
    Temporal (unpack (flatStation.g s x)) :=
  (StationBounds.flat_good.good s _ hx).temporal

lemma sealed : Seal sealMap := by
  let S := slab (Icc 0 Δ)
  have h (s : Side) : BddAbove ((temporalSize ∘ flatStation.G s) '' S) := by
    apply (slab_compact isCompact_Icc).bddAbove_image
    intro x hx
    have hx' := StationBounds.flat_good.good s x hx.1
    exact (hx'.temporal.temporalSize_cont.comp hx'.smooth.continuousAt).continuousWithinAt
  obtain ⟨a, ha⟩ := h .inner
  obtain ⟨b, hb⟩ := h .outer
  obtain ⟨D, F, h1, h2, h3⟩ := shelf_clamp (max a b)
  refine Classical.epsilon_spec (p := Seal) ⟨F, ⟨⟨D, h1⟩, h2⟩, ?_⟩
  intro s x hx hx'
  refine h3 _ ⟨flat_temporal s hx, ?_⟩
  cases s
  · exact le_max_of_le_left (ha ⟨x, ⟨hx, hx'⟩, rfl⟩)
  · exact le_max_of_le_right (hb ⟨x, ⟨hx, hx'⟩, rfl⟩)

omit [Epoch] [Bed] in
lemma mix_ord (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym ⊤ (mix s) x 1 1 :=
  (mix_periodic s 1).sym_tube zero_lt_one (fun _ _ => mix_reg _ _) hx

end

/-! ## Stitching the pair -/

section

variable [Bed]

lemma work_miss : Ev (Disjoint (work 40) over) := by
  obtain ⟨C, _, hm⟩ := Bed.mark.point
  have hd : Ev (rimDelta ≤ 0.001) := Bed.mark.delta_cv.ev (ge_mem_nhds (by price only))
  evt [hm, hd]
  apply disjoint_left.mpr
  intro x hx ho
  have h := far_inner hm hd ho
  rw [hm.start_annulus, lt_div_iff₀ hm.delta_pos] at h
  price only [h, hx.2, hm.delta_pos]

omit [Epoch] [Bed] in
lemma cocycle_change {T : ℝ} {v w : Duo} (hv : Cocycle T v)
    (hp : ∀ s, Periodic (w s) T) (h : ∀ s, EqOn (w s) (v s) over) :
    Cocycle T w := by
  refine ⟨hp, fun s x hx => ?_⟩
  rw [h s hx, hv.overlap s hx]
  exact pullTen_congr .rfl (h _ (cross_over hx)).symm

theorem root_foot [Ladder] : Footing rootPair := by
  obtain ⟨v, hv, hb, hn⟩ := smoothed (ν := 0.1 * hostX) cuff_le
    (by price only) stat_cycle stat_low
  have hf : Cuffs (v .inner) :=
    ⟨hv.mono fun h => h.periodic _, (hb _).lower (Nat.zero_le _),
      (hn _).grow bevel_margin⟩
  obtain ⟨g, hg, he⟩ := Bed.stitch _ hf
  let w : ℋ Duo := fun
    | .inner => g
    | .outer => v .outer
  apply Classical.epsilon_spec (p := fun u : Cur → Duo => Footing (u inferInstance))
  refine ⟨@w, ?_, hg, ?_, ?_⟩
  · change Ev (Cocycle Δ w)
    evt [hv, hg.periodic, he, work_miss] with hv hp he hd
    apply cocycle_change hv
    · intro s
      cases s
      · exact hp
      · exact hv.periodic _
    · intro s
      cases s
      · exact fun x hx => he (disjoint_right.mp hd hx)
      · exact fun _ _ => rfl
  · intro s
    cases s
    · exact hg.band
    · exact (hb .outer).lower (Nat.zero_le _)
  · intro s
    cases s
    · exact hg.low
    · exact (hn .outer).grow bevel_margin

end

lemma first_ok [Bed] [Ladder] : TrialOK Δ first :=
  { period := Ev.all ⟨1, Nat.one_pos, by simp⟩
    budget := ⟨le_rfl, by change 0.1 * hostX ≤ σX; price only⟩
    cocycle := root_foot.anchor
    late := by
      evt []
      intro _ _ _
      exact sub_self _
    change := by
      intro s
      exact View.Band.zero.congr (Ev.all (funext fun _ => (sub_self _).symm)) }

/-- Orders at which the trial is close at ordinary scale. -/
def Deep (w : Trial) (n : ℕ) : Prop :=
  n ≤ cuffOrder ∧ (n : ℝ) * w.slope ≤ 0.001

lemma deep_cuff [Ladder] {w : Trial} (hw : w.slope ≤ hostX) : Deep w cuffOrder :=
  ⟨le_rfl, (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans (by price only)⟩

namespace TrialOK

variable {T : ℋ ℝ} {w : Trial} (h : TrialOK T w)
include h

lemma slope_pos : 0 < w.slope :=
  lt_of_lt_of_le (mul_pos (by price only) (Epoch.tiny_pos _)) h.budget.1

lemma slope_cap : w.slope ≤ σX := h.budget.2

variable [Ladder]

lemma deep : Deep w 10_000 :=
  ⟨cuff_big, by price only [h.budget.2]⟩

lemma slope_reed :
    Ev (RI ≤ H.val ^ w.slope ∧ H.val ^ w.slope ≤ RX) := by
  evt []
  exact ⟨Real.rpow_le_rpow_of_exponent_le H.one_lt.le
    (show σI ≤ w.slope by price only [h.budget.1]),
    Real.rpow_le_rpow_of_exponent_le H.one_lt.le h.budget.2⟩

variable [Bed]

lemma all_band (s : Side) :
    (View.all H _).Band 0 w.slope 0 (w.g s) :=
  (((h.change s).grow (show (-0.04 : ℝ) ≤ 0 by price only)).add
    ((root_foot.band s).widen h.budget.1)).congr (.all (sub_add_cancel _ _))

lemma band (s : Side) : (View.of H (tube 1)).Band 0 w.slope 0 (w.g s) :=
  (h.all_band s).restrict View.of_sub_all

lemma near_through {n : ℕ} (hn : Deep w n) (s : Side) :
    (View.of H (tube 1)).Low n (-0.039) (w.g s - station.g s) := by
  have hd := h.change s n
  rw [Nat.sub_zero, max_eq_left h.slope_pos.le] at hd
  refine (((hd.restrict View.of_sub_all).grow
    (by price only [hn.2] : _ ≤ (-0.039 : ℝ))).add
      ((root_foot.near s).mono hn.1 (by price only))).congr ?_
  exact .all (sub_add_sub_cancel _ _ _)

lemma near (s : Side) :
    (View.of H (tube 1)).Low 10_000 (-0.039) (w.g s - station.g s) :=
  h.near_through h.deep s

lemma near_val (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    H.Bd (-0.039) (w.g s x - station.g s x) :=
  (h.near s).bd.of_val x hx

lemma low_through {n : ℕ} (hn : Deep w n) (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym n (w.g s) x 1 1 := by
  have hst := (stat_ord s x hx).lower
    (by exact_mod_cast hn.1.trans cuff_le : (n : ℕ∞) ≤ bevelOrder)
  refine ord_of_change hst ?_ (by price only : (-0.039 : ℝ) < 0)
  simpa only [View.of, one_mul] using! h.near_through hn s x hx

lemma low (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym 10_000 (w.g s) x 1 1 :=
  h.low_through h.deep s x hx

lemma buff_through {n : ℕ} (hn : Deep w n) : Buff sealMap n w.slope T w.g := by
  refine ⟨h.slope_pos.le, h.cocycle, h.band, h.low_through hn, fun s x hx => ?_⟩
  obtain ⟨y, hy, hy', hv, _⟩ := stat_limit hx s
  exact ⟨_, Cv.perturb_bd hv (h.near_val s x hx) (by price only), sealed.fits s y hy hy'⟩

lemma finish_through {n : ℕ} (hn : Deep w n) :
    Finish n w.slope T w.g (mellow w) :=
  (h.buff_through hn).finish sealed.toClip

lemma finish : Finish 10_000 w.slope T w.g (mellow w) :=
  h.finish_through h.deep

end TrialOK

/-! ## A straight line of trial hosts

Keep track of a plotting set. Joint caps on each cylinder,
with cheap rates in plotting variables.
-/

/-- Family used in ribbon tests, including its (internal) plotting set.
We only use a point and a segment. -/
structure HostPlot (n : ℕ) where
  g : ℋ (X n → Duo)
  slope : ℝ
  rate : ℋ ℝ
  domain : ℋ (Set (X n))

def HostPlot.trial {n : ℕ} (P : HostPlot n) (p : ℋ (X n)) : Trial :=
  ⟨P.slope, P.g p⟩

def HostPlot.pc {n : ℕ} [Cur] (P : HostPlot n) : X n :=
  fun _ => P.rate

def HostPlot.pr {n : ℕ} [Cur] (P : HostPlot n) : X n :=
  (salt ^ (0.01 : ℝ)) • P.pc

/-- A family of admissible trials with cheap parameter derivatives.
The exact compatibility conditions hold even outside the plot.
`P.rate` and `P.pr`: target plot cost and actual small cost. -/
structure Booked {n : ℕ} (T : ℋ ℝ) (P : HostPlot n) : Prop where
  count : n ≤ 2
  pos : Ev (0 < P.rate)
  anchors : Ev (∀ p, Cocycle T (P.g p) ∧ Late .inner 1 (P.g p - rootPair))
  here (p : ℋ (X n)) : Ev (p ∈ P.domain) → TrialOK T (P.trial p)
  joint (p : ℋ (X n)) : Ev (p ∈ P.domain) → ∀ (s : Side) (x : ℋ (X 4)),
    H.g.Sym ⊤ (fun z : X n × X 4 => P.g z.1 s z.2) (p, x)
      (Sum.elim P.pr (fun _ => H.val ^ P.slope)) 1

def solo (w : Trial) : HostPlot 0 :=
  ⟨fun _ => w.g, w.slope, 1, univ⟩

lemma solo_booked [Bed] [Ladder] {T : ℋ ℝ} {w : Trial} (h : TrialOK T w) :
    Booked T (solo w) := by
  refine ⟨Nat.zero_le _, Ev.all zero_lt_one, ?_, fun _ _ => h, ?_⟩
  · evt [h.cocycle, h.late] with h1 h2; exact fun _ => ⟨h1, h2⟩
  · intro p _ s x
    have hg := (h.all_band s).all_sym h.slope_pos.le x
    simp only [Real.rpow_zero] at hg
    exact hg.comp (x := (p, x)) (f := Prod.snd) .snd_proj

/-- A change from one admissible trial to another costing at most `c`. -/
structure Step (T : ℋ ℝ) (w w' : Trial) (c : ℝ) : Prop where
  left : TrialOK T w
  right : TrialOK T w'
  budget : w.slope ≤ w'.slope
  small : c ≤ -0.04
  change (s : Side) : (View.all H _).Band 0 w'.slope c (w'.g s - w.g s)

def bridge (w w' : Trial) (c : ℝ) : HostPlot 1 where
  g := fun p => w.g + p 0 • (w'.g - w.g)
  slope := w'.slope
  rate := H.val ^ (c + 0.001)
  domain := {p | p 0 ∈ Icc 0 1}

namespace Step
open scoped Dominance

variable {T : ℋ ℝ} {w w' : Trial} {c : ℝ} (h : Step T w w' c)
include h

lemma anchors : Ev (∀ p,
    Cocycle T ((bridge w w' c).g p) ∧ Late .inner 1 ((bridge w w' c).g p - rootPair)) := by
  evt [h.left.cocycle, h.right.cocycle, h.left.late, h.right.late] with l r hl hr
  intro p
  constructor
  · apply cocycle_add l
    constructor
    · intro s x
      simp only [Pi.smul_apply, Pi.sub_apply, r.periodic s x, l.periodic s x]
    · intro s x hx
      simp only [Pi.smul_apply, Pi.sub_apply, pullTen_smul, pullTen_sub,
        r.overlap s hx, l.overlap s hx]
  · intro x hx he
    have q := sub_eq_zero.mp (hl x hx he)
    have q' := sub_eq_zero.mp (hr x hx he)
    simp only [bridge, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, q, q',
      sub_self, smul_zero, add_zero]

variable {p : ℋ (X 1)}

omit h in
lemma price_p (hp : Ev (p ∈ (bridge w w' c).domain)) : H.Bd 0 (p 0) := by
  have hr : Ev (‖p 0‖ ≤ 1) := by
    evt [hp]
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  dominance only [hr]

lemma here (hp : Ev (p ∈ (bridge w w' c).domain)) : TrialOK T ((bridge w w' c).trial p) := by
  refine ⟨h.left.period, h.right.budget, h.anchors.mono fun a => (a p).1,
    h.anchors.mono fun a => (a p).2, fun s => ?_⟩
  have hd := ((h.change s).const_smul (price_p hp)).grow
    (le_trans (zero_add _).le h.small)
  apply (((h.left.change s).widen h.budget).add hd).congr
  evt []
  exact funext fun _ => (add_sub_right_comm _ _ _).symm

lemma param [Ladder] (hp : Ev (p ∈ (bridge w w' c).domain)) :
    H.g.Sym ⊤ (fun q : X 1 => q 0) p (bridge w w' c).pr (H.val ^ (-c)) := by
  refine (Gauge.Drift.of_linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
    (fun i => ?_)).sym ?_
  · simp only [HostPlot.pr, Pi.smul_apply, HostPlot.pc, bridge, salt, smul_eq_mul]
    dominance only
  · change H.g.Dom (p 0) _
    dominance only [price_p hp, h.small]

lemma booked [Bed] [Ladder] : Booked T (bridge w w' c) := by
  refine ⟨by decide, .all (Real.rpow_pos_of_pos H.pos _), h.anchors, fun _ => h.here, ?_⟩
  intro p hp s x
  have hd := (h.change s).all_sym h.right.slope_pos.le x
  have hl := ((h.left.all_band s).widen h.budget).all_sym h.right.slope_pos.le x
  simp only [Real.rpow_zero] at hl
  exact (hl.comp (x := (p, x)) (f := Prod.snd) .snd_proj).add
    ((((h.param hp).comp (x := (p, x)) (f := Prod.fst) .fst_proj).smul
      (hd.comp (x := (p, x)) (f := Prod.snd) .snd_proj)).mono (by dominance only))

end Step

/-! ## Finishing the emitted metric given local payload estimates -/

lemma low_cross {v : ℋ TenF} {n : ℕ} {c : ℝ}
    (h : (View.of H over).Low n c v) (s : Side) :
    (View.of H over).Low n c (pullTen (cross s) v) := by
  intro x hx
  change Ev (x ∈ over) at hx
  exact carry_over hx (h (cross s x) (hx.mono fun a => cross_over a))

lemma Finish.overlap {n : ℕ} {ν : ℝ} {T : ℋ ℝ} {v z : ℋ Duo}
    (f : Finish n ν T v z) (h : Ev (Cocycle T v)) (s : Side) :
    (View.of H over).Null (z s - pullTen (cross s) (z s.other)) := by
  intro m c
  have he (r : Side) : (View.of H over).Low m c (z r - v r) :=
    (f.change r m c).restrict (View.of_sub (.all (fun hx => over_subset hx)))
  refine low_boundary ((he s).sub (low_cross (he s.other) s)) ?_
    (.all (fun hx => over_thick hx)) ?_
  · exact (((f.band _ m).restrict View.of_sub_all).sub
      (low_cross ((f.band _ m).restrict View.of_sub_all) _)).uc
  · evt [h]
    intro x hx
    simp only [Pi.sub_apply, pullTen_sub, h.overlap _ hx, sub_sub_sub_cancel_right]

/-- Wave additions, abstracted to cocycle and size estimates. -/
structure Payload (T : ℋ ℝ) (p : ℋ Duo) : Prop where
  cocycle : Ev (Cocycle T p)
  band (s : Side) : (View.of H (tube 1)).Band 0 5 (-0.7) (p s)

section
variable {T : ℋ ℝ} {p : ℋ Duo} {w : Trial}

lemma Payload.there (hp : Payload T p) (hw : TrialOK T w) :
    Ev (Cocycle T (w.g + p)) := by
  evt [hp.cocycle, hw.cocycle] with hp hw
  exact cocycle_add hw hp

lemma Payload.finish [Bed] [Ladder] (hp : Payload T p) (hw : TrialOK T w) :
    Finish 0 5 T (w.g + p) (glazed sealMap (w.g + p)) := by
  have small : (-0.7 : ℝ) < 0 := by price only
  refine Buff.finish ⟨by price only, hp.there hw, ?_, ?_, ?_⟩ sealed.toClip
  · intro s
    exact ((hw.band s).widen (by price only [hw.budget.2])).add
      ((hp.band s).grow small.le)
  · intro s x hx
    refine ((hw.low s x hx).lower bot_le).add ?_
    apply ord_sym _ small (M := H)
    simpa only [View.of, one_mul] using! (hp.band s).low x hx
  · intro s x hx
    obtain ⟨t, ht, hf⟩ := (hw.buff_through hw.deep).fits s x hx
    have hc := ht.add (((hp.band s).bd.of_val x hx).cv_of_neg small)
    rw [add_zero] at hc
    exact ⟨_, hc, hf⟩

lemma Finish.diff {z : ℋ Duo} {g : ℋ Duo} (h : Finish 0 5 T (g + p) z)
    (hp : Payload T p) (s : Side) :
    (View.of H (tube 1)).Band 0 5 (-0.7) (z s - g s) :=
  ((hp.band s).add_null (h.change s)).congr (by
    evt []
    rw [Pi.add_apply]
    abel)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
