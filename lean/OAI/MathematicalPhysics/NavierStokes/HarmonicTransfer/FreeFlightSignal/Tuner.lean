module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.TurningReserveProgramming
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Common
import OAI.Analysis.AsymptoticField.FourierTransform.Whole
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Tuning the film

Proof of the quiet moment theorem and construction of the program,
given synthesis, signal pricing and signal comparison (and of course
the charging solver). Paper II A6.8.

We tune by solving a fixed point for a clip. Given a tentative clip,
synthesize a reserve population; run the full nonlinear solver;
record the new clip. Everything is analytic on discs and this clip
is much smaller than budget, so the fixed point follows.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.FourierTransform
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set LayerCharging Filter Function Topology
open scoped FastPack

/-!
## The clip box and time cutoff

In support of the quieting fixed point. Clips have the variable rate
of the signals, with bounds all the way to (and beyond) the edges
of the clip. We can interpolate back from value costs even at full
variable rates. A cutoff lets us fill in the clip from errors.
-/

section

variable [Scale] [Params]

section
variable {a b : ℝ}
variable [Capacity] {g : Clip}

theorem Tape.smul (hg : Tape g a) {r : 𝓡} (h : ‖r‖ * a ≤ b) : Tape (r • g) b where
  nonneg := (mul_nonneg (norm_nonneg _) hg.nonneg).trans h
  real := by rw [star_smul, star_trivial, hg.real]
  short i := (hg.short i).smul r
  jet i t := ((JetBound.const r).smul (hg.jet i t)).mono h

theorem tapeBox (ha : 0 ≤ a) : IsBox {g | Tape g a} := by
  refine IsTest.box ?_ a (fun g (h : Tape g a) =>
    (pi_norm_le_iff_of_nonneg ha).mpr fun i => TrigonometricField.norm_le fun t _ => (h.jet i t).norm)
  let L (i : Fin degree) : Clip →L[𝓡] TrigonometricField playback := .proj i
  have s : IsTest (fun g : Clip => ∀ i, Short (g i) (Real.exp (-0.1))) :=
    .all fun i => .all fun t => .all fun _ =>
      IsTest.eq (((TrigonometricField.evL t).restrictScalars 𝓡).comp (L i)) 0
  have j : IsTest (fun g : Clip => ∀ i t, JetBound {v | ‖v‖ ≤ tick t} (g i) t a) :=
    .all fun i => .all fun t =>
      (IsTest.jet (show t ∈ playback.dom from trivial) _ ha).map (L i)
  exact (IsTest.star.and (s.and j)).iff fun _ =>
    ⟨fun h => ⟨h.real, h.short, h.jet⟩, fun h => ⟨ha, h.1, h.2.1, h.2.2⟩⟩

end

namespace Tuner

section

abbrev span : 𝓡 := cpowN (-0.1)
abbrev cap (t : 𝓡) : Set 𝓡 := {v | ‖v‖ ≤ tick t}
abbrev region : Set 𝓡 := Ioo (-(1 / 3)) (-Slot.t0 / 2)

abbrev lip : 𝓡 := -(5 / 8) * Slot.t0
abbrev window : Set 𝓡 := Icc (-span) (lip + Slot.t0 / 24)

def taper (t : 𝓡) : 𝓡 :=
  cramp (-span) (span / 2) t * (1 - cramp lip (Slot.t0 / 24) t)

variable {t : 𝓡}

omit [Params] in
lemma half : 0 < span / 2 := half_pos (cpowN_pos _)

lemma unit : 0 < Slot.t0 / 24 := div_pos Slot.t0_pos (by norm_num)

lemma inside : window ⊆ region := by
  have u : span < 1 / 3 := col_lt (by norm_num) (by trop)
  have v : lip + Slot.t0 / 24 < -Slot.t0 / 2 := by
    unfold lip; linear_combination Slot.t0_pos / 12
  exact fun _ ht => ⟨(neg_lt_neg u).trans_le ht.1, ht.2.trans_lt v⟩

lemma silent (ht : t ∉ window) : taper t = 0 := by
  unfold taper
  rcases not_and_or.mp ht with h | h
  · rw [cramp.left half (le_of_not_ge h), zero_mul]
  · rw [cramp.right unit (le_of_not_ge h), sub_self, mul_zero]

lemma plateau (ht : t ≤ -(2 / 3) * Slot.t0) (h : ‖t‖ < ‖span‖) :
    ∀ᶠ s in 𝓝 t, taper s = 1 := by
  have u : -span + span / 2 < t := by
    rw [show -span + span / 2 = -(span / 2) by ring]
    exact (abs_lt.mp (col_abs_lt half.le (by trop [h]))).1
  have v : t < lip := ht.trans_lt (by unfold lip; linear_combination Slot.t0_pos / 24)
  filter_upwards [Ioo_mem_nhds u v] with s hs
  rw [taper, cramp.right half hs.1.le, cramp.left unit hs.2.le, sub_zero, one_mul]

lemma regular_taper : Regular taper :=
  (cramp.reg _ _).mul ((RegularOn.const 1).sub (cramp.reg _ _))

lemma base_le (ht : t ∈ region) : ‖Slot.t0‖ ≤ ‖t‖ := by
  have h : Slot.t0 / 2 ≤ -t := by linear_combination ht.2.le
  trop [norm_mono (half_pos Slot.t0_pos).le h]

lemma tick_eq (ht : t ∈ region) : tick t = ‖t‖ := max_eq_right (base_le ht)

lemma negative (ht : t ∈ region) : t < 0 :=
  ht.2.trans (by linear_combination Slot.t0_pos / 2)

lemma tick_le (ht : t ∈ window) : tick t ≤ Real.exp (-0.1) := by
  rw [tick_eq (inside ht)]
  trop [norm_mono (neg_nonneg.mpr (negative (inside ht)).le) (neg_le.mp ht.1)]

lemma jet_taper (ht : t ∈ window) : JetBound (cap t) taper t 1 := by
  have front : tick t ≤ ‖span / 2‖ := by trop [tick_le ht]
  refine (cramp.jetNorm front).mul_one_left (((JetBound.const _).mono norm_one.le).sub_same ?_)
  rcases lt_or_ge t lip with h | h
  · refine (JetBound.zero zero_le_one).congr ?_
    filter_upwards [gt_mem_nhds h] with s hs using cramp.left unit (le_of_lt hs)
  · refine cramp.jetNorm ?_
    unfold lip at h
    trop [tick_eq (inside ht),
      norm_mono (neg_nonneg.mpr (negative (inside ht)).le) (neg_le_neg h)]

/-!
### Recording an error signal

Need value smallness on the window, but only rough derivative bounds
at the proper rate; these suffice for recording, by interpolation.
-/

abbrev debit := scalePowerNorm (-10000.03)

structure Ready (e : 𝓡 → 𝓡) : Prop where
  reg : RegularOn e region
  rough (t : 𝓡) : t ∈ window → JetBound (cap t) e t 1
  small (t : 𝓡) : t ∈ window → ‖e t‖ ≤ debit

def line (e : 𝓡 → 𝓡) (t : 𝓡) : 𝓡 := taper t * e t

variable {e : 𝓡 → 𝓡}

lemma open_off : OpenRep windowᶜ := by
  rw [show windowᶜ = Iio (-span) ∪ Ioi (lip + Slot.t0 / 24) by
    ext
    rw [mem_compl_iff, window, mem_Icc, not_and_or, not_le, not_le]
    rfl]
  exact (OpenRep.Iio _).union (OpenRep.Ioi _)

lemma mute (ht : t ∉ window) : line e t = 0 := by rw [line, silent ht, zero_mul]

lemma cap_step (t : 𝓡) : JetStep {s | tick t ≤ tick s} (cap t) := by
  refine JetThick.step fun s (hs : tick t ≤ tick s) v (hv : ‖v‖ ≤ tick t) z hz => ?_
  refine hs.trans ?_
  have h := IsUltrametricDist.norm_add_le_max (s + z • v) (-(z • v))
  rw [add_neg_cancel_right] at h
  unfold tick at *
  trop [hs, hv, hz, h]

namespace Ready

variable (he : Ready e)
include he

lemma regular_line : Regular (line e) := by
  have h := ((regular_taper.mono (subset_univ region)).mul he.reg)
  have z : RegularOn (line e) windowᶜ := (RegularOn.const 0).congr fun _ ht => mute ht
  have both := h.union z (OpenRep.Ioo ..) open_off
  exact both.mono (fun t _ => (em (t ∈ window)).imp_left (fun ht => inside ht))

lemma jet (t) : JetBound (cap t) (line e) t debit := by
  refine he.regular_line.interp (B := 1) isOpen_univ (subset_univ _) (cap_step t)
    (fun s hs => ?_) (fun s _ => ?_) t (le_refl (tick t))
  · by_cases h : s ∈ window
    · exact ((jet_taper h).mul_one_left (he.rough s h)).mono_set
        fun v (hv : ‖v‖ ≤ tick t) => le_trans hv (show tick t ≤ tick s from hs)
    · refine (JetBound.zero zero_le_one).congr ?_
      filter_upwards [open_off.isOpen.mem_nhds h] with u hu using mute hu
  · by_cases h : s ∈ window
    · rw [line, norm_mul]
      simpa using (mul_le_mul_of_nonneg (jet_taper h).norm (he.small s h)
        (norm_nonneg _) (Real.exp_nonneg _))
    · rw [mute h, norm_zero]
      exact Real.exp_nonneg _

end Ready

variable [Capacity]

def record (err : Fin degree → 𝓡 → 𝓡) : Clip := fun i =>
  TrigonometricField.build playback fun t => (line (err i) t : 𝓒)

variable {err : Fin degree → 𝓡 → 𝓡}

lemma record_apply (he : ∀ i, Ready (err i)) (i t) :
    record err i t = (line (err i) t : 𝓒) := by
  refine TrigonometricField.build_apply ⟨(he i).regular_line.ofReal, debit, fun x _ => ?_⟩ trivial
  exact ((he i).jet _).ofReal.mono_set
    fun v (hv : ‖v‖ ≤ ‖Slot.t0‖) => hv.trans (le_max_left ..)

theorem tape (he : ∀ i, Ready (err i)) : Tape (record err) debit := by
  have J (i t) : JetBound (cap t) (record err i) t debit :=
    ((he i).jet t).ofReal.congr (Eventually.of_forall (record_apply he i))
  exact {
    jet := J
    nonneg := Real.exp_nonneg _
    real := funext fun i => TrigonometricField.ext fun t _ => by
      rw [Pi.star_apply, TrigonometricField.star_apply, record_apply he]
      simp
    short := fun i t h => by
      have g : t ∉ window := fun ht => h.not_ge ((le_tick t).trans (tick_le ht))
      rw [record_apply he, mute g, map_zero] }

end

/-!
## The nonlinear quieting problem

We need the signal to be slow near slot time one. Only a short window
needs cancellation; it is short enough that even the low-pass error
from synthesis satisfies the requisite variable-rate jet bounds there.
We cut off the history on both ends to clip to this window.
-/

/-! ## The residual error before time cutoff -/

-- common contexts

variable [FarApart] {t : 𝓡}

omit [FarApart] in
lemma late (ht : t ∈ region) : 2 / 3 ≤ 1 + t := by linear_combination ht.1.le

omit [FarApart] in
lemma firm (ht : t ∈ region) : 13 / 20 ≤ 1 + t := le_trans (by norm_num) (late ht)

lemma meets (ht : t ∈ region) : 1 + t ∈ hours.dom :=
  hours.Icc_dom ⟨le_trans (by change (0.4 : 𝓡) ≤ 2 / 3; norm_num) (late ht),
    show 1 + t ≤ 1 - Slot.t0 / 2 by linear_combination ht.2.le⟩

variable [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Engine] [BankJump]

/-- Signal after the bank solve; signal index and time shifted for clips. -/
def echo (l : Load) (i : ℕ) (t : 𝓡) : 𝓡 := signal (perform l) l.1 (i + 1) (1 + t)

variable [Skyline] [ChargingGeometry.Selected] [Layout]
variable [EngineLaw] [SignalLaw] {s : Bool} {l : Load}

lemma disc_echo {l : 𝓡 → Load} (dl : Disc l)
    (vl : ∀ z, ‖z‖ < 1 → Valid s false (l z)) (i) (ht : t ∈ region) :
    BDisc (fun z => echo (l z) i t) signalCost :=
  SignalLaw.disc dl (perform_disc dl vl)
    (fun z h => perform_lit (vl z h)) _ _ (meets ht) (firm ht)

lemma reg_echo (vl : Valid s false l) (i) : RegularOn (echo l i) region :=
  (SignalLaw.reg (perform_lit vl) _).comp ((RegularOn.const 1).add .id) (fun _ => meets)

lemma jet_echo (vl : Valid false false l) (i) (ht : t ∈ region) :
    JetBound (cap t) (echo l i) t signalCost := by
  refine JetBound.comp_affine 1 (ContinuousLinearMap.id 𝓡 𝓡)
    (SignalLaw.jet (perform_lit vl) _ _ (meets ht) (firm ht)) ?_
  change cap t ⊆ {v | ‖v‖ ≤ ‖1 - (1 + t)‖⁻¹⁻¹}
  rw [inv_inv, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, cap, tick_eq ht]

/-- Hiding even ordinary grating amplification. -/
lemma hidden {l'} (h : Amp false 20000 l l') (i) (ht : t ∈ region) :
    ‖echo l' i t - echo l i t‖ ≤ debit := by
  obtain ⟨p, dp, vp, rfl, rfl⟩ := h
  have d := disc_echo dp vp i ht
  exact (d.disc.norm_sub_zero_le (fun _ => d.norm_le) (by trop)).trans (by trop)

/-- Replacing the trial by that for another load, same front. -/
lemma change_bank {l₀} (vl₀ : Valid false false l₀) (vl : Valid false false l)
    (hσ : l₀.1 = l.1) (hf : SameFront l₀.2 l.2) (i) (ht : t ∈ region) :
    ‖echo l i t - signal (showing l (bank l₀)) l.1 (i + 1) (1 + t)‖ ≤ debit := by
  obtain ⟨p, x, dp, tr, h0, hx, bound⟩ := bank_compare vl₀ vl hσ hf
  change ‖x‖ ≤ scalePowerNorm 0.87 * scalePowerNorm (-10000) at bound
  have showDisc := showing_disc (.const l) dp (fun _ _ => vl) tr
  have lit z (hz : ‖z‖ < 1) : Lit false false l (p z) (showing l (p z)) :=
    ⟨vl, tr z hz, rfl⟩
  have d := SignalLaw.disc (.const l) showDisc lit (i + 1) _ (meets ht) (firm ht)
  rw [echo, perform, ← hx, ← h0]
  exact (d.disc.norm_sub_zero_le (fun _ => d.norm_le)
    (by trop [bound])).trans (by trop [bound])

variable [Score] [Capacity]
variable {gr : Skt} {σ : 𝓡} {f : Seed}

/-- We'd like the planned signal to be the base plus slow frequencies.
Remove the free-flight prediction (`sweep`) from that computation,
and ask synthesis to make its high frequencies those of this error. -/
def error (gr : Skt) (σ : 𝓡) (f : Seed) (i : ℕ) (t : 𝓡) : 𝓡 :=
  echo (baseLoad σ) i t + sweep f i t - echo (planned gr σ f) i t

wvariable SkylineLaw ScoreSpec ProtocolLaw MovingLoop.Room Choir.Law

/-- Comparison around the entire window, in three steps. -/
theorem error_small (h : Allowed gr σ f) (i) (ht : t ∈ region) :
    ‖error gr σ f i t‖ ≤ debit := by
  have v₀ := base_valid (s := false) h.cost
  have v := h.trunk_valid
  have front : SameFront (baseLoad σ).2 (blend trunk σ f).2 :=
    fun b hb i => by simp [baseLoad, blend, hb]
  rw [error, norm_sub_rev]
  refine um_trans (hidden (h.amplify false) i ht)
    (um_trans (change_bank v₀ v rfl front i ht) ?_)
  have cost := SignalLaw.close h.usable
    ⟨v, (perform_lit v₀).trial, rfl⟩ (perform_lit v₀) i _ (meets ht) (late ht)
  rw [add_sub_cancel_left, sub_sub] at cost
  exact cost.trans (by trop)

lemma disc_error {gr : 𝓡 → Skt} {σ : 𝓡 → 𝓡} {f : 𝓡 → Seed}
    (dg : Disc gr) (ds : Disc σ) (df : Disc f)
    (h : ∀ z, ‖z‖ < 1 → Allowed (gr z) (σ z) (f z)) (i) (ht : t ∈ region) :
    Disc (fun z => error (gr z) (σ z) (f z) i t) := by
  have d : Disc (fun z => baseLoad (σ z)) := ds.prodMk (.const (baseLoad 0).2)
  exact ((disc_echo d (s := false) (fun z hz => base_valid (h z hz).cost) i ht).disc.add
    (disc_sweep df i t)).sub (disc_echo (Allowed.disc dg ds df h)
      (fun z hz => Allowed.play (h z hz)) i ht).disc

/-! ## Closing the loop -/

variable [Synth] [SynthLaw]

variable {g : Clip}

abbrev rangeSet : Set (Skt × 𝓡) :=
  {p | Attested .wide p.1 ∧ ‖p.2‖ ≤ presetCost}

abbrev box := {g : Clip | Tape g seedCost}

def update (p : Skt × 𝓡) (g : Clip) : Clip :=
  record fun i => error p.1 p.2 (cut g) i.val

variable {p : Skt × 𝓡}

omit [FarApart] [MovingLoop.Wind] [Choir] [Protocol] [Engine] [BankJump]
  [Skyline] [EngineLaw] [SignalLaw] [Score] [SkylineLaw] [KPop] [DPop] [PadPop]
  [GratingSpectrum] [ScoreSpec] [ProtocolLaw] [MovingLoop.Room] [Choir.Law] in
lemma allowed (hp : p ∈ rangeSet) (hg : g ∈ box) : Allowed p.1 p.2 (cut g) :=
  ⟨hp.1, hp.2, (SynthLaw.make hg).1⟩

lemma on_air (hp : p ∈ rangeSet) (hg : g ∈ box) (i : Fin degree) :
    Ready (error p.1 p.2 (cut g) i.val) := by
  change Tape g seedCost at hg
  have hs := (SynthLaw.make hg).2
  have h := allowed hp hg
  have v := base_valid (s := false) h.cost
  have w := h.play
  refine {
    reg := ((reg_echo v _).add ((regular_sweep (cut g) i.val).mono (subset_univ _))).sub
      (reg_echo w _)
    small := fun _ ht => error_small h _ (inside ht)
    rough := fun t ht => ?_ }
  have loss := (hs i t).mono_set (show cap t ⊆ hushCap from
    fun _ hu => le_trans hu (tick_le ht))
  have sw : JetBound (cap t) (sweep (cut g) i.val) t seedCost := by
    simpa only [sub_sub_cancel, max_self] using (hg.jet i t).cre.sub loss
  exact (((jet_echo v _ (inside ht)).add sw).sub
    (jet_echo w _ (inside ht))).mono (by trop)

lemma analytic : RigOn (uncurry update) (rangeSet ×ˢ box) := by
  intro d dd h
  refine Disc.pi fun i => TrigonometricField.disc_iff.mpr fun t _ => ?_
  have a z hz := allowed (h z hz).1 (h z hz).2
  have f := SynthLaw.rig _ dd.snd (fun z hz => (h z hz).2)
  have m : Disc (fun z => line (error (d z).1.1 (d z).1.2 (cut (d z).2) i.val) t) := by
    by_cases ht : t ∈ window
    · exact (Disc.const _).mul
        (disc_error dd.fst.fst dd.fst.snd f a i.val (inside ht))
    · exact (Disc.const 0).congr fun _ _ => (mute ht).symm
  exact (m.map (algebraMapCLM 𝓡 𝓒)).congr fun z hz =>
    (record_apply (on_air (h z hz).1 (h z hz).2) i t).symm

def song (p : Skt × 𝓡) : Clip := boxLimit (update p)

theorem solution : RigOn song rangeSet ∧
    ∀ p ∈ rangeSet, song p ∈ box ∧ update p (song p) = song p := by
  have b : IsBox box := tapeBox (Real.exp_nonneg _)
  have hθ : ‖ns (-0.01)‖ < 1 := by trop
  have n : ns (-0.01) ≠ 0 := (cpowN_pos _).ne'
  obtain ⟨rig, prop⟩ := b.boxLimit_spec update analytic hθ (fun p hp g hg =>
    ⟨_, (tape (on_air hp hg)).smul (by trop), smul_inv_smul₀ n _⟩)
  exact ⟨rig, fun p hp => ⟨b.smul_subset hθ.le (prop p hp).1, (prop p hp).2.1⟩⟩

/-- At the fixed point and on the plateau the moment is the slow
background minus a low pass remainder. -/
lemma cancellation (hp : p ∈ rangeSet) (hg : g ∈ box) (fix : update p g = g)
    (i : Fin degree) (ht : taper t = 1) :
    echo (planned p.1 p.2 (cut g)) i.val t =
      echo (baseLoad p.2) i.val t - (cre (g i t) - sweep (cut g) i.val t) := by
  have h : cre (g i t) = error p.1 p.2 (cut g) i.val t := by
    conv_lhs =>
      rw [← fix, update, record_apply (on_air hp hg), cre_ofReal, line, ht, one_mul]
  rw [h, error]
  abel

lemma quiet (hp : p ∈ rangeSet) (hg : g ∈ box) (fix : update p g = g)
    (i : Fin degree) (x) (hx : x ∈ Icc (13 / 20) (1 - 2 / 3 * Slot.t0)) :
    JetBound hushCap (signal (perform (planned p.1 p.2 (cut g))) p.2 (i.val + 1)) x signalCost := by
  have in_dom : x ∈ hours.dom :=
    hours.Icc_dom ⟨(show (0.4 : 𝓡) ≤ 13 / 20 by norm_num).trans hx.1,
      hx.2.trans (show _ ≤ 1 - Slot.t0 / 2 by linear_combination Slot.t0_pos.le / 6)⟩
  by_cases h : ‖-1 + x‖ < ‖span‖
  · have tail : -1 + x ≤ -(2 / 3) * Slot.t0 := by linear_combination hx.2
    have base := SignalLaw.jet (perform_lit (base_valid (s := true) hp.2))
      (i.val + 1) x in_dom hx.1
    have sub : hushCap ⊆ {v | ‖v‖ ≤ (tempo true x)⁻¹} :=
      fun v (hv : ‖v‖ ≤ _) => show ‖v‖ ≤ (1 : ℝ)⁻¹ from hv.trans (by trop)
    have low := JetBound.comp_affine (-1) (ContinuousLinearMap.id 𝓡 𝓡)
      ((SynthLaw.make hg).2 i (-1 + x)) (fun _ (hv : _ ∈ hushCap) => hv)
    refine (((base.mono_set sub).sub low).mono (max_le le_rfl (by trop))).congr ?_
    have tx : Tendsto (fun y => -1 + y) (𝓝 x) (𝓝 (-1 + x)) :=
      tendsto_const_nhds.add tendsto_id
    filter_upwards [tx.eventually (plateau tail h)] with y hy
    have e := cancellation hp hg fix i hy
    rw [echo, echo, add_neg_cancel_left] at e
    exact e
  · have v := Allowed.play (allowed hp hg)
    refine (SignalLaw.jet (perform_lit v) _ x in_dom hx.1).mono_set
      fun u (hu : ‖u‖ ≤ Real.exp (-0.1)) => ?_
    change ‖u‖ ≤ ‖1 - x‖⁻¹⁻¹
    rw [show 1 - x = -(-1 + x) by abel]
    trop [hu, not_lt.mp h]

lemma solved_allowed (hg : Attested .wide gr) (hs : ‖σ‖ ≤ presetCost) :
    Allowed gr σ (cut (song (gr, σ))) := by
  have hp : (gr, σ) ∈ rangeSet := ⟨hg, hs⟩
  exact allowed hp (solution.2 _ hp).1

theorem fit : ∃ _ : Pedal, ∃ _ : PedalLaw, QuietLaw := by
  let inst : Pedal := {
    profiles := fun gr σ => (planned gr σ (cut (song (gr, σ)))).2
    bass := baseLoad 0 }
  refine ⟨inst, {
      bass_valid := base_valid (by rw [norm_zero]; exact Real.exp_nonneg _)
      preset_connected := fun hg hs =>
        ⟨Allowed.play (solved_allowed hg hs), (solved_allowed hg hs).amplify true⟩
      preset_disc := ?_
      preset_front := fun _ _ => planned_front _ _ _
      preset_actual := fun hg hn hs => Allowed.actual (solved_allowed hg hs) hn
      preset_relative := ?_ }, ⟨?_⟩⟩
  · intro gr σ dg ds vg vs
    have vp z hz : (gr z, σ z) ∈ rangeSet := ⟨vg z hz, vs z hz⟩
    exact Allowed.disc dg ds
      (SynthLaw.rig _ (solution.1 (dg.prodMk ds) vp)
        (fun z hz => (solution.2 _ (vp z hz)).1))
      (fun z hz => solved_allowed (vg z hz) (vs z hz))
  · exact ⟨_, Real.exp_lt_one_iff.mpr (by norm_num), fun hg hn hs hg' hn' hs' =>
      (solved_allowed hg hs).relative hn (solved_allowed hg' hs') hn'⟩
  · intro gr σ hg hs k hk x hx
    have hp : (gr, σ) ∈ rangeSet := ⟨hg, hs⟩
    have sol := solution.2 _ hp
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ hk.1).elim
    | succ i => exact quiet hp sol.1 sol.2 ⟨i, hk.2⟩ x hx

end Tuner

end

public theorem pedalStep :
    WStep (EngineLaw ScoreSpec ProtocolLaw MovingLoop.Room Choir.Law SynthLaw SignalLaw SkylineLaw)
      (Pedal PedalLaw : QuietLaw) := by
  filter_upwards with _
  intros
  exact Tuner.fit

end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
