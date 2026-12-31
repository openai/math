module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailJack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RouteCell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailLeadTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTransportBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Incoming leads: from prescribed tones to hot plots

We use two different descriptions of the incident data at the
axis, corresponding to two plots of the regular chord:

1. From the low plot, without trimming, we get good leading bounds
   and metadata at every order. Also here: match to the first strum.
2. From the high plot, just through the solved tick, we can realize
   those leads as the tones of an exact packet, with all its wave
   cancellations. Thus we can prescribe only leading order at
   each tone and still get the sharp estimate of `Jack`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open ER Veil Job.Venue
open scoped Accelerate

variable {G : Gauge} {I : Set ℝ} {c : Source.Config} {j : Job c}

local notation "𝔓" => ℝ × ℝ

/-!
## The incoming leads

Prescribe incidence by ray-label polarization data. Per tone the
lead is a combination of two columns, with coefficients constant
along the ray (`Job.lead` in `Incoming`). Here prove:
* column cost and thus leading cost on the rig;
* echo or early vanishing;
* seed amplitudes (first strum) approximate their leads.

Even through unsolved orders, the column coefficients are well
defined from the *regular* chord plot. No trimming or transport
needed for these mere bounds. (Compare the top-order gain arguments
in `Jack`.)
-/

section
open Skein Gauge

/-! ### Columns from the regular chord plot -/

namespace Jack

/-- Pair of columns in reference time. -/
private def pairCols (j : Job c) (n : ℤ) (q : Chord c) (t : ℝ) : Fin 2 → Ten ℝ :=
  (q.pitch (j.now n t)).cols j t

private lemma pairCols_eq (n q t) :
    pairCols j n q t = fun k => col j n k q (j.now n t) := by
  simp [pairCols, col, Job.now]

private lemma pairCols_bound [c.Ready] {q : ℋ (𝔓 → Chord c)}
    (h : Concert j G I q) {n : ℋ ℤ} {t : ℋ ℝ} (ht : Ev (j.now n t ∈ I)) :
    G.Sym ⊤ (fun z => pairCols j n (q z.1) z.2) (0, t) 1 (depthSize j t j.m) := by
  simp only [pairCols_eq]
  have d := driftOne G ((0 : 𝔓), t)
  apply Sym.pi
  intro k
  refine ((d.fst.prodMk (d.snd.add (Drift.const (n * j.root.L)))).fits_one.postSym
    (col_bound h ht n k)).mono ?_
  simp only [factor, Job.now, add_sub_cancel_right, depthSize, h.ground.deck.nest.rates]
  exact Dom.refl

end Jack
open Jack

variable [c.Ready]

namespace Scorecard
variable {b : Logbook c} (h : Scorecard j b)
include h

private lemma pair_c (n : ℤ) (t : ℝ) :
    CAt ⊤ (fun z => pairCols j n (b.low j z.1) z.2) (0, t) :=
  (pairCols_bound (h.score (j.now n t + 1)).concert
    (Ev.all (lt_add_one (j.now n t)))).uc.cAt

private lemma pair_tc (z : Tick) (n t) :
    plotCoeff z (fun p => pairCols j n (b.low j p) t) = j.column b z n t :=
  (h.column_tc (h.records z) n t).tc

private lemma column_c (z : Tick) (n : ℤ) (t : ℝ) : CAt ⊤ (j.column b z n) t := by
  simpa only [h.pair_tc] using
    reg_plotCoeff (f := fun p x => pairCols j n (b.low j p) x) (h.pair_c n t) z

omit h [c.Ready] in
private lemma echo {q : Chord c} (hq : q.Periodic j) (n t) :
    pairCols j n q t = pairCols j 0 q t := by
  simp [pairCols, Job.now, hq.pitch.int_mul n t]

private lemma column_echo {pin} (ht : Tempo j pin b) {z : Tick} (hz : (pin && z.δ) = false) (n t) :
    j.column b z n t = j.column b z 0 t := by
  rw [← h.pair_tc, ← h.pair_tc]
  exact echo_tc (h.pair_c n t).left (h.pair_c 0 t).left hz <|
    .of_forall fun _ he => echo (ht.periodic h he) n t

private lemma column_past (ht : Tempo j true b) {z : Tick} (hz : z.δ = true)
    {n t} (hl : j.now n t ≤ 0) : j.column b z n t = 0 := by
  rw [← h.pair_tc]
  apply past_tc (h.pair_c n t).left hz
  have hp := past_close (x := X.cons (j.now n t) 0) (by simpa only [X.cons_zero] using hl)
    (h.score 1).concert (.of_forall (ht.low_past h))
  simp only [X.cons_zero] at hp
  exact hp.mono fun _ he => congrArg (fun p => p.cols j t) he.2

lemma lead_echo {pin} (ht : Tempo j pin b) (e : Tick) (u : Harp j) {a : Tone}
    (hz : (pin && a.δ) = false) (i n) :
    j.lead e u b a i n = j.lead e u b a i 0 := by
  by_cases he : e ≤ a.tick ∧ Tone.Admits e.n a.k
  · funext x
    rw [Job.lead_pos_case he, Job.lead_pos_case he, h.column_echo ht]
    simp only [Tick.less, ← Bool.and_assoc]
    rw [show a.tick.δ = a.δ from rfl, hz]
    rfl
  rw [Job.lead_neg_case he]; rfl

lemma lead_late (ht : Tempo j true b) {e : Tick} (hp : e.δ = false)
    (u : Harp j) {a : Tone} (ha : a.δ = true)
    (i n x) (hl : j.now n (x 0) ≤ 0) : j.lead e u b a i n x = 0 := by
  by_cases he : e ≤ a.tick ∧ Tone.Admits e.n a.k
  · rw [Job.lead_pos_case he, h.column_past ht _ hl, blend_zero_left]
    simp [Tick.less, hp, ha]
  rw [Job.lead_neg_case he]; rfl

private lemma column_zero (n t) :
    j.column b 0 n t = fun k => lifts j k t := by
  rw [← h.pair_tc, plotCoeff_origin, pairCols, h.base_pitch,
    show j.chord.pitch (j.now n t) = j.chord.pitch t from
      h.ground.station_periodic.pitch.int_mul n t,
    (h.ground.tuned _).pitch_cols (h.ground.audible t).valid j t, h.ground.chord_play]
  rfl

private lemma entry (u : Harp j) (a : Tone) (i n x) :
    j.lead a.tick u b a i n x =
      blend (fun k => lifts j k (x 0)) (u i a.k ((j.beam i).dec x)) := by
  rw [Job.lead_pos_case ⟨le_rfl, a.admits⟩,
    show a.tick.less a.tick = 0 from Tick.ext (by simp [Tick.less]) (by simp [Tick.less]),
    h.column_zero]

end Scorecard

private lemma Score.column_bound {b : ℋ (Logbook c)} (h : Score j G I b)
    (z : Tick) {n : ℋ ℤ} {t : ℋ ℝ} (ht : Ev (j.now n t ∈ I)) :
    G.Sym ⊤ (j.column b z n) t 1 (depthSize j t j.m) := by
  have hs := pairCols_bound h.concert ht
  have coeff := plot_est (c := 1) (by simpa only [Sum.elim_one_one] using hs) z
  exact coeff.congr (h.card.mono fun h => .of_forall fun _ => (h.pair_tc z n _).symm)

/-! ### Metadata on incoming polarizations -/

open Band (keys mem_keys)

variable {v : j.Venue} {i : j.Id} {e : Tick}
local notation "w" => (4 * j.w)
local notation "W" => (32 * j.w)

namespace Harp
variable {k : ℤ}

variable {u : ℋ (Harp j)}

section
omit [c.Ready]

/-- Metadata through the keys we actually use (finite, so that we can
transfer it through `Ev`). -/
def Choir (i : j.Id) (e : Tick) (u : Harp j) : Prop :=
  ∀ r ∈ keys e, COn ⊤ (u i r) {x | Label x} ∧
    ∀ x, Label x → u i (-r) x = star (u i r x)

/-- Same, plus uniform bounds. -/
structure Tune (G : Gauge) (i : j.Id) (e : Tick) (u : ℋ (Harp j)) : Prop where
  choir : Ev (Choir i e u)
  brass (r) (_ : r ∈ keys e) (x : ℋ Pt) (_ : Ev (x ∈ Labels (j.beam i).o W)) :
    G.Sym ⊤ (u i r) x 1 1

lemma OK.tune {K : Scale} {b : ℝ} (h : OK j K b u) (i e) : Tune K.g i e u :=
  ⟨(Filter.eventually_all_finset (keys e)).mpr (fun r _ => (h.smooth i r).and (h.real i r)),
   fun r _ _ hx => h.sym i r _ (hx.mono fun m => m.1)⟩

lemma Choir.tune {u : Harp j} (h : Choir i e u) : Tune ordinary i e u :=
  ⟨Ev.all h, fun r hr _ hx =>
    (Safe.of_compact (labels_compact ..) hx).sym (fun x m => (h r hr).1 x m.1)⟩

lemma Choir.flip {u : Harp j} (h : Choir i e u)
    (b : Logbook c) (n : ℤ) (t : Tone) (x : Pt) (hx : Label ((j.beam i).dec x)) :
    j.lead e u b t.opp i n x = star (j.lead e u b t i n x) := by
  have ha : Tone.Admits e.n (-t.k) ↔ Tone.Admits e.n t.k := by unfold Tone.Admits; omega
  simp only [Job.lead, Tone.tick_opp, Tone.k_opp, ha]
  split
  next he =>
    rw [(h _ (mem_keys.mpr he.2)).2 _ hx, blend.conj]
    rfl
  · exact (star_zero _).symm

end

lemma Tune.follow (h : Tune G i e u) (hs : Scene v) (hk : Tone.Admits e.n k)
    {y : ℋ Pt} (hy : Ev (y ∈ strip v i w)) :
    G.Sym ⊤ (u i k ∘ (j.beam i).dec ∘ v.fly i) y 1 1 :=
  (play hs).follow (hy.mono fun m => rig_mono (play hs).four m) (h.brass k (mem_keys.mpr hk))

end Harp

/-! ### Leads along the ray -/

lemma Scorecard.lead_c {b : Logbook c} (h : Scorecard j b) {u : Harp j} {a : Tone}
    (hs : Scene v) (hu : Harp.Choir i e u) (n : ℤ) :
    COn ⊤ (j.lead e u b a i n) (v.band i w) := by
  intro x hx
  by_cases hp : e ≤ a.tick ∧ Tone.Admits e.n a.k
  · have m := (play hs).atBand (play hs).four hx
    rw [funext (Job.lead_pos_case hp u i n)]
    exact blend.reg ((h.column_c _ _ _).chain (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt)
      (((hu _ (mem_keys.mpr hp.2)).1 _ m.lab.1).chain m.dec_reg)
  rw [Job.lead_neg_case hp]; exact contDiffAt_const

/-- Lead cost through the lid. -/
lemma Score.lead_bound {b : ℋ (Logbook c)} (h : Score j G I b) {u : ℋ (Harp j)} {a : Tone}
    (hv : v.Sound) (hu : Harp.Tune G i e u) (n : ℋ ℤ) :
    v.RigBd G I i n w j.m (j.lead e u b a i n ∘ v.fly i) := by
  intro z hz
  by_cases hp : e ≤ a.tick ∧ Tone.Admits e.n a.k
  · have cost := hu.follow ⟨h.ground, hv⟩ hp.2 (hz.mono fun h => strip_rig h)
    refine (blend.sym
      (((driftOne G z).apply 0).fits_one.postSym
        (h.column_bound (a.tick.less e) (hz.mono fun hz => hz.2.2))) cost).congr ?_
    refine .all <| .of_forall fun x => ?_
    simp only [Function.comp_apply, Job.lead_pos_case hp, v.fly_time]
  simp only [Job.lead_neg_case hp]
  exact Sym.zero

/-! ### Starting amplitude -/

namespace Scene
variable (hs : Scene v)
include hs

private lemma amp_c {y : Pt} (hy : y ∈ strip v i w) :
    CAt ⊤ (v.amp i ∘ v.fly i) y := by
  have hw : w ≤ W := (play hs).four
  have hm := band_mono (show w ≤ 8*j.w by linarith only [hs.sound.pos])
    ((play hs).fly_leg hw hy).1
  exact ((hs.sound.voice hs.ground.deck).regular i _
    ⟨hm.1.1, hs.sound.exterior_punct (by linarith only [hs.sound.pos]) hm.2 hm.1⟩).chain
      ((play hs).atStrip hw hy).reg

open Set

/-- Match the leading term at the first strum. -/
private lemma start {z : ℋ Pt} (hz : Ev (z ∈ strip v i w)) :
    ordinary.Sym ⊤ (fun x => v.amp i (v.fly i x) - (fun k => lifts j k (x 0)))
      z 1 (depthSize j (z 0) (j.m + bonus c)) := by
  obtain ⟨a, eq, ha, err⟩ := (hs.sound.seeded hs.ground.deck i).arrives
  have u : w < 16*j.w := by linarith only [hs.sound.pos]
  have b : 16*j.w ≤ W := by linarith only [hs.sound.pos]
  have hz' := hz.mono fun hz => rig_mono u.le hz
  -- Actual amplitude minus the arriving one is zero through the
  -- cut, hence has any order bound by thickness.
  have dif (s : ℋ ℝ) : ordinary.Sym ⊤ ((v.amp i ∘ v.fly i) - a) z 1 s := by
    have d : Ev (z ∈ closure (interior (Function.eval 0 ⁻¹' Iic (v.cut i)))) := by
      evt [hz]
      have c : Continuous (Function.eval 0 : Pt → ℝ) := continuous_apply 0
      have o : IsOpenMap (Function.eval 0 : Pt → ℝ) := isOpenMap_eval _
      rw [← o.preimage_interior_eq_interior_preimage c, ← o.preimage_closure_eq_closure_preimage c,
        interior_Iic, closure_Iio]
      exact hz.1
    refine Sym.zero.via_thick ?_ d ?_
    · exact fun n h => (hz.and ((ha z hz').uc n h)).mono fun m => ((hs.amp_c m.1).lower h).sub m.2
    evt [hz]
    have patch := hs.sound.patch_interior b u hz.2.1
    filter_upwards [X.continuous_tail.continuousAt (mem_interior_iff_mem_nhds.mp patch),
      ((play hs).atStrip (play hs).four hz).dec] with y hy dec ht
    simp only [Function.comp_apply] at dec
    symm
    apply sub_eq_zero.mpr
    funext k
    rw [eq y ⟨ht, hy, trivial⟩, Function.comp_apply, amp, v.fly_time, dec]
  refine ((dif _).add (err z hz')).congr ?_
  exact .all <| .of_forall fun _ => (sub_add_sub_cancel ..).symm

variable {u : ℋ (Harp j)}

omit hs in
private lemma blend_sub (x y a) : blend x a - blend y a = blend (x-y) a := by
  simp only [blend, ← Finset.sum_sub_distrib, ← smul_sub, Pi.sub_apply, Complex.ofReal_sub]
  rfl

lemma strum_error {a : Tone} (hu : Harp.Tune G i a.tick u)
    {b : ℋ (Logbook c)} (h : Ev (Scorecard j b)) (n : ℋ ℤ) :
    v.RigBd G I i n w (j.m + bonus c)
      ((v.strum u i a.k - j.lead a.tick u b a i n) ∘ v.fly i) := by
  intro z hz
  have hm := hz.mono fun hz => strip_rig hz
  refine (blend.sym (hs.start hm).of_ordinary (hu.follow hs a.admits hm)).congr ?_
  evt [h]
  refine .of_forall fun x => ?_
  rw [Function.comp_apply, Pi.sub_apply, h.entry, strum, blend_sub, v.fly_time]
  rfl

end Scene

end

/-!
## Packet matching incident tones

Build real hot plots for the incoming driver estimate. The leading
lane is the TT `packet`; the working lane is `gig` (packet plus
lower-cost correction). Here we tie the *exact* two-wire lift of
`Jack` to the `lead` of `Incoming`. This will let us work with trial
amplitudes specified just by leading-order data at the top tick,
yet test them using exact axial cancellations on plots.

* Analytic encoding. Each wire is weighted by a finite sum of
  emitted keys (`jitterVec`, angularly differentiated as necessary).
  Wire amplitudes themselves use the high plot's axial columns.
  Therefore `packet_tc` as long as those columns give the correct
  coefficients (by trench matching). Crucial parity point in
  regrouping harmonics: a nonvanishing column coefficient only raises
  the tick index by an **even** number of steps (the separate
  variation bit doesn't affect the frequency rule).
* Complete to a sampling plot for the actual or trial amplitudes,
  by finite coefficient sums on the difference from leads
  (`Scorecard.sample`). Only need the through-stage Taylor data.
* Cost. In the centered regime, `gig` is live as soon as those errors
  pay a bonus. The comoving time gain of its `weight` comes from
  exact constancy along rays. Thus we can apply `Jack`. We also
  transfer costs on phase coefficients to the plotted phase.
-/

open Band Jack Set Filter Topology Wedge

namespace Flare

variable (ℓ : ℕ) (θ : ℝ)
variable (e : Tick) (u : Harp j) (b : Logbook c) (i : j.Id) (n : ℤ)

def weight (k : Fin 2) : Lane ℝ :=
  fun p x => e.mono p * jitterVec (punch ℓ θ) e u i (j.echo (-n) x) k

/-- Leading packet, with exact columns (not truncated in tick). -/
def packet : Lane (Ten ℝ) :=
  b.tt j n (weight ℓ θ e u i n)

def leading (a : Tone) :=
  j.lead e u b a i n ∘ j.echo (-n)

end Flare

/-! ### Coefficient matching -/

namespace Scorecard
variable [c.Ready] {b : Logbook c} (h : Scorecard j b)
include h

private lemma wire_c (n k x) : CAt ⊤ (Function.uncurry (b.wire j n k)) (0, x) := by
  have hb := (col_bound (h.score (x 0 + 1)).high
    (τ := x 0) (Ev.all (lt_add_one (x 0))) n k).uc.cAt
  exact hb.chain (x := ((0 : 𝔓), x)) (f := fun s => (s.1, s.2 0)) (by unfold CAt; fun_prop)

open Flare

variable (ℓ : ℕ) (θ : ℝ) (e : Tick) (u : Harp j) (i : j.Id) (n : ℤ)
  {t : Tick} (hs : ∀ s ≤ t, b.error j s = 0) (x : Pt)

include hs

/-- At tick t, the leading packet encodes the leads via the finite
angle test of `Bandpass`. -/
lemma packet_tc :
    tc t (packet ℓ θ e u b i n) x =
      ∑ a ∈ t.tones, hot ℓ θ a (leading e u b i n a x) := by
  let y := j.echo (-n) x
  let v := fun p k => b.wire j n k p x
  have hv : ColumnTC j b (t.less e) n (y 0) v := by
    rw [show y 0 = x 0 - n*j.root.L by simp [y, j.echo_time, sub_eq_add_neg]]
    have g := h.high_records (z := t.less e) fun z hz => hs z (hz.trans (t.less_le e))
    simpa only [Job.now, sub_add_cancel] using! h.column_tc g n (x 0 - n*j.root.L)
  have eq (p) : packet ℓ θ e u b i n p x =
      e.mono p • applyColumn (v p) (jitterVec (punch ℓ θ) e u i y) := by
    simp [packet, Logbook.tt, Flare.weight, applyColumn_eq, v, y, mul_smul]
  simp only [tc, eq]
  exact lead_tc (punch ℓ θ) e t u b i n y hv

end Scorecard

/-! ### Realization -/

namespace Flare

/-- Complete to a plotted lane, correcting **only** the errors
by polynomial realization. -/
def gig (z e : Tick) (u : Harp j) (b : Logbook c) (i : j.Id) (n : ℤ)
    (a : Tone → Pt → Ten ℂ) (ℓ : ℕ) (θ : ℝ) : Lane (Ten ℝ) :=
  packet ℓ θ e u b i n + packets z (hot ℓ θ) (a - leading e u b i n)

end Flare

open Flare

namespace Scorecard
variable [c.Ready] {b : Logbook c} (h : Scorecard j b)
  {v : j.Venue} (hv : Scene v)
  {u : Harp j} {i : j.Id} {e : Tick} (hu : Harp.Choir i e u)
  {n : ℤ} {x : Pt} (hx : j.echo (-n) x ∈ v.band i (4*j.w))
include h hv hu hx

lemma leading_c (a : Tone) : CAt ⊤ (leading e u b i n a) x :=
  (h.lead_c hv hu _ _ hx).chain (j.echo_reg (-n) x)

private lemma packet_c (ℓ : ℕ) (θ : ℝ) :
    CAt ⊤ (Function.uncurry (packet ℓ θ e u b i n)) (0, x) := by
  have m := (Skein.play hv).atBand (Skein.play hv).four hx
  have g k : CAt ⊤ (fun x => jitterVec (punch ℓ θ) e u i (j.echo (-n) x) k) x := by
    unfold jitterVec
    apply ContDiffAt.sum
    intro r hr
    have hr := (((hu r hr).1 _ m.lab.1).chain m.dec_reg).chain (j.echo_reg (-n) x)
    exact CAt.clm (contDiffAt_pi.mp hr k) _
  unfold Function.uncurry packet Logbook.tt Flare.weight
  apply ContDiffAt.sum
  intro k _
  exact ((e.mono_c.contDiffAt.comp ((0 : 𝔓), x) contDiffAt_fst).mul
    ((g k).comp _ contDiffAt_snd)).smul (h.wire_c n k x)

lemma sample {z : Tick} (hs : ∀ s ≤ z, b.error j s = 0)
    {a : Tone → Pt → Ten ℂ} (ha : ∀ t : Tone, t.tick ≤ z → CAt ⊤ (a t) x)
    (ℓ : ℕ) (θ : ℝ) :
    Sample z x (hot ℓ θ) a (gig z e u b i n a ℓ θ) := by
  have hp : Sample z x (hot ℓ θ) (leading e u b i n) (packet ℓ θ e u b i n) :=
    ⟨h.packet_c hv hu hx ℓ θ, fun _ _ => h.leading_c hv hu hx _,
     fun _ ht => .of_forall (h.packet_tc _ _ _ _ _ _ fun _ l => hs _ (l.trans ht))⟩
  have hr := sample_packets (hot ℓ θ) (a - leading e u b i n)
    (fun t ht => (ha t ht).sub (hp.source t ht))
  simpa only [gig, add_sub_cancel] using hp.add hr

end Scorecard

/-! ### Estimates in the centered regime -/

open Gauge
variable {z : Center j G}

namespace Center

private lemma pulse_mono (t : Tick) {f : ℋ ScalF} (h : z.Phase₀ f) :
    z.pulse (fun p x => t.mono p * f x) := by
  have hm : z.pulse (fun p _ => t.mono p) :=
    ⟨Sym.comp (f := Prod.fst) (x := ((0 : X 2), z.x))
      ((Safe.const (mem_univ _)).sym (fun _ _ => (t.mono_c.comp pair.contDiff).contDiffAt))
      .fst_proj,
     Sym.zero.congr (.all (.of_forall fun _ => pd_const 0 _))⟩
  refine pulse_mul hm ?_
  exact ⟨Sym.comp (f := Prod.snd) (x := ((0 : X 2), z.x)) h.all .snd_proj,
    Sym.comp (f := Prod.snd) (x := ((0 : X 2), z.x)) h.time .snd_proj⟩

private lemma pulse_sum {ι : Type} (s : Finset ι) {f : ℋ (ι → Lane ℝ)}
    (h : ∀ i ∈ s, z.pulse (f i)) :
    z.pulse (fun p x => ∑ i ∈ s, f i p x) := by
  refine ⟨Sym.sum s fun i hi => (h i hi).all,
    (Sym.sum s fun i hi => (h i hi).time).congr ?_⟩
  evt [(eventually_all_finset s).mpr (fun i hi => (h i hi).all.uc 1 le_top)] with hh
  filter_upwards [(eventually_all_finset s).mpr (fun i hi => (hh i hi).ev_nat)] with u hu
  exact pd_sum 0 fun i hi => (Petal.slice_c (hu i hi)).diff1

lemma pulse_steps {τ : Tick} {a : ℋ (Tick → ScalF)}
    (hp : ∀ t ≤ τ, z.Phase₀ (a t)) : z.pulse (steps τ a) := by
  unfold steps
  exact pulse_sum _ (f := fun t p x => t.mono p • a t x) fun t ht =>
    pulse_mono t (hp _ (Finset.mem_Iic.mp ht))

end Center

namespace Center.OnRig
open scoped Dominance
variable [c.Ready] {v : j.Venue} {i : j.Id} {n : ℋ ℤ} (h : z.OnRig v i n)
include h

/-- Decoded data have the same good cost as a phase:
constant along the ray, hence a gain in the centered time derivative. -/
private lemma dec_phase {f : ℋ ScalF}
    (hu : ∀ y : ℋ Pt, Ev (y ∈ Labels (j.beam i).o (32*j.w)) → G.Sym ⊤ f y 1 1) :
    z.Phase₀ (f ∘ (j.beam i).dec ∘ j.echo (-n)) := by
  have p := Skein.play (v := v) ⟨z.g, h.hv⟩
  have m := (h.shift_rig (I := univ) (.all trivial)).mono fun r =>
    Skein.strip_rig (Skein.rig_mono h.width r)
  refine z.phase_of_map _ (f ∘ (j.beam i).dec ∘ v.fly i) _ ?_ h.shift_drift h.shift_time
    (p.follow m hu) (Sym.zero.congr (m.mono fun m => p.along_tail_pd m _))
  evt [h.fly_shift] with e
  filter_upwards [e] with x e
  exact congrArg (f ∘ (j.beam i).dec)
    ((congrArg (j.echo (-n)) e.symm).trans (j.echo_neg_echo ..))

private lemma weight {u : ℋ (Harp j)} {e} (hu : Harp.Tune G i e u) (ℓ : ℕ) (θ : ℝ) (k) :
    z.pulse (Flare.weight ℓ θ e u i n k) := by
  have m := h.dec_phase (f := fun y => ∑ r ∈ keys e, punch ℓ θ r (u i r y k)) fun y hy =>
    Sym.sum _ fun r hr => ((hu.brass r hr y hy).apply k).clm _
  exact pulse_mono _ m

lemma pays : z.Pays n := by
  obtain ⟨a, b⟩ := h.compare
  have p : Ev (0 < z.dref n) := Ev.all (Real.exp_pos _)
  have hd : G.Dom (z.dref n ^ j.m) (z.d ^ j.m) := by
    dominance only [a.of_ordinary (G := G), b.of_ordinary (G := G), z.pos, p]
  refine hd.congr ?_
  evt []
  simp [Center.dref, Center.ref, factor, j.echo_time, sub_eq_add_neg]

lemma live {τ e : Tick} {u : ℋ (Harp j)} {b : ℋ (Logbook c)}
    {a : ℋ (Tone → Pt → Ten ℂ)}
    (hu : Harp.Tune G i e u)
    (ha : ∀ t : Tone, t.tick ≤ τ →
      G.Sym ⊤ (a t - leading e u b i n t) z.y z.cost (z.d ^ (j.m + bonus c)))
    (ℓ : ℕ) (θ : ℝ) :
    Live z b n (gig τ e u b i n a ℓ θ) := by
  refine ⟨Flare.weight ℓ θ e u i n, h.weight hu ℓ θ, ?_⟩
  simp only [gig, packet, add_sub_cancel_left]
  exact packet_order _ ha

end Center.OnRig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
