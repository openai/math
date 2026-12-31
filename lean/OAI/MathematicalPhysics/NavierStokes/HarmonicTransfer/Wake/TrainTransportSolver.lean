module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Fare
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Axis.Replay.WakeTransport
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.ScalarTransport
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Slab
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back

/-!
# The train transport solver

We give the two main constructions:

* At the nominal motion, solve transport with or without a damping term
  (`shuttle`). For broad trains, pass to atoms. Since we cannot necessarily
  decompose silent data in terms of silent atoms, we cut every atom off
  on a shorter initial interval; retarded estimates recover silence and
  allow passage to the closure.

* For velocities near a reference, solve even allowing a divergence
  source. This source and the difference of material derivatives are
  small operators with the **weighted** pricing of Fare: both types of
  perturbation are small after applying the retarded ret.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wake
open InverseSweeps (Still Plain)
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

/-! ## Contraction mapping package -/

noncomputable def solution {X : Type*} [NormedAddCommGroup X] (F : X → X) :=
  limUnder atTop (fun n => F^[n] 0)

structure Picard {X : Type*} [NormedAddCommGroup X]
    (S : Set X) (F : X → X) : Prop where
  mem : solution F ∈ S
  eq : F (solution F) = solution F
  lim : Tendsto (fun n => F^[n] 0) atTop (𝓝 (solution F))
  zero : 0 ∈ S
  maps : MapsTo F S S
  uniq {x} : x ∈ S → F x = x → x = solution F

namespace Picard
variable {X : Type*} [NormedAddCommGroup X] {S : Set X} {F : X → X}

theorem contracting [CompleteSpace X] (hc : IsClosed S) (hz : 0 ∈ S)
    (hm : MapsTo F S S) {r : ℝ} (hs : r < 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ r * ‖x - y‖) : Picard S F := by
  obtain ⟨y, hy, he, hl⟩ := exists_fix_norm hc.isComplete hz hm hs h
  obtain rfl : solution F = y := hl.limUnder_eq
  refine ⟨hy, he, hl, hz, hm, ?_⟩
  intro x hx hx'
  by_contra hn
  have e := h x hx _ hy
  rw [hx', he] at e
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) hs).not_ge e

theorem invariant (hp : Picard S F) {J : Set X} (hc : IsClosed J) (hz : 0 ∈ J)
    (h : ∀ x ∈ S, x ∈ J → F x ∈ J) : solution F ∈ J := by
  apply hc.mem_of_tendsto hp.lim
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ (hp.maps.iterate n hp.zero) ih

theorem rig [Scale] [NormedSpace 𝓡 X] [IsUltrametricDist X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y] {U : Set Y}
    (F : Y → X → X) (h : ∀ y ∈ U, Picard S (F y))
    (hr : ∀ g : Y → X, RigOn g U → MapsTo g U S → RigOn (fun y => F y (g y)) U) :
    RigOn (fun y => solution (F y)) U := by
  refine RigOn.of_tendsto (f := fun n y => (F y)^[n] 0) ?_ fun y hy => (h y hy).lim
  intro n
  induction n with
  | zero => exact RigOn.const _
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact hr _ ih fun y hy => (h y hy).maps.iterate n (h y hy).zero

end Picard

section
open HarmonicTransfer.Frame

variable [Scale]

namespace Pad

abbrev reach := Time.start + emissionTimescale + emissionTimescale
def strip := Time.ramp reach

lemma strip_zero {s} (hs : s ∈ timeTile.dom) (he : Plain s) : strip s = 0 :=
  Time.ramp_zero hs
    (he.le.trans (by unfold reach; linarith only [show 0 < emissionTimescale by tfast]))

lemma wake : Early reach := by
  have h : Early (Time.start + emissionTimescale) := early_start.shift_le (by simp)
  exact h.shift_le (by simp [reach])

def mask : TrigonometricField qSlab := TrigonometricField.fst
    (TrigonometricField.fst (TrigonometricField.fst strip))

lemma eq {x} (hx : x ∈ qSlab.dom) : mask x = strip (t x) := by
  rw [mask, TrigonometricField.fst_apply _ hx,
    TrigonometricField.fst_apply _ hx.1, TrigonometricField.fst_apply _ hx.1.1]
  rfl

def pkt : Qpkt := Pack.single 0 mask

lemma play {x} (hx : x ∈ physQ.dom) : pkt.playQ x = strip (t x) := by
  rw [pkt, Packet.playQ_single _ hx]
  exact eq (deckQ.dom hx)

lemma compact : CompactSym .wide pkt := by
  have h : Rectification.WithRates .wide (TrigonometricField.fst strip) :=
    .fst ((Time.rate_ramp _).mono (fun _ _ => by tfast) (fun _ _ => by tfast))
  have g := (vert_liftY.isMacro h.dc).compactLift
  rwa [liftQ, liftY, Rectification.dc, Pack.map_single, Pack.map_single] at g

lemma flat {x} (hx : x ∈ qSlab.dom) (hs : Plain (t x)) : mask x = 0 :=
  (eq hx).trans (strip_zero hx.1.1.1 hs)

lemma restore {f} (hf : TrigonometricField.Silent f) : pkt.playQ * f = f := by
  ext x hx
  rw [TrigonometricField.mul_apply, play hx]
  rcases le_total (t x) reach with h | h
  · rw [hf x hx (wake.mono h), mul_zero]
  · have ht : t x ∈ timeTile.dom := hx.1.1.1.1.1
    rw [strip, Time.ramp_one ht h, one_mul]

end Pad

/-! ## Splitting off the quiet stream -/

namespace Dense
open Wake.Axis (Stream Velocity)
open Compact (Symbol speed pitch damp)
open Packet (playQ)
open Axis.Replay (Recent)
open Filter Topology

variable {r : Reference}

private lemma plays (hr : r.Good) : ∃ s : Stream, s.Plays r.motion := by
  obtain ⟨_, h⟩ := hr.solution
  refine ⟨⟨r.run.du, r.run.dv,
    ⟨⟨h.sym.du, hr.y_u, hr.real_run.du⟩, h.du.norm.trans (by tfast), h.silent.du, hr.short_u⟩,
    ⟨⟨h.sym.dv, hr.y_v, hr.real_run.dv⟩, h.dv.norm.trans (by tfast), h.silent.dv, hr.short_v⟩⟩,
    hr.u, hr.v, ?_⟩
  rw [hr.u, hr.v, show playQ speed = Ride.Grid.speed from rfl, add_sub_cancel_left]
  rfl

private def muted (f : Qpkt) : Qpkt := Pack.single 0 (f 0)

/-- Narrow with zero quiet mode. -/
private def High (f : PhysQ) := ∃ p, CompactSym .narrow p ∧ p 0 = 0 ∧ playQ p = f

section
variable {f : Qpkt}

private lemma mute (h : Velocity f) : Velocity (muted f) where
  compact := CompactSym.single (h.compact 0)
  y := Pack.single_coeff (fun _ => TrigonometricField.Rate _ _) (fun _ => .zero) (h.y 0)
  real := Pack.real_single (by rw [← neg_zero (G := Label), ← Pack.star_apply, neg_zero, h.real])
  norm := (Pack.norm_single ..).trans_le ((f.norm_apply_le _).trans h.norm)
  silent := .single (h.silent 0)
  short i x hx hz := by
    by_cases hi : i = 0
    · rw [hi, muted, Pack.single_self]; exact h.short 0 x hx hz
    · rw [muted, Pack.single_of_ne hi]; rfl

private lemma high (h : Velocity f) : High (playQ f - playQ (muted f)) :=
  ⟨_, h.compact.sub (mute h).compact,
    by rw [Pack.sub_apply, muted, Pack.single_self, sub_self], map_sub ..⟩

private lemma High.add {a b} (ha : High a) (hb : High b) : High (a + b) := by
  obtain ⟨_, hc, hz, rfl⟩ := ha
  obtain ⟨_, hc', hz', rfl⟩ := hb
  exact ⟨_, hc.add hc', by simp [hz, hz'], map_add ..⟩

private lemma High.mul {a} (ha : High a) {k} (hk : CompactSym .narrow (Pack.single 0 k)) :
    High (playQ (Pack.single 0 k) * a) := by
  obtain ⟨_, hc, hz, rfl⟩ := ha
  exact ⟨_, hk.mul hc, by rw [Pack.single_mul_apply, sub_self, hz, mul_zero], deckQ.play_mul ..⟩

private lemma muted_match (h : Velocity f) {p} (hp : p ∈ physQ.dom) (a : 𝓡) :
    playQ (muted f) p = Axis.readout (muted f) (deckQ.base p, a) := by
  rw [Axis.read_cast (mute h).toPacket, muted, Fat.lift_single_zero, Packet.playQ_single _ hp]
  exact (Fat.fst_eval _ (deckQ.dom hp) a).symm

private lemma quiet (hr : r.Good) :
    ∃ (s : Stream) (l : Motion), Axis.Replay.Hears s l ∧
      High (r.motion.u - l.u) ∧ High (r.motion.v - l.v) ∧ High (r.motion.w - l.w) := by
  obtain ⟨g, hg⟩ := plays hr
  let s : Stream := ⟨_, _, mute g.f, mute g.g⟩
  let u := playQ speed + playQ s.axial
  let v := playQ s.angular
  let l : Motion := ((u, v), playQ damp * (u - playQ speed + playQ speed * playQ pitch * v), 0)
  have hl : s.Plays l := ⟨rfl, rfl, rfl⟩
  have hu : High (r.motion.u - l.u) := by
    rw [hg.axial, hl.axial, add_sub_add_left_eq_sub]
    exact high g.f
  have hv : High (r.motion.v - l.v) := by
    rw [hg.angular, hl.angular]
    exact high g.g
  refine ⟨s, l, fun _ hp hh => hl.match_site _ hp hh
    (muted_match g.f hp _) (muted_match g.g hp _), hu, hv, ?_⟩
  rw [hg.drift, hl.drift, ← mul_sub, add_sub_add_comm, sub_sub_sub_cancel_right, ← mul_sub, mul_assoc]
  exact (hu.add ((hv.mul Compact.compact_pitch).mul Compact.compact_speed)).mul Compact.compact_damp

end

private lemma recent_derivative {f} (hf : Recent f) (v) (c : 𝓒) :
    Recent (TrigonometricField.pd v f + c • f) := by
  intro x hx he
  by_contra h
  have bad : ∀ᶠ y in 𝓝 x, ¬ (¬ Plain (t y) ∧ Late (z y)) := by
    by_cases ht : Plain (t x)
    · exact Eventually.mono ((t.continuous.tendsto x) (Iio_mem_nhds ht)) fun _ e a => a.1 e
    · let S : Fat.Sector := ⟨fun _ => True, fun _ _ => trivial⟩
      have hn : ¬ Fat.Tube S x := fun hh => h ⟨ht, hh.late⟩
      exact (Fat.Tube.outside hn).mono fun _ n a => n ⟨a.2, trivial⟩
  have hz : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [qSlab.isOpen.mem_nhds hx, bad] with y hy hn
    exact not_not.mp (mt (hf y hy) hn)
  apply he
  rw [TrigonometricField.add_apply, TrigonometricField.smul_apply,
    hz.self_of_nhds, smul_zero, add_zero]
  exact TrigonometricField.pd_germ_zero hx hz v

/-! ## Closed solvability space -/

def house : Submodule 𝓒 PhysQ where
  carrier := {f | Train .wide f ∧ Still f}
  zero_mem' := ⟨Train.zero, .zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.smul c, fun x hx he => by
    rw [TrigonometricField.smul_apply, hf.2 _ hx he, smul_zero]⟩

instance : CompleteSpace house := by
  have hc : IsClosed (house : Set PhysQ) :=
    (Train.closed .wide).inter (TrigonometricField.isClosed_zeroOn {x | Plain (t x)})
  exact hc.completeSpace_coe

def op (r : Reference) := (windMap r false).comp house.subtypeL
def solved (r : Reference) : Submodule 𝓒 PhysQ := (op r).range

variable {f g : PhysQ}

lemma solved_of (ht : Train .wide g) (hh : Still g) (he : r.motion.D g = f) :
    f ∈ solved r :=
  ⟨⟨g, ht, hh⟩, windMap_apply.trans (wind_plain.trans he)⟩

variable (hr : r.Good)
include hr

lemma house_bound (d) :
    ∀ g ∈ house, ‖g‖ ≤ ‖windMap r d g‖ * ‖emissionTimescale‖ := by
  intro g hg
  rw [windMap_apply]
  exact hr.ret_norm hg.2 d

lemma closed :
    IsClosed (solved r : Set PhysQ) := by
  have hi : AntilipschitzWith ⟨‖emissionTimescale‖, norm_nonneg _⟩ (op r) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, mul_comm]
    exact house_bound hr false _ (x - y).2
  exact hi.isClosed_range (op r).uniformContinuous

/-! ## The wake solve

On ordinary atoms first use quiet-stream solve. The discrepancy is a
closed sum of fat atoms.
-/

lemma of_sum
    {p : Label → PhysQ} (h : HasSum p f) (hs : ∀ i, p i ∈ solved r) : f ∈ solved r :=
  (closed hr).mem_of_tendsto h (Eventually.of_forall fun _ =>
    (solved r).sum_mem fun i _ => hs i)

lemma fat {l δ ε H} (hp : Fat.Profile l δ H) (he : Fat.Emits l δ ε H f) (hs : Axis.PastZero H) :
    f ∈ solved r := by
  obtain ⟨_, h⟩ := plays hr
  obtain ⟨_, hf, hh, he⟩ := Axis.Replay.fat h hp he hs
  exact solved_of hf.train hh he

variable {i : Label} {k : TrigonometricField qSlab}

private lemma cross (hf : High f) (hk : Symbol .wide i k) (hs : Recent k) :
    f * deckQ.voice i k ∈ solved r := by
  obtain ⟨p, hp, hz, rfl⟩ := hf
  apply of_sum hr ((deckQ.hasSum_play p).mul_right _)
  intro j
  rw [← deckQ.voice_mul]
  let l := Label.pitch j
  obtain ⟨_, _, a, b⟩ := Fat.fat_tube ((hp.wide j).mul hk) l (fun x hx he => by
    have h := (hs _ hx (right_ne_zero_of_mul he)).2
    have hn : p j x ≠ 0 := left_ne_zero_of_mul he
    have hj : j ≠ 0 := by rintro rfl; exact hn (by rw [hz]; rfl)
    exact ⟨h, Fat.active_of_coeff hp hx h.big hj hn⟩)
  exact fat hr a b (fun _ hx ht => not_not.mp (fun he =>
    (hs _ hx.1 (right_ne_zero_of_mul (Fat.played_note hx he))).1 ht))

private lemma high_pd (hf : High f) (hk : Symbol .wide i k) (hs : Recent k) (v) :
    f * TrigonometricField.pd v (deckQ.voice i k) ∈ solved r := by
  rw [Deck.pd_voice]
  exact cross hr hf ((hk.derivative _).add (hk.smul _)) (recent_derivative hs _ _)

lemma late {p} (hp : CompactSym .wide p) (hs : ∀ i, Recent (p i)) :
    playQ p ∈ solved r := by
  obtain ⟨s, l, h, hu, hv, hw⟩ := quiet hr
  apply of_sum hr (deckQ.hasSum_play p)
  intro i
  obtain ⟨g, hg, hrg, e⟩ := Axis.Replay.voice h (hp i) (hs i)
  let b := deckQ.voice i g
  have ht : Train .wide b := by
    unfold b
    rw [← Deck.play_single]
    exact (CompactSym.single hg).train
  have hb : Still b := by
    intro x hx he
    unfold b
    rw [deckQ.voice_apply _ _ hx]
    exact mul_eq_zero_of_right _ (not_not.mp (fun hn => (hrg _ (deckQ.dom hx) hn).1 he))
  suffices hd : r.motion.D b - l.D b ∈ solved r by
    rw [← e]
    exact sub_sub_cancel (r.motion.D b) (l.D b) ▸ (solved r).sub_mem (solved_of ht hb rfl) hd
  rw [Motion.D_delta]
  exact (solved r).add_mem ((solved r).add_mem (high_pd hr hu hg hrg _)
    (high_pd hr hv hg hrg _)) (high_pd hr hw hg hrg _)

lemma ordinary {k} (hk : CompactSym .wide k)
    (hs : ∀ i, Still (k i)) :
    k.playQ ∈ solved r := by
  obtain ⟨_, _, ht, hh, he, hc, hs⟩ := Launch.launch hr hk hs
  simpa using (solved r).sub_mem (solved_of ht hh he) (late hr hc hs)

lemma atom (hf : f ∈ Train.atoms) : Pad.pkt.playQ * f ∈ solved r := by
  rcases hf with ⟨g, hg, rfl⟩ | ⟨l, δ, ε, H, hp, he⟩
  · rw [← Ride.Kit.playQ_mul]
    apply ordinary hr (Pad.compact.mul hg)
    intro i x hx hs
    rw [Pad.pkt, Pack.single_mul_apply, TrigonometricField.mul_apply, Pad.flat hx hs, zero_mul]
  · have hu : Symbol .wide 0 Pad.mask := by
      simpa [Pad.pkt] using Pad.compact 0
    obtain ⟨_, _, h, e⟩ := hp.mul_voice he hu
    rw [mul_comm, Pad.pkt, Packet.playQ, Deck.play_single]
    exact fat hr h e (fun _ hx ht => not_not.mp (fun hn =>
      Fat.played_note hx (right_ne_zero_of_mul hn) (Pad.flat hx.1 ht)))

lemma all (hf : f ∈ Quiet .wide) :
    ∃ g ∈ Quiet .wide, wind r false g = f := by
  let P := ContinuousLinearMap.mul 𝓒 PhysQ Pad.pkt.playQ
  have hs : Submodule.span 𝓒 Train.atoms ≤ (solved r).comap P.toLinearMap :=
    Submodule.span_le.mpr (fun _ hx => atom hr hx)
  have hc := (closed hr).preimage P.continuous
  have : Pad.pkt.playQ * f ∈ solved r := closure_minimal hs hc hf.1
  rw [Pad.restore hf.2] at this
  obtain ⟨g, hg⟩ := this
  have eq : wind r false g.1 = f := windMap_apply.symm.trans hg
  exact ⟨g, ⟨g.2.1, hr.silent (d := false) g.2.2 (eq.symm ▸ hf.2)⟩, eq⟩

end Dense

lemma earlier {y x : QSite} (hx : z x ∈ front) (hz : z y ≤ z x) : z y ∈ front :=
  fun hg => hx ⟨hg.1.trans_le (norm_mono hg.2.le hz), hg.2.trans_le hz⟩

variable {r : Reference} {f : PhysQ}

lemma plain (hr : r.Good) (w : Width) (hf : f ∈ Quiet w) :
    ∃ g ∈ Quiet w, wind r false g = f := by
  cases w
  · obtain ⟨g, hc, hs, _, he⟩ := Launch.front hr false hf.2 (Fare.of_bound (hf.1.bound_one le_rfl))
    exact ⟨g.playQ, ⟨hc.train, hs⟩, by ext p hp; exact he _ hp trivial⟩
  · exact Dense.all hr hf

/-! ## Inverses -/

public def ret (r : Reference) (d : Bool) (f : PhysQ) : PhysQ :=
  Classical.epsilon fun g => Still g ∧ wind r d g = f

variable (hr : r.Good) (w : Width) {g : PhysQ} {d : Bool}
include hr

lemma inv_eq (hg : Still g) (he : wind r d g = f) : ret r d f = g := by
  have hv : Still (ret r d f) ∧ wind r d (ret r d f) = f :=
    Classical.epsilon_spec (p := fun g => Still g ∧ wind r d g = f) ⟨g, hg, he⟩
  exact hr.unique hv.1 hg (hv.2.trans he.symm)

lemma from_solution (h : ∃ g ∈ Quiet w, wind r d g = f) :
    ret r d f ∈ Quiet w ∧ wind r d (ret r d f) = f := by
  obtain ⟨g, hg, he⟩ := h
  rw [inv_eq hr hg.2.still he]
  exact ⟨hg, he⟩

lemma solves (d) (hf : f ∈ Quiet w) :
    ret r d f ∈ Quiet w ∧ wind r d (ret r d f) = f := by
  apply from_solution hr w
  cases d
  · exact plain hr w hf
  · exact damped hr (fun _ => plain hr w) hf

lemma rig (d) : RigOn (ret r d) (Quiet w) := by
  intro p hp hm
  let D := Dense.house.restrictScalars 𝓡
  obtain ⟨q, hq, e⟩ := Disc.lift_of_detect (f := fun z => ret r d (p z)) D
    (fun z hz =>
      let h := (solves hr w d (hm z hz)).1
      ⟨h.1.wide, h.2.still⟩)
    ((windMap r d).restrictScalars 𝓡)
    (show 0 < ‖emissionTimescale‖ by tfast)
    (Dense.house_bound hr d)
    (hp.congr (fun z hz =>
      (windMap_apply.trans (solves hr w d (hm z hz)).2).symm))
  exact (hq.map D.subtypeL).congr e

lemma fare (d) {u} [Compact.Weight u] {a} (hs : TrigonometricField.Silent f) (hf : Fare w f u a) :
    TrainBound w (ret r d f) u a := by
  obtain ⟨g, hg, hsg, hb, h⟩ := Launch.front hr d hs hf
  obtain ⟨hq, he⟩ := solves hr w d ⟨hf.train, hs⟩
  apply TrainScale.of_mirror hq.1 (p := g) ⟨hg, ?_⟩ _ (fun x hx _ => hb x hx trivial)
  · intro x hx hx'
    apply sub_eq_zero.mp
    rw [← TrigonometricField.sub_apply]
    refine hr.local_zero (d := d) (hsg.sub hq.2).still hx (fun y hy _ hz => ?_)
    have hy' : Train.front w (z y) := by
      cases w
      · trivial
      · exact earlier hx' hz
    rw [wind_sub, he, TrigonometricField.sub_apply, h y hy hy', sub_self]
  · have hn := hr.toll hq.2.still hf.nonneg (d := d)
      (fun y hy => by rw [he]; exact hf.bound y hy)
    exact fun _ _ => (TrigonometricField.norm_apply_le _ _).trans hn

omit hr in
public lemma shuttle (w : Width) (hr : r.Good) (d) : Shuttle r d w (ret r d) where
  rig := rig hr w d
  quiet hf := (solves hr w d hf).1
  right hf := (solves hr w d hf).2
  left hf := inv_eq hr hf.2.still rfl
  fare := fare hr w d
  front hf h := by
    obtain ⟨hq, he⟩ := solves hr w d hf
    intro x hx
    exact hr.local_zero (d := d) hq.2.still hx.1 fun y hy _ hz =>
      by rw [he]; exact h ⟨hy, earlier hx.2 hz⟩
  sub hf hg := by
    obtain ⟨hq, he⟩ := solves hr w d hf
    obtain ⟨hq', he'⟩ := solves hr w d hg
    exact inv_eq hr (hq.2.sub hq'.2).still (by rw [wind_sub, he, he'])

end

/-! ## Perturbation -/

open Ride

variable [Scale]

private def adv (r : Reference) (l : Motion) (g : PhysQ) :=
  Motion.along (l.vel - r.motion.vel) g

private def loss (r : Reference) (s : Bool) (l : Motion) (g : PhysQ) :=
  adv r l g - if s then l.div * g else 0

private def update (r : Reference) (s : Bool)
    (l : Motion) (f g : PhysQ) := ret r false (f - loss r s l g)

variable {l : Motion} {f g k : PhysQ} {r : Reference}
  {u : Compact.Coord → Wt} {a : ℝ} {s : Bool}

private lemma adv_id (r) (l : Motion) (g) : l.D g = wind r false g + adv r l g := by
  rw [adv, ← l.D_delta r.motion, wind_plain, add_sub_cancel]

private lemma op_id : l.op s g = wind r false g + loss r s l g := by
  rw [Motion.op, adv_id r, add_sub_assoc, loss]

private lemma loss_eq : loss r s l g = l.op s g - r.motion.D g := by
  rw [op_id (r := r), wind_plain, add_sub_cancel_left]

private lemma loss_sub :
    loss r s l (g - k) = loss r s l g - loss r s l k := by
  have e := l.op_add s (g - k) k
  rw [sub_add_cancel] at e
  rw [loss_eq, loss_eq, loss_eq, e, Motion.D_sub]
  abel

private lemma loss_zero : loss r s l 0 = 0 := by simp [loss, adv, Motion.along]

private lemma loss_front (h : Agrees g 0) : Agrees (loss r s l g) 0 := by
  suffices Agrees (loss r s l g) (loss r s l 0) by simpa [loss_zero]
  open Agrees in
  refine (((mul (refl _) (h.pd _)).add (mul (refl _) (h.pd _))).add
    (mul (refl _) (h.pd _))).sub ?_
  split
  · exact (Agrees.refl _).mul h
  · exact Agrees.refl _

private lemma op_star (h : star l = l) : l.op s (star g) = star (l.op s g) := by
  have hu : star l.u = l.u := congrArg Motion.u h
  have hv : star l.v = l.v := congrArg Motion.v h
  have hw : star l.w = l.w := congrArg Motion.w h
  unfold Motion.op Motion.div Motion.D
  split <;> simp [Motion.da, Motion.dq, TrigonometricField.dt,
    TrigonometricField.dz, ← TrigonometricField.pd_star, star_mul', hu, hv, hw]

private lemma rig_loss (r s) :
    RigOn (fun p : Motion × PhysQ => loss r s p.1 p.2) univ := by
  simp only [loss_eq]
  intro p hp _
  exact (Motion.disc_op s hp.fst hp.snd).sub (Motion.disc_D (.const _) hp.snd)

variable [Challenge] {w : World}

private lemma divergence (hr : r.Good) (hl : Carried w.width r l) :
    SmallFare w.width l.div := by
  have du := FarLaw.dz w (hl.u hr)
  have da := (hl.v hr).da
  have dq := (hl.w hr).dq
  have e : l.div = r.motion.div + (TrigonometricField.dz (l.u - r.motion.u) +
      PhysQ.da (l.v - r.motion.v) + PhysQ.dq (l.w - r.motion.w)) := by
    simp only [Motion.div, Motion.da, Motion.dq, PhysQ.da, PhysQ.dq, map_sub]
    abel
  rw [e]
  exact (hr.divergence w.width).add_same
    ((Fare.of_bound ((du.add_same da).add_same dq)).up (by tfast))

section

variable (hr : r.Good) (h : Carried w.width r l)
include hr h

private lemma adv_quiet (hg : g ∈ Quiet w.width) : adv r l g ∈ Quiet w.width :=
  Quiet.add (Quiet.add (Quiet.mul (h.u hr).train (Quiet.pd hg _))
    (Quiet.mul (h.v hr).train (Quiet.pd hg _))) (Quiet.mul (h.w hr).train (Quiet.pd hg _))

private lemma quiet (hg : g ∈ Quiet w.width) : loss r s l g ∈ Quiet w.width := by
  apply Quiet.sub (adv_quiet hr h hg)
  split
  · exact Quiet.mul (divergence hr h).train hg
  · exact Quiet.zero

variable [Compact.Weight u]

private lemma adv_small (hg : TrainBound w.width g u a) :
    Fare w.width (adv r l g) u (cutback * a) := by
  have z := FarLaw.advection w ((h.u hr).reweight u) hg
  have p := ((h.v hr).reweight u).mul hg.da
  have q := ((h.w hr).reweight u).mul hg.dq
  apply (Fare.of_bound ((z.add_same p).add_same q)).up
  rw [← mul_assoc output, mul_right_comm _ a]
  exact mul_le_mul_of_nonneg_right (by tfast) hg.nonneg

private lemma small (hg : TrainBound w.width g u a) :
    Fare w.width (loss r s l g) u (cutback * a) := by
  apply (adv_small hr h hg).sub_same
  split
  · exact (Fare.reweight (divergence hr h) u).mul_bound hg
  · exact Fare.zero.up (mul_nonneg (by tfast) hg.nonneg)

private lemma source (hf : f ∈ Quiet w.width) (hg : g ∈ Quiet w.width) :
    f - loss r s l g ∈ Quiet w.width :=
  Quiet.sub hf (quiet hr h hg)

private lemma picard (hf : f ∈ Quiet w.width) :
    Picard (Quiet w.width) (update r s l f) := by
  have sh := shuttle w.width hr false
  refine Picard.contracting (Quiet.closed _) Quiet.zero
    (fun _ hg => sh.quiet (source hr h hf hg))
    (show cutback < 1 by tfast) ?_
  intro x hx y hy
  rw [norm_sub_rev x, update, update, ← sh.sub (source hr h hf hx) (source hr h hf hy),
    sub_sub_sub_cancel_left, ← loss_sub]
  have hd := Quiet.sub hy hx
  exact (sh.fare (quiet hr h hd).2 (small hr h (hd.1.bound_one le_rfl))).norm

private lemma equation (hf : f ∈ Quiet w.width) :
    l.op s (solution (update r s l f)) = f := by
  let g := solution (update r s l f)
  let p := picard (s := s) hr h hf
  have e : ret r false (f - loss r s l g) = g := p.eq
  have v := (shuttle w.width hr false).right (source (s := s) hr h hf (show g ∈ _ from p.mem))
  rw [e] at v
  rw [op_id (r := r), v, sub_add_cancel]

private lemma unique (hf : f ∈ Quiet w.width) (hg : g ∈ Quiet w.width) (he : l.op s g = f) :
    g = solution (update r s l f) := by
  apply (picard hr h hf).uniq hg
  rw [update, ← he, op_id (r := r), add_sub_cancel_right, (shuttle w.width hr false).left hg]

private lemma bound (hf : f ∈ Quiet w.width) (hb : TrainBound w.width f u a) :
    TrainBound w.width (solution (update r s l f)) u (‖emissionTimescale‖ * a) := by
  rw [mul_comm]
  have b := Fare.of_bound hb
  refine (picard hr h hf).invariant (TrainBound.closed ..) (TrainBound.zero.mono b.nonneg) ?_
  intro g hg bg
  apply (shuttle w.width hr false).fare (source hr h hf hg).2
  exact b.sub_same ((small hr h bg).up (mul_le_of_le_one_left b.nonneg (by tfast)))

private lemma front (hf : f ∈ Quiet w.width) (hb : Agrees f 0) :
    Agrees (solution (update r s l f)) 0 := by
  refine (picard hr h hf).invariant (Agrees.closed_right 0) (Agrees.refl _) ?_
  intro g hg bg
  apply (shuttle w.width hr false).front (source hr h hf hg)
  simpa only [sub_zero] using hb.sub (loss_front (r := r) (s := s) (l := l) bg)

private lemma null (hf : f ∈ Quiet w.width) (he : l.D f = 0) : f = 0 := by
  have e : l.op false f = 0 := by simp [Motion.op, he]
  have z : l.op false 0 = 0 := by simp [Motion.op, Motion.D]
  exact (unique hr h Quiet.zero hf e).trans (unique hr h Quiet.zero Quiet.zero z).symm

private lemma mass (hf : f ∈ Quiet w.width) (he : l.D f + l.div * f = 0) : f = 0 := by
  rw [adv_id r, add_assoc, add_eq_zero_iff_eq_neg] at he
  have b := hf.1.bound_one le_rfl
  have fw : Fare w.width (wind r false f) 1 (cutback * ‖f‖) := by
    rw [he]
    exact TrainScale.neg ((adv_small hr h b).add_same
      ((Fare.reweight (divergence hr h) 1).mul_bound b))
  have hb := ((shuttle w.width hr false).fare (hr.quiet _ hf).2 fw).norm
  rw [(shuttle w.width hr false).left hf] at hb
  by_contra hn
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (show cutback < 1 by tfast)).not_ge hb

end

private lemma solution_rig (hr : r.Good) :
    RigOn (fun p : Motion × PhysQ => solution (update r s p.1 p.2))
      ({l | Carried w.width r l} ×ˢ Quiet w.width) := by
  let S := {l | Carried w.width r l} ×ˢ Quiet w.width
  have hid := RigOn.id (s := S)
  refine Picard.rig (fun p : Motion × PhysQ => update r s p.1 p.2)
    (S := Quiet w.width) (fun _ hp => picard hr hp.1 hp.2) ?_
  intro g ih maps
  have hi := (rig_loss r s).comp (hid.fst.prodMk ih) (fun _ _ => trivial)
  have hm := hid.snd.sub hi
  have hr' := (shuttle w.width hr false).rig.comp hm
  exact hr' (fun _ hp => source hr hp.1 hp.2 (maps hp))

private theorem transport : TransportLaw where
  retarded w _ hr s := by
    refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, solution_rig (s := s) hr⟩
    · exact fun hl => equation hr hl
    · exact fun hl hf => (picard hr hl hf).mem
    · exact fun hl hf => (bound hr hl hf (hf.1.bound_one le_rfl)).norm
    · exact fun hl hf hb => bound hr hl ⟨hb.train, hf⟩ hb
    · intro l f hl hf sl sf
      apply unique hr hl hf (Quiet.star (picard hr hl hf).mem)
      rw [op_star sl, equation hr hl hf, sf]
    · exact fun hl => front hr hl
  divergence _ _ hr _ hl p hp := (divergence hr hl).bound p hp
  unique _ _ hr _ _ hl := null hr hl
  mass _ _ hr _ _ hl := mass hr hl

end HarmonicTransfer.Wake
end

public section
namespace HarmonicTransfer.Wake

theorem transportStep :
    WStep (Challenge) (: TransportLaw) := by
  filter_upwards
  intros
  exact transport

end HarmonicTransfer.Wake

end

end OAI.MathematicalPhysics.NavierStokes
