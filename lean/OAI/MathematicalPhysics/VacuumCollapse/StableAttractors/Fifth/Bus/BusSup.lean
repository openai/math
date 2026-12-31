module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusConsole
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusSensorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantPrograms
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantSupplyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCodeSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthRefineBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Feedback bus accuracy

Carry head inputs through actual streams. Combine with nominal
calibration. Then supply the inputs (including the detector smoother),
and get the sup-size law for clean LF (band 4q). Extend it to
quiet LF on the whole band by Lipschitz.

This stronger sup-size law, uniform on memory inputs with *only*
a sup cost and baseline cap, simplifies the high-band comparison.
Extrapolate in the high part of the memory while leaving LF fixed.
The high part of the reply is small by the sup comparison throughout,
very small at the low-memory end (use LF cutoff and fine caps there).
Thus get the required score on return error. Also give the residue
estimate by band refinement, cutting off both memory and LF.

`realization` here assumes `FineKit`, i.e. sharper frequency control
on lower-band inputs, but no high-accuracy response comparison.
(The frequent local `Ladder` is for the `price` plugin.)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price

open Ep (K q s b beatShift resetCount derating)

variable [Epoch]

/-- Receipt shift from beginning to end of a reset stream. -/
def delay [Cur] : ℤ := 4 * (resetCount : ℤ) * beatShift

/-- Receipt shift to reset entry from source event (0 on memory). -/
def preLag [Cur] : In → ℤ
  | .inl _ => 0
  | .inr _ => 4 * beatShift

theorem lag_eq [Cur] (i : In) : inputLag i = preLag i + delay := by
  cases i
  · simp [inputLag, Stream.level, Stream.first, Stream.start, last, preLag, delay]
  · have e : 4 + 4*resetCount - 1 = 3 + 4*resetCount := by omega
    simp only [inputLag, Stream.level, Stream.first, Stream.start, last, preLag, delay, e]
    push_cast
    ring

theorem outputLag_eq [Cur] : outputLag = beatShift + delay + restoreTicks := by
  rw [outputLag, add_mul, one_mul]
  rfl

local notation "top" => (0.051 - Ep.a)

/-! ## Tracking through the bus -/

namespace Test

variable [Ladder] [Bench] {R : ℋ Reply} {r : ℋ Run}
variable {S : ℋ Stream} {n : ℕ} {e d : ℝ} {v : ℋ Profile}

/-- One step of a stream; second conclusion usable when input small. -/
theorem step (h : Test R r) (hs : Ev (S ∈ streams))
    (hn : Ev (n ∈ S.steps)) (i : ℋ ℤ) (hv : K.Rapid top d v)
    (he : e ≤ 150*q*s)
    (hi : K.Pays e (r.take (S.slot n) i 1 - v)) :
    Sends (e-10^9) (r.take (S.slot (n+1)) (i+beatShift))
      ((S.reset.beat n).single r.lf i (S.reset.pay n) v) ∧
    (e ≤ d+b → Sends (e-10^9) (r.take (S.slot (n+1)) (i+beatShift))
      ((S.reset.beat n).single 0 0 (S.reset.pay n) v)) := by
  have hm := Calc.row_one hs hn
  have out := (h.single hm (.all (Calc.one_output ..)) i).mono
    (show e-10^9 ≤ _ from by price)
  have inp : K.Pays e (r.take (((Calc.one S n).beat []).input 2) i 1 - v) :=
    hi.congr (by evt []; rw [Calc.one_input])
  obtain ⟨_, rfl⟩ := pred_step hn
  exact ⟨out.weaken (h.compare hm i hv he inp),
    fun he' => out.weaken (h.nominal hm i hv he he' inp)⟩

/-- Run a reset, tracking at small cost loss. -/
theorem exit (h : Test R r) (hs : Ev (S ∈ streams))
    (i : ℋ ℤ) (hv : K.Rapid top d v)
    (he : e ≤ 150*q*s) (hg : e ≤ (d-500) + b)
    (hi : K.Pays e (r.take (S.slot 4) i 1 - v)) :
    Sends (e-0.01*b) (r.take (S.slot last) (i+delay)) (S.reset.send v) := by
  have aux (n : ℕ) (hn : n ≤ 4*resetCount) :
      K.Pays (e-(n:ℝ)*10^9) (r.take (S.slot (4+n)) (i+n*beatShift) 1 - S.reset.via v (4+n)) ∧
      (n ≠ 0 → Sends (e-(n:ℝ)*10^9) (r.take (S.slot (4+n)) (i+n*beatShift))
        (S.reset.via v (4+n))) := by
    induction n with
    | zero =>
      refine ⟨?_, fun h => (h rfl).elim⟩
      simpa [Reset.via] using hi
    | succ n ih =>
      have hj : 4+n < last := by unfold last; omega
      have hn' : Ev (4+n ∈ S.steps) :=
        .all (Finset.mem_Ico.mpr ⟨S.start_le.trans (by omega), hj⟩)
      have le : e-(n:ℝ)*10^9 ≤ e := sub_le_self _ (by positivity)
      have p := (h.step hs hn' _ ((stream_law hs).rough hv _ hj.le)
        (le.trans he) (ih (by omega)).1).2 (le.trans hg)
      have eq [Cur] : S.reset.via v (4+n.succ) =
          (S.reset.beat (4+n)).single 0 0 (S.reset.pay (4+n)) (S.reset.via v (4+n)) := by
        rw [Nat.add_succ, Reset.via, ite_eq_right (by omega)]
      have p := p.congr (.all rfl) (.all eq.symm)
      simp only [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sub_sub]
      exact ⟨p.one, fun _ => p⟩
  have pos : 0 < resetCount := Epoch.num_pos _
  have hp := (aux _ le_rfl).2 (by positivity)
  push_cast at hp
  apply hp.mono
  change e-0.01*b ≤ e-4*(Epoch.big 5000000)*10^9
  price

end Test

/-- Size cost at reset inputs (in circuit units). -/
@[price_unfold] def base : ℝ := disk + derating - 1000

/-- Head inputs for comparison to nominal, already agreeing through
cost base + .5 b (fundamental). -/
structure Loaded (R : ℋ Reply) (r : ℋ Run) (v : ℋ StreamInput) : Prop extends Test R r where
  rapid (i : ℋ ℤ) (p : ℋ In) : K.Rapid top base (v i p)
  entry (i : ℋ ℤ) (p : ℋ In) :
    K.Pays (base+0.5*b)
      (r.take ((Stream.head p).slot 4) (i+preLag p) 1 - v i p)

namespace Loaded

variable [Ladder] [Bench] {R : ℋ Reply} {r : ℋ Run} {v : ℋ StreamInput}

theorem head (h : Loaded R r v) (p : ℋ In) (i : ℋ ℤ) :
    Sends (base+0.48*b) (r.take ((Stream.head p).slot last) (i+inputLag p))
      ((Stream.head p).reset.send (v i p)) := by
  simp only [lag_eq, ← add_assoc]
  exact (h.exit (.all (stream_head _)) _ (h.rapid _ _) (by price) (by price)
    (h.entry i p)).mono (by price)

variable {p : ℋ Route}

/-- Signal presented on a collector input. -/
def limb [Cur] (v : StreamInput) (p : Route) (i : ℤ) : Profile :=
  (Cable.branch p).nominal (p.fan ((Stream.head p.src).reset.send (v i p.src)))

theorem branch (h : Loaded R r v) (hp : Route.Live p) (i : ℋ ℤ) :
    Tight p.drain 0 (base-500) (limb v p i) ∧
    Sends (base+0.45*b) (r.take p.drain (i+p.lag-outputLag)) (limb v p i) := by
  have hv := (head_law p.src).sends (h.rapid i p.src)
  have hf := hp.fan_passage.tight hv
  have hk := hp.mono mem_branch.mpr
  refine ⟨(Cable.passage hk).tight hf, ?_⟩
  have row := hp.fanRow
  have out := (h.single row (hp.mem_fromIn.mono Calc.fan_output) (i+inputLag p.src)).mono
    (show base+0.48*b-10^9 ≤ _ from by price)
  have v₁ := out.weaken (h.nominal row _ hv.toTop
    (show base+0.48*b ≤ _ from by price) (by price)
    ((h.head p.src i).one.congr (by evt []; rw [Calc.fan_input])))
  have v₂ := h.through hk _ hf.toTop (by price) (by price) v₁
  have te [Cur] : i + inputLag p.src + beatShift + (Cable.branch p).ticks =
      i + p.lag - outputLag := by rw [Cable.ticks, Route.ticks]; abel
  simp only [te] at v₂
  exact tr_via ((branch_join h.toEnabled hp _).vanish.pays _) (v₂.mono (by price))

/-- The calibrated multiplier at the collector acts on this leg. -/
theorem leg (h : Loaded R r v) (hp : Route.Live p) (j : ℋ ℤ) :
    K.Pays (base+0.44*b)
      ((Calc.collect p.dst).sel R r (j-outputLag) p.key - p.leg R j (v (j-p.lag) p.src)) := by
  obtain ⟨n, hn⟩ := Ev.exists_const p.signal
  have hne : n ≠ 1 := Ev.const_iff.mp (hn.mono fun hn => by
    rw [← hn]; unfold Route.signal; split <;> decide)
  have row := hp.collectRow hn
  obtain ⟨tight, w⟩ := h.branch hp (j-p.lag)
  simp only [sub_add_cancel] at w
  have step := h.nominal row (j-outputLag) tight.toTop
    (show base+0.45*b ≤ _ from by price) (by price) (w.one.congr (by
      evt [hn]
      rw [← hn, Calc.collect_input]))
  refine via (step.mono (by price)) ?_
  have g : Beat.Good p.sumBeat (some n) true := row.beat (.all rfl)
  have hit := (Beat.Operations.run g (Beat.Operations.unit g)).calibrate hne
    (hp.coeff_bd h.valid j).modt (row.allowed h.valid (j-outputLag))
    (fun k hk => by simpa using Calc.pay_collect hp hn R (j-outputLag) k hk)
    tight.toTop
  apply (hit.vanish.pays _).congr
  evt [hn]
  rw [← hn]; rfl

variable {o : ℋ Out}

theorem collect (h : Loaded R r v) (ho : Ev (o ∈ targets)) (j : ℋ ℤ) :
    Sends (base+0.44*b)
      (r.take ((Stream.tail o).slot 4) (j-outputLag+beatShift)) (pool R v j o) := by
  have hs : Sends (150*q*s) (r.take ((Stream.tail o).slot 4) (j-outputLag+beatShift))
      (∑ p ∈ toOut o, (Calc.collect o).sel R r (j-outputLag) p.key) := by
    have h := h.sends (ho.mono mem_collect.mpr) (ho.mono Calc.collect_link) (j-outputLag)
    simpa only [Calc.collect_send, Calc.collect_rows,
      Finset.sum_image Route.key_injective.injOn] using h
  apply (hs.mono (by price)).weaken
  simp only [pool, ← Finset.sum_sub_distrib]
  apply Scale.Pays.hsum_zero (pool_small o)
  intro p hp
  exact (h.leg (hp.mono fun hp => (mem_to.mp hp).1) j).congr
    (hp.mono fun hp => by rw [(mem_to.mp hp).2])

/-- Actual output versus nominal, after the whole tail. -/
theorem sink_sends (h : Loaded R r v) (ho : Ev (o ∈ targets)) (j : ℋ ℤ) :
    Sends (base+0.4*b) (r.give (sink o) j) (product R v j o) := by
  have hv := pool_tight h.valid h.rapid j o
  have hi := h.exit (ho.mono stream_tail.mpr) _ hv.toTop
    (by price) (by price) (h.collect ho j).one
  have hu := h.through (ho.mono mem_restore.mpr) _ ((tail_law ho).tight hv).toTop
    (by price) (by price) hi
  have e [Cur] : j-outputLag+beatShift+delay+(Cable.restore o).ticks = j := by
    rw [outputLag_eq, Cable.ticks]
    abel
  simp only [e] at hu
  exact hu.mono (by price)

/-- Physical realization on decoded sources. -/
theorem feedback (h : Loaded R r v)
    {f : ℋ (ℤ → In → ℂ)} (hf : ∀ (j : ℋ ℤ) (i : ℋ In),
      K.Bd (-(base+1000000000)) ((Stream.head i).reset.read (v j i) - denominator i * f j i))
    (ho : Ev (o ∈ targets)) (j : ℋ ℤ) :
    Sends (base+8*10^8) (r.give (sink o) j) (R f j o • Ep.busTpl o) := by
  apply ((h.sink_sends ho j).mono (by price)).weaken
  have t := calibration h.valid h.rapid hf j ho
  exact t.rapid.pays.mono (by price)

end Loaded

/-! ## Detector smoother -/

namespace Smooth

open Ep (detReset detSource)

/-- Intermediate stages. Index 0 after the detector beat. -/
def profile [Cur] (p : Probe) (j : Bool) (f : LF) (i : ℤ) : ℕ → Profile
  | 0 => ((detReset p j).beat 0).detect f i (Ep.detPay p)
  | n+1 =>
    ((detReset p j).beat (n+1)).single f (i+↑(n+1 : ℕ)*beatShift) ((detReset p j).pay (n+1))
      (profile p j f i n)

theorem source [Cur] (p : Probe) (j : Bool) (f : LF) (i : ℤ) :
    detSource f i p j = profile p j f i 3 := by
  rw [profile, profile, profile, profile]
  rfl

variable [Bench]
variable (p : ℋ Probe) (j : ℋ Bool)

theorem law {n : ℕ} (hn : n+1 ≤ 3) :
    Beat.RunLaw ((detReset p j).beat (n+1)) 2 ((detReset p j).pay (n+1)) :=
  Beat.Operations.run
    ((Ep.DetectorRecords.valid p j).first.good _ (by omega))
    ((Ep.DetectorOK.law p j).pay _ (by omega))

theorem rapid {f : ℋ LF} (hf : Ep.LFGood (4*q) 1.008 f) (i : ℋ ℤ) {n : ℕ} (hn : n ≤ 3) :
    K.Rapid top (-((n:ℝ)+1)*10^9) (profile p j f i n) := by
  induction n with
  | zero =>
    simpa only [profile, Nat.cast_zero, zero_add, neg_mul, one_mul] using
      Beat.Operations.detect (Ep.DetectorRecords.valid p j).detector
        (Ep.DetectorOK.law p j).payload hf i
  | succ n ih =>
    simp only [profile]
    exact ((law p j hn).rough hf _ (ih (by omega))).mono le_rfl (by push_cast; linarith)

theorem plots {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom .arc t → Ep.LFGood (4*q) 1.008 (f t))
    (hp : Ep.lfView.Plot .arc f) (i : ℋ ℤ) {n : ℕ} (hn : n ≤ 3) :
    K.Plots .arc (fun t => profile p j (f t) i n) := by
  induction n with
  | zero =>
    simp only [profile]
    exact Beat.Operations.detectPlots (Ep.DetectorRecords.valid p j).detector
      (Ep.DetectorOK.law p j).payload hf hp i
  | succ n ih =>
    simp only [profile]
    have h : n ≤ 3 := by omega
    exact (law p j hn).plots hf hp _ (fun t ht => rapid p j (hf t ht) i h) (ih h)

theorem actual [Ladder] {R : ℋ Reply} {r : ℋ Run} (h : Test R r) (i : ℋ ℤ)
    {n : ℕ} (hn : n ≤ 3) :
    Sends (150*q*s-(n:ℝ)*10^9)
      (r.take ((Stream.head (.inr (p, j))).slot (n+1)) (i+↑(n+1 : ℕ)*beatShift))
      (profile p j r.lf i n) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero, one_mul, profile]
    have hr := Calc.row_detect p j
    exact (h.single hr (.all (Calc.detect_output p j)) i).weaken
      ((h.detect hr i).vanish.pays _)
  | succ n ih =>
    have hn' : n ≤ 3 := by omega
    have hv := (h.step (.all (stream_head _))
      (.all (Finset.mem_Ico.mpr ⟨show 1 ≤ n+1 by omega, by unfold last; omega⟩)) _
      (rapid p j h.low.small i hn') (sub_le_self _ (by positivity)) (ih hn').one).1
    simp only [profile]
    push_cast at hv ⊢
    simp only [add_mul, one_mul, ← add_assoc, ← sub_sub] at hv ⊢
    exact hv

end Smooth

theorem Test.source_entry [Ladder] [Bench] {R : ℋ Reply} {r : ℋ Run} (h : Test R r) (i : ℋ ℤ)
    (p : ℋ Probe) (j : ℋ Bool) :
    K.Pays (base+0.5*b)
      (r.take ((Stream.head (.inr (p, j))).slot 4) (i+preLag (.inr (p, j))) 1 -
        Ep.detSource r.lf i p j) := by
  have h := (Smooth.actual p j h i (n := 3) le_rfl).one
  simp only [Smooth.source]
  exact h.mono (by price)

/-! ## Quiet sensors

Small LF input here with an especially small *high part*. The low
part is deaf. Hence first-order response on the high part has the
precision of the tiny test in isolation. To compare at the detector
head, we use two successive stretches, in the high and low directions.
-/

@[price_unfold] def highCost : ℝ := disk + derating - 100

open Ep (Machine Samples)

omit [Epoch] in
private theorem viaC {x y z : ℋ ℂ} {c : ℝ} (h : K.Bd c (x-y)) (k : K.Bd c (y-z)) :
    K.Bd c (x-z) :=
  (h.add k).congr (.all (sub_add_sub_cancel ..))

/-- Low-cap test and target detector samples. We can supply target
samples in place of actual readings to avoid a later Lipschitz step
when cutting higher-cap LF to cap 4q. -/
structure Clean (f : ℋ LF) (Y : ℋ Samples) : Prop where
  mild : Mild f
  split : ∃ (g : ℋ LF) (y : ℝ), y < Ep.qbar ∧ Ep.LFGood y disk g ∧
    Ep.LFGood (4*q) highCost (f-g) ∧ Ev (∀ x, (f x).2 = (g x).2)
  sample (i : ℋ ℤ) (p : ℋ Probe) (j : ℋ Bool) :
    K.Bd (-(disk+b)) (Y i p j - Machine.readings f i p j)

namespace Clean

variable [Bench]
variable (p : ℋ Probe) (j : ℋ Bool) (i : ℋ ℤ)

local notation "small" => (Ep.LFGood (4*q) 1.008)
open Ep (detSource)

theorem rapid {f : ℋ LF} (hf : small f) :
    K.Rapid top (-(4*10^9)) (detSource f i p j) := by
  simp only [Smooth.source]
  exact (Smooth.rapid p j hf i le_rfl).mono le_rfl (by norm_num)

private theorem compare {f g : ℋ LF} (hf : small f) {x e d c : ℝ}
    (hg : Ep.LFGood x e g) (hx : x ≤ 4*q) (hd : 0 ≤ d) (he : 1.008 ≤ e-d)
    (hb : ∀ l : ℋ LF, Ep.LFGood x 1.008 l → small (f+l) →
      K.Pays c (detSource (f+l) i p j)) :
    K.Pays (c+d) (detSource (f+g) i p j - detSource f i p j) := by
  let F : ℋ (ℝ → LF) := fun t => f + stretch d t • g
  have ls (t : ℋ ℝ) (ht : K.PlotDom .arc t) : Ep.LFGood x 1.008 (stretch d t • g) :=
    (stretch_lf hg d ht).mono le_rfl le_rfl (neg_le_neg he)
  have hs (t : ℋ ℝ) (ht : K.PlotDom .arc t) : small (F t) :=
    hf.add ((ls t ht).mono le_rfl hx le_rfl)
  have hp : Ep.lfView.Plot .arc F :=
    fun y hy => (Scale.Plot.const ⟨_, hf.bd.of_val y hy⟩).add (stretch_lf_plot hg d y hy)
  have plot : K.Plots .arc (fun t => detSource (F t) i p j) := by
    simp only [Smooth.source]
    exact Smooth.plots p j hs hp i le_rfl
  have h := close_pays plot hd (fun t ht => hb _ (ls t ht) (hs t ht))
  simpa only [F, stretch_hit, one_smul, stretch_zero, zero_smul, add_zero] using h

private theorem isolate [Ladder] {g h : ℋ LF} {y : ℝ} (hy : y < Ep.qbar)
    (hg : Ep.LFGood y disk g) (hh : Ep.LFGood (4*q) highCost h) :
    K.Pays (base+b) (detSource (h+g) i p j - detSource h i p j) := by
  have hh' : small h := hh.mono le_rfl le_rfl (by price)
  have hy' : y ≤ 4*q := by price
  -- Stretch in low part. Need uniform bound on response.
  apply (compare p j i hh' hg hy' (d := disk-2) (c := highCost-5*10^9)
    (by price) (by price) _).mono (by price)
  intro l hl _
  -- Within this stretch, stretch further in high part.
  have hc := compare p j i (hl.mono le_rfl hy' le_rfl) hh le_rfl
    (d := highCost-2) (by price) (by price)
    (fun _ _ hx => (rapid p j i hx).pays)
  have ha := (Ep.DetectorOK.law p j).activation hy hl i
  apply ((hc.add (ha.pays _)).mono (by price)).congr
  evt []
  rw [sub_add_cancel, add_comm l h]

variable [Ep.BeamOK] [Ep.Sensor]
open Ep (detRatio)

/-- Thus can supply detector head input for calibration. -/
theorem readback {f : ℋ LF} {Y : ℋ Samples} (hf : Clean f Y) :
    K.Rapid top base (detSource f i p j) ∧
    K.Bd (-(base+1000000000))
      ((Ep.detReset p j).read (detSource f i p j) -
        detRatio p j * (K.val ^ (-derating) • Y i p j)) := by
  have : Ladder := inferInstance
  obtain ⟨g, y, hy, hg, hh, he⟩ := hf.split
  have hi := isolate p j i hy hg hh
  simp only [sub_add_cancel] at hi
  have law := Ep.DetectorOK.law p j
  obtain ⟨vh, eh⟩ := law.tiny (by price) hh
    (he.mono fun e x => sub_eq_zero.mpr (e x)) i
  have vf : K.Rapid top base (detSource f i p j) :=
    (rapid p j i hf.mild.small).renew (((hi.mono (by price)).add
      (vh.pays.mono (by price))).congr (.all (sub_add_cancel ..)))
  refine ⟨vf, ?_⟩
  have er := (head_law (.inr (p, j))).read_lip vf vh hi
  refine viaC (er.mono (by price)) (viaC (eh.mono (by price)) ?_)
  -- Remains to compare samples: target, actual, high only.
  have sub := Ep.detView_sub i p
  have s := Ep.Sensor.law i p j
  have es : K.Negl (Machine.readings f i p j - Machine.readings (f-g) i p j) := by
    have gcap := (hg.fst.restrict sub).cap
    have ea := s.add ((hh.fst.restrict sub).cap.mono (by price)) (gcap.mono (by price))
    apply (ea.add (s.deaf hy gcap)).congr
    evt []
    have e : (fun x => ((f-g) x).1) + (fun x => (g x).1) = (fun x => (f x).1) := by
      funext x
      exact sub_add_cancel ..
    rw [e, ← sub_sub, sub_add_cancel]
    rfl
  have e := viaC (hf.sample i p j) (es _)
  have e' := (K.pow_mag (-derating)).bd.smul (law.ratio.bd.mul e)
  apply (e'.neg.mono (by price)).congr
  evt []
  rw [mul_sub, smul_sub, neg_sub, mul_smul_comm]
  rfl

end Clean

/-! ## Sup law on clean inputs -/

open Ep (PlantOK Cuts plantRun)

/-- Ingredients after tuning. -/
class SupKit : Prop where
  bench : Bench
  beam : Ep.BeamOK
  sensor : Ep.Sensor
  supply : Ep.SupplyKit
  code : Ep.BusCode
  ext : Ep.ExtLFKit
  reg (x : ℝ) : Ep.lfView.Reg x

attribute [instance] SupKit.bench SupKit.beam SupKit.sensor SupKit.supply SupKit.code SupKit.ext

/-- Program stored within a larger certificate. -/
structure Directed (R : ℋ Reply) (W : ℋ Witness) : Prop where
  valid : Valid R
  reserved : Ep.Reserved R
  cert : Cert Ep.layout W
  stores : Stores W Ep.busLayout (program R)

theorem sink_eq (o : Out) : sink o = Ep.jack o := by cases o <;> rfl

theorem used_iff [Cur] (o : Out) : Ep.used o ↔ o ∈ targets := by
  cases o <;> simp [Ep.used, targets]

namespace Directed

variable [SupKit] {R : ℋ Reply} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts}

theorem enabled (h : Directed R W) {x : ℝ} (hp : PlantOK x W f d) :
    Enabled R (plantRun W f d) :=
  ⟨h.valid, (Ep.SupplyKit.stats hp).supply.sub hardware_installed
    (h.stores.sub (.all layout_eq.ge))⟩

theorem plant_ok (h : Directed R W) (hf : Ep.LFGood 0.051 (0.01*b) f)
    (hd : Cuts.OK 0.051 disk d) :
    PlantOK 0.051 W f d := by
  have : Ladder := inferInstance
  exact ⟨h.cert, ⟨by price, le_rfl⟩, hf, fun o i => (hd o i).mono le_rfl (by price)⟩

open Ep (FIndex busRead controlIn)

/-- Sources fed to calibration. -/
def feed [Cur] (f : LF) (d : Cuts) : StreamInput :=
  fun i => fun
    | .inl j => K.val ^ (-derating) • d (.inl j) i 1
    | .inr (p, j) => Ep.detSource f i p j

private theorem mem_decode (j : ℋ FIndex) {t : ℋ HTrace} (ht : TraceOK 0.051 disk t) :
    K.Negl ((Stream.head (.inl j)).reset.read (K.val ^ (-derating) • t 1) -
      denominator (.inl j) * (K.val ^ (-derating) • busRead j t)) := by
  have a : K.Modt (fun [Cur] => ((K.val ^ (-derating) : ℝ) : ℂ)) :=
    ⟨_, (K.pow_mag (-derating)).bd.mono_left (.all (Complex.norm_real _).le)⟩
  apply ((head_law (.inl j)).read_smul (ht.safe.rapid 1) a).congr
  evt [(mem_mag j).lo.ne_zero] with hn
  rw [read_eq, denominator, mul_smul_comm, mul_div_cancel₀ _ hn]
  simp only [Complex.coe_smul, Complex.real_smul]

variable {Y : ℋ Samples}

theorem test (h : Directed R W) (hf : Clean f Y) (hd : Cuts.OK 0.051 disk d) :
    Test R (plantRun W f d) := by
  have : Ladder := inferInstance
  exact ⟨h.enabled (h.plant_ok (hf.mild.mono le_rfl (by price) (by price)) hd), hf.mild⟩

private theorem feed_ok (h : Directed R W) (hf : Clean f Y) (hd : Cuts.OK 0.051 disk d)
    (i : ℋ ℤ) (p : ℋ In) :
    K.Rapid top base (feed f d i p) ∧
    K.Pays (base+0.5*b)
      ((plantRun W f d).take ((Stream.head p).slot 4) (i+preLag p) 1 - feed f d i p) ∧
    K.Bd (-(base+1000000000))
      ((Stream.head p).reset.read (feed f d i p) -
        denominator p * (K.val ^ (-derating) • controlIn d Y i p)) := by
  have : Ladder := inferInstance
  obtain ⟨p', e⟩ := Ev.exists_const p
  match p' with
  | .inr (Q, j) =>
    obtain ⟨hr, hb⟩ := Clean.readback Q j i hf
    refine ⟨hr.congr ?_, ((h.test hf hd).source_entry i Q j).congr ?_, hb.congr ?_⟩ <;>
      evt [e] <;> rw [e] <;> rfl
  | .inl j =>
    have hr := ((hd (.inl j) i).safe.rapid 1).smul (K.pow_mag (-derating)).bd
    have ht := Ep.SupplyKit.jack_take W f d (i := .inl j) (.all trivial)
    refine ⟨(hr.mono le_rfl (by price)).congr ?_, Scale.Pays.zero.congr ?_,
      (mem_decode j (hd (.inl j) i) _).congr ?_⟩
    · evt [e]; rw [e]; rfl
    · evt [e, ht]
      rw [e, preLag, add_zero]
      symm
      apply sub_eq_zero.mpr
      change (plantRun W f d).take (Ep.jack (.inl j)) _ _ = _
      rw [ht]; rfl
    · evt [e]; rw [e]; rfl

theorem clean_feedback (h : Directed R W) (hf : Clean f Y) (hd : Cuts.OK 0.051 disk d)
    (o : ℋ Out) (i : ℋ ℤ) :
    K.TrPays (disk+7*10^8)
      ((plantRun W f d).reply o i - Ep.returnTpl R d Y o i) := by
  have : Ladder := inferInstance
  have load : Loaded R (plantRun W f d) (feed f d) :=
    ⟨h.test hf hd, fun _ _ => (h.feed_ok hf hd _ _).1, fun _ _ => (h.feed_ok hf hd _ _).2.1⟩
  by_cases ho : Ev (Ep.used o)
  · have hs := load.feedback
      (f := K.val ^ (-derating) • controlIn d Y)
      (fun _ _ => (h.feed_ok hf hd _ _).2.2) (ho.mono (used_iff o).mp) i
    apply ((Scale.TrPays.smul hs (K.pow_mag derating).bd).mono (by price)).congr
    evt [ho, h.valid.proper] with ho hp
    rw [smul_sub, sink_eq, Run.reply, ite_eq_left ho, ← fundamental_smul,
      hp.linear.map_smul]
    rw [Pi.smul_apply, Pi.smul_apply, smul_assoc, smul_smul,
      ← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero, one_smul]
    rfl
  · apply Scale.TrPays.zero.congr
    evt [Ev.not_iff.mpr ho, h.reserved] with ho hr
    rw [Run.reply, ite_eq_right ho, Ep.returnTpl]
    cases e : o with
    | inl j => rw [e] at ho; exact (ho trivial).elim
    | inr j =>
      rw [e] at ho
      rw [hr _ _ j ho]
      change (0 : HTrace) = 0 - fundamental ((0 : ℂ) • _)
      rw [zero_smul, fundamental_zero, sub_zero]

end Directed

/-! ## Band-limited sup law (without requiring low cap) -/

open Ep (lfView root)

/-- Quiet ball used on the feedback test. -/
structure Quiet (x : ℝ) (f : ℋ LF) : Prop where
  band : lfView.Band root x (-disk) f
  setting : lfView.Band root 0 (-disk) (fun y => (f y).2)

namespace Quiet

variable {x : ℝ} {f : ℋ LF}

theorem small (hf : Quiet x f) : Ep.LFGood x disk f :=
  hf.band.mono (Nat.zero_le _) le_rfl le_rfl

theorem mono (hf : Quiet x f) {y : ℝ} (h : x ≤ y) : Quiet y f :=
  ⟨hf.band.mono le_rfl h le_rfl, hf.setting⟩

variable [SupKit]

theorem lower (hf : Quiet x f) {y : ℝ} (hy : 0 ≤ y) :
    ∃ g : ℋ LF, Quiet y g ∧ lfView.Bd (-disk-root*y) (f-g) ∧ Ev (∀ x, (f x).2 = (g x).2) := by
  obtain ⟨v, hv, he⟩ := Ep.ExtLFKit.approx hf.band.fst hy
  refine ⟨(fun x => (v x, (f x).2)),
    ⟨hv.prod (hf.setting.mono le_rfl hy le_rfl), hf.setting⟩, ?_, .all (fun _ => rfl)⟩
  intro x hx
  apply (he x hx).mono_left
  evt []
  change ‖f x - (v x, (f x).2)‖ ≤ ‖(f x).1 - v x‖
  simp [Prod.norm_def]

/-- After cutting LF, can use original sensor readings as target. -/
theorem clean (hf : Quiet (4*q) f)
    {F : ℋ LF} (hF : Quiet 0.051 F) (h : lfView.Bd (-disk-root*(4*q)) (F-f)) :
    Clean f (Machine.readings F) := by
  have : Ladder := inferInstance
  refine ⟨hf.small, ?_, ?sample⟩
  case sample =>
    intro i p j
    have s := Ep.detView_sub i p
    have hd : lfView.Bd (-disk-root*(4*q)) ((fun x => (F x).1) - fun x => (f x).1) := by
      intro x hx
      apply (h x hx).mono_left
      evt []
      exact norm_fst_le ((F-f) x)
    exact ((Ep.Sensor.law i p j).lip (hF.band.fst.cap.restrict s)
      ((hf.band.fst.cap.restrict s).mono (by price)) (hd.restrict s)).mono (by price)
  let y := Ep.qbar - 1/root
  have hy : 0 ≤ y := by dsimp [y]; price
  have hy' : y < Ep.qbar := by dsimp [y]; price
  obtain ⟨g, hg, he, hs⟩ := hf.lower hy
  refine ⟨g, y, hy', hg.small,
    (SupKit.reg _).renew_bd (hf.band.cap.sub (hg.mono (by price)).band.cap) (he.mono ?_), hs⟩
  have h : Ep.qbar*s ≤ Ep.qbar*(root+1) :=
    mul_le_mul_of_nonneg_left (by linarith only [abs_lt.mp Ep.s_close]) (by price)
  dsimp [y]
  price

end Quiet

theorem Valid.scale_bound {R : ℋ Reply} (h : Valid R)
    {v : ℋ (ℤ → In → ℂ)} {x : ℝ} (hv : ∀ (i : ℋ ℤ) (j : ℋ In), K.Bd x (v i j))
    (i : ℋ ℤ) (o : ℋ Out) :
    K.Bd (x+10^6) (R v i o) := by
  have hp := h.bound (K.val ^ (-x) • v)
    (fun i j => ((K.pow_mag _).bd.smul (hv i j)).mono (neg_add_cancel x).le) i o
  apply ((K.pow_mag x).bd.smul hp).congr
  evt [h.proper] with hp
  rw [hp.linear.map_smul, Pi.smul_apply, Pi.smul_apply, smul_smul,
    ← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero, one_smul]

open Ep (controlIn)

def template [Cur] (R : Reply) (f : LF) (d : Cuts) : Cuts :=
  Ep.returnTpl R d (Machine.readings f)

namespace Directed

variable [SupKit] {R : ℋ Reply} {W : ℋ Witness} {d : ℋ Cuts} {f : ℋ LF}

/-- Cap-zero (width convention) template, very rough size. -/
theorem template_low (h : Directed R W) (hf : Quiet 0.051 f)
    (hd : Cuts.OK 0.051 disk d) (o : ℋ Out) (i : ℋ ℤ) :
    TraceOK Ep.a (-s) (template R f d o i) := by
  have : Ladder := inferInstance
  let v : ℋ (ℤ → In → ℂ) := controlIn d (Machine.readings f)
  have hv (i : ℋ ℤ) (p : ℋ In) : K.Bd (0.5*s) (v i p) := by
    obtain ⟨p', e⟩ := Ev.exists_const p
    suffices hh : K.Bd (0.5*s) (v i p') by
      exact hh.congr (e.mono fun e => congrArg _ e.symm)
    match p' with
    | .inl j => exact (Ep.BusCode.read j (hd _ i)).mono (by price)
    | .inr (j, k) =>
      have hg := hf.band.fst.restrict (Ep.detView_sub i j)
      exact ((Ep.Sensor.law i j k).bd hg.cap hg.bd).mono (by price)
  have score := Ep.BusCode.pack o (c := -s+1)
    ((h.valid.scale_bound hv i o).mono (by price))
  rw [add_sub_cancel_right] at score
  exact ⟨score.safe, score.real⟩

theorem ok (h : Directed R W) (hf : Quiet 0.051 f)
    (hd : Cuts.OK 0.051 disk d) : PlantOK 0.051 W f d := by
  have : Ladder := inferInstance
  exact h.plant_ok (hf.small.mono le_rfl le_rfl (by price)) hd

/-- Sup feedback. After cutting LF, target template unchanged. -/
theorem feedback (h : Directed R W) (hf : Quiet 0.051 f)
    (hd : Cuts.OK 0.051 disk d) (o : ℋ Out) (i : ℋ ℤ) :
    K.TrPays (disk+7*10^8)
      ((plantRun W f d).reply o i - template R f d o i) := by
  have : Ladder := inferInstance
  obtain ⟨g, hg, he, -⟩ := hf.lower (show 0 ≤ 4*q from by price)
  have hg' := hg.mono (show 4*q ≤ 0.051 from by price)
  have hs := Ep.SupplyKit.lip (z := disk+derating+b)
    (h.ok hf hd) (h.ok hg' hd)
    (he.mono (by price)) (fun _ => by simp only [sub_self]; intro; exact .zero)
  exact tr_via ((hs.reply o i).mono (by price)) (h.clean_feedback (hg.clean hf he) hd o i)

end Directed

/-! ## The high-part test -/

open Ep (a trLow trLow_ok)

def high [Cur] (y : ℝ) (v : HTrace) := v - trLow y v

/-- Cost of high part. -/
def High (y e : ℝ) (v : ℋ HTrace) : Prop := K.TrPays e (high y v)

namespace High

variable {x z y d c e : ℝ} {v w : ℋ HTrace}

theorem mono (hv : High y e v) (hle : d ≤ e) : High y d v := Scale.TrPays.mono hv hle

theorem congr (hv : High y e v) (h : Ev (v = w)) : High y e w :=
  Scale.TrPays.congr hv (h.mono fun h => congrArg _ h)

theorem below (hv : TraceOK x c v) (hy : a < y) (hx : x < y) : High y e v :=
  (Ep.trLow_below hv hx hy).symm.vanish.pays _

theorem of_ok (hv : TraceOK x e v) (hy : a ≤ y) : High y e v :=
  hv.pays.sub (trLow_ok hv hy).pays

theorem add_eq (hv : TraceOK x c v) (hw : TraceOK z d w) (y : ℝ) :
    Ev (high y (v+w) = high y v + high y w) := by
  unfold high
  evt [Ep.trLow_add hv hw y] with he
  rw [he]
  abel

theorem residual (hok : TraceOK x c (v-w)) (hw : TraceOK z d w)
    (hh : High y e w) : High y e (v-w) ↔ High y e v := by
  have h := add_eq hok hw y
  simp only [sub_add_cancel] at h
  constructor
  · exact fun hu => (Scale.TrPays.add hu hh).congr (h.mono Eq.symm)
  · exact fun hu => (Scale.TrPays.sub hu hh).congr (h.mono fun h => by rw [h, add_sub_cancel_right])

theorem move (hy : a ≤ y) (hv : TraceOK x c v) (hw : TraceOK z d w)
    (he : K.TrPays e (v-w)) (hh : High y e w) : High y e v := by
  have hok := ((hv.mono (le_max_left x z) (min_le_left c d)).sub
    (hw.mono (le_max_right ..) (min_le_right ..))).renew he
  exact (residual hok hw hh).mp (of_ok hok hy)

theorem smul_eq [Cur] (v : HTrace) (y t : ℝ) :
    high y (t • v) = t • high y v := by
  rw [high, high, Ep.trLow_smul, smul_sub]

theorem smul (hv : High y e v) {t : ℋ ℝ} (ht : K.Bd c t) :
    High y (e-c) (t • v) :=
  (Scale.TrPays.smul hv ht).congr (.all (smul_eq ..).symm)

/-- Extrapolate high-part improvement near t=0. -/
theorem improve {F : ℋ (ℝ → HTrace)} (hy : a ≤ y) (hd : 0 ≤ d)
    (hok : ∀ t : ℋ ℝ, K.PlotDom .arc t → TraceOK x c (F t))
    (hp : K.TrPlots .arc F)
    (hu : ∀ t : ℋ ℝ, K.PlotDom .arc t → High y e (F t))
    (hz : High y (e+d) (F 0)) :
    High y (e+d) (F (K.val ^ (-d))) := by
  have hl : (TraceOK.ball x).LinearOn (TraceOK.ball (max x y)) (-c) (-c) (high y) := by
    constructor
    · intro v hv
      have hv := TraceOK.of_bd hv
      exact ((hv.mono (le_max_left x y) le_rfl).sub
        ((trLow_ok hv hy).mono (le_max_right x y) le_rfl)).bd
    · intro v w hv hw _
      apply TraceOK.zero.congr
      evt [add_eq (TraceOK.of_bd hv) (TraceOK.of_bd hw) y] with h
      rw [h, sub_self]
    · intros
      simp only [smul_eq, sub_self]
      intro
      exact TraceOK.zero
  have hplot := TraceOK.plots ((TraceOK.plot hok hp).map_on (fun t ht => (hok t ht).bd) hl)
  have hsmall : K.TrPays (e+d) (high y (F (K.val ^ (-d))) - high y (F 0)) :=
    fun n => close_pays (hplot n) hd (fun t ht => hu t ht n)
  exact (hsmall.add hz).congr (.all (sub_add_cancel ..))

end High

/-- Fine-scale kit. Run on cap y (LF a little lower); improves
just above y. Also approximates the residue on bus cells. -/
class FineKit : Prop where
  cap {R : ℋ Reply} {W : ℋ Witness} (h : Directed R W)
      {y : ℝ} (hy : 4*q ≤ y)
      {f : ℋ LF} {d : ℋ Cuts}
      (hf : Ep.LFGood (y-q) (0.01*b) f)
      (hd : Cuts.OK y disk d)
      {z : ℝ} (hz : y < z) (hz' : z ≤ 0.051) :
    (∀ (o : ℋ Out) (i : ℋ ℤ), High z (10*s) ((plantRun W f d).reply o i)) ∧
    (∀ c : ℋ Ep.Cell, Ev c.Ok → Ev (c.zone = .bus) →
      ∃ g : ℋ ER.TenF, (Ep.Cell.view c).Cap z g ∧
        (Ep.Cell.view c).Bd (-(10*s)) ((plantRun W f d).residue c - g))

/-! ### Memory cutoff -/

def blur [Cur] (y : ℝ) (d : Cuts) : Cuts :=
  fun o i => trLow y (d o i)

theorem blur_ok {x c y : ℝ} (hy : a ≤ y) {d : ℋ Cuts} (hd : Cuts.OK x c d) :
    Cuts.OK y c (blur y d) :=
  fun o i => trLow_ok (hd o i) hy

namespace Directed

variable [SupKit] {R : ℋ Reply} {W : ℋ Witness} {d : ℋ Cuts} {f : ℋ LF}

/-- Default sup-cost high bound on the actual reply (not just
reply error), since the template has width cap zero. -/
theorem high (h : Directed R W) (hf : Quiet 0.051 f) (hd : Cuts.OK 0.051 disk d)
    {y : ℝ} (hy : a < y) (o : ℋ Out) (i : ℋ ℤ) :
    High y (disk+7*10^8) ((plantRun W f d).reply o i) := by
  have ht := h.template_low hf hd o i
  exact High.move hy.le ((Ep.SupplyKit.stats (h.ok hf hd)).reply o i)
    ht (h.feedback hf hd o i) (High.below ht hy hy)

variable [FineKit]

/-- High decay when the memory is band-limited. Cut the LF to
apply the fine kit; the LF cutoff error despite derating is
sufficient since the target accuracy starts at 4q. -/
theorem low_memory (h : Directed R W) (hf : Quiet 0.051 f)
    {y z : ℝ} (hy : 4*q ≤ y) (hz : y < z) (hz' : z ≤ 0.051)
    (hd : Cuts.OK y disk d) (o : ℋ Out) (i : ℋ ℤ) :
    High z (disk+7*10^8+s*(y-4*q)) ((plantRun W f d).reply o i) := by
  have : Ladder := inferInstance
  obtain ⟨g, hg, he, -⟩ := hf.lower (show 0 ≤ y-q from by price)
  have hg' := hg.mono (show y-q ≤ 0.051 from by price)
  have hd' : Cuts.OK 0.051 disk d := fun o i => (hd o i).mono (by price) le_rfl
  have p := h.ok hf hd'
  have p' := h.ok hg' hd'
  have hs := (FineKit.cap h hy (hg.small.mono le_rfl le_rfl (by price)) hd hz hz').1 o i
  have hold : s*y ≤ s*0.051 := mul_le_mul_of_nonneg_left (hz.le.trans hz') (by price)
  refine High.move (by price) ((Ep.SupplyKit.stats p).reply o i)
    ((Ep.SupplyKit.stats p').reply o i) ?_ (hs.mono (by price))
  have hy0 : s*y ≤ (root+1)*y :=
    mul_le_mul_of_nonneg_right (by linarith only [abs_lt.mp Ep.s_close]) (by price)
  have hp := Ep.SupplyKit.lip (z := disk+root*(y-q)-0.01*b)
    p p' (he.mono (by price)) (fun _ => by simp only [sub_self]; intro; exact .zero)
  exact (hp.reply o i).mono (by price)

/-- Now extrapolate in the memory high part, keeping LF fixed. -/
theorem stretched (h : Directed R W) (hf : Quiet 0.051 f)
    {x y z : ℝ} (hx : x ≤ 0.051) (hy : 4*q ≤ y) (hz : y < z) (hz' : z ≤ 0.051)
    (hd : Cuts.Paid x disk d) (o : ℋ Out) (i : ℋ ℤ) :
    High z (disk+7*10^8+s*(y-4*q)) ((plantRun W f d).reply o i) := by
  have : Ladder := inferInstance
  have hok : Cuts.OK 0.051 disk d := fun o i => (hd o i).ok.mono hx le_rfl
  have hb := blur_ok (show a ≤ y from by price) hok
  have hb' : Cuts.OK 0.051 disk (blur y d) :=
    fun o i => (hb o i).mono (by price) le_rfl
  let gain := s*(y-4*q)
  have ht : Cuts.OK 0.051 (disk+gain) (d-blur y d) :=
    fun o i => ((hok o i).sub (hb' o i)).renew ((hd o i).high y hy)
  let D : ℋ (ℝ → Cuts) := fun t => blur y d + stretch gain t • (d-blur y d)
  have hs (t : ℋ ℝ) (hdom : K.PlotDom .arc t) : Cuts.OK 0.051 disk (D t) :=
    fun o i => (hb' o i).add (((ht o i).smul (stretch_bd gain hdom)).mono le_rfl (by price))
  have pd (o : ℋ Out) : K.TPlots .arc (fun t => D t o) :=
    fun i => (Scale.TrPlots.const (hb' o i).pays).add
      ((Scale.TrPlots.const (ht o i).pays).smul (stretch_plot gain))
  have pf : lfView.Plot .arc (fun _ => f) :=
    fun x hx => .const ⟨_, hf.band.bd.of_val x hx⟩
  have hp := (Ep.SupplyKit.plots (fun t ht => h.ok hf (hs t ht)) pf pd).reply o i
  have haz : a < z := by price
  have hz0 : High z (disk+7*10^8+gain) ((plantRun W f (D 0)).reply o i) := by
    simp only [D, stretch_zero, zero_smul, add_zero]
    exact h.low_memory hf hy hz hz' hb o i
  have hw := High.improve haz.le (show 0 ≤ gain from by dsimp [gain]; price)
    (fun t ht => (Ep.SupplyKit.stats (h.ok hf (hs t ht))).reply o i)
    hp (fun t ht => h.high hf (hs t ht) haz o i) hz0
  simpa only [D, stretch_hit, one_smul, add_sub_cancel] using hw

/-- The requested paid estimate, with sup law and high-part bound. -/
theorem paid (h : Directed R W) {x : ℝ} (hp : Ep.PlantSharp x W f d)
    (band : lfView.Band root x (-(Ep.uBudget-10^6)) f)
    (setting : lfView.Band root 0 (-(Ep.uBudget-10^6)) (fun y => (f y).2)) :
    Cuts.Paid x (Ep.uBudget+10^5)
      ((plantRun W f d).reply - Ep.returnTpl R d (Machine.readings f)) := by
  have : Ladder := inferInstance
  have hx := hp.cap.2
  have hf : Quiet 0.051 f :=
    ⟨band.mono le_rfl hx (by price), setting.mono le_rfl le_rfl (by price)⟩
  have hd : Cuts.OK 0.051 disk d := fun o i => (hp.paid o i).ok.mono hx le_rfl
  intro o i
  have hr := (Ep.SupplyKit.stats hp.toPlantOK).reply o i
  have ht := h.template_low hf hd o i
  have hax : a ≤ x := by have := hp.cap.1; price
  have ok : TraceOK x (Ep.uBudget+10^5) ((plantRun W f d).reply o i - template R f d o i) :=
    ((hr.mono le_rfl (by price)).sub (ht.mono hax le_rfl)).renew
      ((h.feedback hf hd o i).mono (by price))
  refine ⟨ok.safe, ok.real, ?_⟩
  intro z hz
  have haz : a < z := by price
  apply (High.residual ok ht (High.below ht haz haz)).mpr
  rcases lt_or_ge 0.051 z with hlg | hz'
  · exact High.below hr haz (hx.trans_lt hlg)
  rcases lt_or_ge (z-1/s) (4*q) with hsmall | hwide
  · have : s*(z-4*q) ≤ s*(1/s) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsmall]) (by price)
    exact (h.high hf hd haz o i).mono (by price)
  · exact (h.stretched hf hx hwide (by price) hz' hp.paid o i).mono (by price)

/-! ## Residue

Here the floor prices already give useful accuracy. To estimate
high derivatives at fixed order we need the cap there to be set by
the inputs, possibly below the plant's default cap. The fine kit
gives this for low enough inputs; approximate and interpolate.
-/

theorem residue (h : Directed R W) {x : ℝ} (hp : Ep.PlantSharp x W f d)
    (c : ℋ Ep.Cell) (hc : Ev c.Ok) (hz : Ev (c.zone = .bus)) :
    (Ep.Cell.view c).Low root (-6*Ep.theta) ((plantRun W f d).residue c) := by
  have : Ladder := inferInstance
  have floor : Ev (200*q*s ≤ c.zone.floor) := by evt [hz]; rw [hz]; exact le_rfl
  have hb := (Ep.SupplyKit.stats hp.toPlantOK).band hc floor
  have hx := hp.cap.2
  refine ((Ep.Cell.view_reg c).mono (show a ≤ 6*q from by price) |>.refine_band
    (n := root) (by price) (by price) (hb.cap.mono hx)
    (hb.bd.mono (show _ ≤ -(50*q*s) from by price)) ?_).low.grow (by price)
  intro z hz₀ hz₁
  -- Seek approximant at cap z. Run with cutoff LF and cuts.
  let y := z - q
  have hy₀ : 4*q ≤ y := by dsimp [y]; price
  have hy₁ : y < z := by dsimp [y]; price
  obtain ⟨g, hg₀, he⟩ := Ep.ExtLFKit.approx hp.band (show 0 ≤ y-q from by price)
  have hg : Ep.LFGood (y-q) (0.01*b) g := by
    apply (SupKit.reg _).renew_bd hg₀.cap
    intro p ha
    have hmin : 3*q ≤ y-q := by price
    have hm := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (root:ℝ) from by price)
    have he := he.mono (show _ ≤ -(0.01*b) from by price)
    simpa only [Pi.sub_apply, sub_sub_cancel] using (hp.lf.bd p ha).sub (he p ha)
  have hd : Cuts.OK 0.051 disk d := fun o i => (hp.paid o i).ok.mono hx le_rfl
  have hb' := blur_ok (show a ≤ y from by price) hd
  obtain ⟨v, hv, ev⟩ := (FineKit.cap h hy₀ hg hb' hy₁ hz₁.le).2 c hc hz
  -- Show this approximant v works. Lipschitz gain includes bus floor.
  have p := h.plant_ok (hp.lf.mono le_rfl hx le_rfl) hd
  have p' := h.plant_ok (hg.mono le_rfl (by price) le_rfl)
    (d := blur y d) (fun o i => (hb' o i).mono (by price) le_rfl)
  have lip := Ep.SupplyKit.lip (z := root*z-10*q*s) p p'
    (he.mono (by dsimp [y]; price)) (fun o i => by
      have hclose := mul_le_mul_of_nonneg_right
        (show (root:ℝ) ≤ s from by linarith only [abs_lt.mp Ep.s_close])
        (show 0 ≤ z from by price)
      exact ((hp.paid o i).high y hy₀).mono (by dsimp [y]; price))
  refine ⟨v, hv, fun u hu => ?_⟩
  have h₁ := (lip.residue hc floor).mono
    (show _ ≤ -(50*q*s) + root*(6*q-z) from by price)
  have hz := mul_le_mul_of_nonneg_left hz₁.le (show 0 ≤ (root:ℝ) from by price)
  have h₂ := ev.mono (show _ ≤ -(50*q*s) + root*(6*q-z) from by price)
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using (h₁ u hu).add (h₂ u hu)

end Directed

/-! ## Summary -/

theorem realization [SupKit] [FineKit]
    (R : ℋ Reply) (hR : Valid R) (hr : Ep.Reserved R) :
    Ep.BusProgram R (program R) where
  cert := cert_congr (program_cert hR) (.all layout_eq.symm) (.all rfl)
  residue hs hp := Directed.residue ⟨hR, hr, hp.cert, hs⟩ hp
  feedback hs hp := Directed.paid ⟨hR, hr, hp.cert, hs⟩ hp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
