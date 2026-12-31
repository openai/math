module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Price
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderReconstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Comparison
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedMomentLocalization
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Attested
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VacuumFeedback.Shore.ShoreBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageRelease
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Slab
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Packet
open scoped FastPack
open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub

section

/-! ## Curtain in the past -/

variable [Scale]

namespace Micro

private abbrev length : 𝓡 := cpowN 0.7

private def layer : Skt :=
  (1 - Rectification.dc (TrigonometricField.fst (Time.ramp (-emissionTimescale)))) *
    (1 - Rectification.dc (Rectification.cut length))

private def curtain : Qpkt := liftQ (liftY layer)

/-- Mask high frequencies by an axial cutoff in the past. -/
public def veil (f : Qpkt) : Qpkt :=
  f - curtain * f.part (fun i => ¬i.low)

private theorem cuttable : Rectification.Cuttable length :=
  ⟨cpowN_pos _, by tfast⟩

private theorem sole_layer : Sole layer :=
  (Sole.one.sub (Sole.single_zero _)).mul (Sole.one.sub (Sole.single_zero _))

private theorem sole_curtain : Sole curtain :=
  (sole_layer.map _).map _

private theorem pale {f : TrigonometricField slab} (hf : Rectification.WithRates .narrow f)
    (hr : star f = f) (hn : ‖f‖ ≤ 1) :
    Pale .narrow (Rectification.dc f) 1 where
  «macro» := hf.dc
  real := (Single.single_zero hr).real
  bound := (WOver.embed (fun _ _ _ => (TrigonometricField.norm_apply_le ..).trans hn)).mono
    ⟨le_rfl, zero_le_one, zero_le_one⟩

private theorem pale_layer : Pale .narrow layer 1 := by
  have z := pale (cuttable.rates .narrow (by tfast)) cuttable.real cuttable.size
  have t := pale (Rectification.WithRates.fst
    ((Time.rate_ramp (-emissionTimescale)).mono (fun _ _ => by tfast) (fun _ _ => by tfast)))
    (by rw [Rectification.star_fst, Time.star_ramp])
      (by rw [TrigonometricField.norm_fst]; apply Time.norm_ramp)
  simpa only [layer, max_self, one_mul] using (Pale.one.sub t).mul (Pale.one.sub z)

private theorem slow_curtain : TSlow .narrow curtain :=
  vert_liftQ.tSlow (vert_liftY.tSlow pale_layer.macro.t)

variable {f : Qpkt}

public theorem veil_slow (hf : TSlow .narrow f) : TSlow .narrow (veil f) :=
  hf.sub (slow_curtain.mul (hf.part _))

public theorem veil_disc {f : 𝓡 → Qpkt} (hf : Disc f) : Disc (fun z => veil (f z)) :=
  hf.sub ((Disc.const _).mul (hf.cmap (Pack.partL 𝓒 _)))

private theorem curtain_at {x} (hx : x ∈ qSlab.dom) :
    curtain 0 x =
      (1 - Time.ramp (-emissionTimescale) x.1.1.1) * (1 - Rectification.cut length x.1.1) := by
  rw [curtain, liftQ_coeff, TrigonometricField.fst_apply _ hx,
    liftY_coeff, TrigonometricField.fst_apply _ hx.1]
  have sole (g) : Sole (1 - Rectification.dc g) := Sole.one.sub (Sole.single_zero _)
  rw [layer, (sole _).mul_apply,
    Pack.sub_apply, Pack.sub_apply, Rectification.dc_apply, Rectification.dc_apply]
  classical
  simp [Pack.one_apply, TrigonometricField.fst_apply _ hx.1.1]

open scoped Classical in
private theorem veil_at (i) {x} (hx : x ∈ qSlab.dom) :
    veil f i x = f i x -
      (if i.low then 0 else
        (1 - Time.ramp (-emissionTimescale) x.1.1.1) *
          (1 - Rectification.cut length x.1.1)) * f i x := by
  simp only [veil, Pack.sub_apply, TrigonometricField.sub_apply,
    sole_curtain.mul_apply, TrigonometricField.mul_apply,
    curtain_at hx]
  by_cases hi : i.low <;> simp [hi]

public theorem veil_silent (hf : Stray f) : Silent (veil f) := by
  intro i x hx he
  rw [veil_at i hx]
  by_cases hn : f i x = 0
  · rw [hn, mul_zero, sub_zero]
  obtain ⟨hi, hz⟩ := hf i x hx he hn
  have s : ‖length‖ < ‖Frame.z x‖ := by rw [hz]; tfast
  simp only [ite_eq_right hi, Time.ramp_early hx.1.1.1 Time.not_early₁ he,
    cuttable.zero hx.1.1 s, sub_zero, one_mul, sub_self]

private theorem collar {q : 𝓡} (h : q ∈ qBand.rims) : ¬Compact.Central q := by
  intro c
  rcases h with h | h
  · exact Compact.low_exterior
      ((Compact.central_iff (h.trans_lt qBand.margin_lt)).mp c)
  · exact Compact.high_exterior
      ((Compact.central_iff (h.trans_lt qBand.margin_lt)).mp c)

private theorem agree_veil
    (hf : CompactSym .narrow f ∨ Core .narrow f) :
    Agree Book.trusted (veil f) f := by
  intro i x hx ht
  simp only [veil_at i hx, sub_eq_self, mul_eq_zero]
  refine or_iff_not_imp_right.mpr (fun hn => ?_)
  split
  · rfl
  rename_i hi
  have hκ := (Label.le_norm_ω hi).trans (Width.narrow.norm_ω_le_κ i)
  -- Either the label is confined, or the time isn't early.
  suffices ‖Frame.z x‖ * ‖Width.narrow.κ i‖ ≤ ‖B‖ ∨ -emissionTimescale ≤ Frame.t x by
    rcases this with h | h
    · have hz : ‖Frame.z x‖ < ‖length‖ :=
        ((le_mul_of_one_le_right (norm_nonneg _) hκ).trans h).trans_lt (by tfast)
      rw [cuttable.one hx.1.1 hz, sub_self, mul_zero]
    · rw [Time.ramp_one hx.1.1.1 h, sub_self, zero_mul]
  rcases hf with hf | hf
  · rcases ht with h | h | h
    · exact .inl ((hf i).exterior_core hx (collar h) hn)
    · have hz : ‖emissionTimescale‖ < ‖Frame.z x‖ :=
        lt_trans (by unfold Book.limit; tfast) h
      exact (hn ((hf i).far _ hx hz
        (norm_pos_iff.mp (zero_lt_one.trans_le hκ)))).elim
    · have hw : 2 < emissionTimescale := col_lt (cpowN_pos _).le (by tfast)
      exact .inr ((neg_le_neg hw.le).trans h.le)
  · exact .inl (hf i x hx hn)

end Micro

end

@[expose] public section

section

variable [Scale]

/-! ## Narrow track recovery, and using the mask -/

namespace Micro

/-- Exact narrow playback as a packet. -/
structure Print (a : Qpkt) (f : PhysQ) (k : ℝ) : Prop where
  play : playQ a = f
  real : star a = a
  size : ‖a‖ ≤ k
  slow : TSlow .narrow a

end Micro

namespace TrackFit
open Micro

variable {t : Track} {f : Qpkt} {k : ℝ}

theorem real_packet {w} (hf : TrackFit w t (playQ f) k)
    (hs : TSlow w f) : star f = f :=
  (deckQ.play_inj hs.star hs).mp ((deckQ.play_star f).trans hf.real)

private theorem narrow {g : PhysQ} (h : TrackFit .narrow t g k) :
    ∃ a, TSlow .narrow a ∧ playQ a = g ∧
      (t = .compact ∧ CompactSym .narrow a ∨ t ≠ .compact ∧ Pale .narrow a k) := by
  by_cases ht : t = .compact
  · subst t
    obtain ⟨_, hc, e⟩ := h.trainBound.train
    exact ⟨_, hc.t, e, .inl ⟨rfl, hc⟩⟩
  obtain ⟨_, p, e⟩ := h.pale ht
  exact ⟨_, p.macro.t, e, .inr ⟨ht, p⟩⟩

theorem print_recover {g : PhysQ} (h : TrackFit .narrow t g k) :
    Print (deckQ.recover g) g k := by
  obtain ⟨a, s, rfl, -⟩ := h.narrow
  rw [deckQ.recover_play s]
  exact ⟨rfl, h.real_packet s, (deckQ.norm_play s).symm.trans_le h.norm, s⟩

private theorem classify (hf : TrackFit .narrow t (playQ f) k)
    (hs : TSlow .narrow f) :
    t = .compact ∧ CompactSym .narrow f ∨ t ≠ .compact ∧ Pale .narrow f k := by
  obtain ⟨_, s, e, c⟩ := hf.narrow
  exact (deckQ.play_inj s hs).mp e ▸ c

theorem veil_agree (hf : TrackFit .narrow t (playQ f) k)
    (hs : TSlow .narrow f) : Agree Book.trusted (veil f) f :=
  agree_veil ((hf.classify hs).imp And.right (fun h => h.2.macro.core))

theorem part (hf : TrackFit .narrow t (playQ f) k) (hs : TSlow .narrow f)
    {p : Label → Prop} (hp : ∀ i, p (-i) ↔ p i) :
    TrackFit .narrow t (playQ (f.part p)) k := by
  have real : star (f.part p) = f.part p := by rw [Packet.star_part _ hp, hf.real_packet hs]
  rcases hf.classify hs with ⟨rfl, c⟩ | ⟨ht, g⟩
  · have w := (hf.trainBound.over_bound c).part p
    refine ((c.part p).trainBound w).fit ?_
    rw [← Deck.play_star, real]
  · exact Pale.fit_detuned ⟨g.bound.part p, g.macro.part p, real⟩ ht

theorem veil_fit (hf : TrackFit .narrow t (playQ f) k) (hs : TSlow .narrow f) :
    TrackFit .narrow t (playQ (veil f)) k := by
  have a : TrackFit .narrow t (playQ curtain) 1 :=
    (vert_liftY.pale pale_layer).fit_liftQ
  rw [veil, c_sub, Deck.play_mul]
  refine hf.sub_same ?_
  simpa only [one_mul] using
    a.mul (hf.part hs (p := fun i => ¬i.low) (fun _ => not_congr Label.low_neg))

end TrackFit

/-! ## Exact corrections -/

namespace Micro

/-- The row between released packet input and Bed, as a linear operator on their
*difference*. The two inks similarly give the corrections as operators on the
difference; here we use standalone emission setup, in which the Bed references
already include discrete cell effects. -/
def tally (f : Vol) (b : Block) : Ypk :=
  ∑ i with awake b i, intQ (f b i)

/-- Correction on a through-layer total. -/
def totalInk (f : Vol) : Skt := totalV f - totalY (tally f)

/-- Correction on partial columns. -/
def columnInk (f : Vol) (b : Block) (i : Strip) : Qpkt :=
  mount f b i - liftQ (startY b (tally f))

end Micro

namespace VertVia

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
  {u : Vol → Packet b}

private theorem stray (h : VertVol u) {f : Vol} (hf : ∀ b i, Stray (f b i)) :
    Stray (u f) := by
  obtain ⟨v, hv, e⟩ := h.decomp
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => Stray.add) Silent.zero.stray
    (fun k _ => (hv k).stray (hf _ _))

private theorem disc (h : VertVol u) {f : 𝓡 → Vol} (d : Disc f) :
    Disc (fun z => u (f z)) := by
  obtain ⟨v, hv, e⟩ := h.decomp
  simp only [e]
  apply Disc.sum
  rintro ⟨b, i⟩ _
  obtain ⟨l, _, m⟩ := hv (b, i)
  have eq : v (b, i) = Pack.map l := funext fun g => Pack.ext (m g)
  rw [eq]
  exact (d.apply₂ b i).cmap _

end VertVia

namespace Micro

private theorem vert_tally (b : Block) : VertVol (fun f => tally f b) :=
  (VertMany.sumIndices (fun _ => vert_intQ) _).after (vert_slot b)

private theorem vert_totalInk : VertVol totalInk := by
  unfold totalInk
  simp only [sub_eq_add_neg]
  exact vert_totalV.add (vert_totalY.after vert_tally).neg

private theorem vert_columnInk (b : Block) (i : Strip) : VertVol (fun f => columnInk f b i) := by
  simp only [columnInk, sub_eq_add_neg]
  exact (vert_mount b i).add (((vert_startY b).after vert_tally).post vert_liftQ).neg

theorem disc_totalInk {f : 𝓡 → Vol} (d : Disc f) : Disc (fun z => totalInk (f z)) :=
  vert_totalInk.disc d

theorem disc_columnInk {f : 𝓡 → Vol} (d : Disc f) (b i) : Disc (fun z => columnInk (f z) b i) :=
  (vert_columnInk b i).disc d

def recoverVol (f : physS.FVol) : Vol :=
  fun b i => deckQ.recover (f b i)

variable {f : physS.FVol} {v : Vol}

/-- A strip-sized ink value. -/
structure Small (b : Block) (i : Strip) (a : Qpkt) : Prop where
  slow : TSlow .narrow a
  fit : TrackFit .narrow (track b i) (playQ a) small
  stray : Stray a

/-- Integrand hypotheses for standalone ink bounds. -/
structure Script (f : physS.FVol) (v : Vol) : Prop extends Pair .narrow f v where
  stray (b i) : Scattered .narrow (f b i - playQ (v b i))

theorem Small.add {b i a c} (ha : Small b i a) (hc : Small b i c) :
    Small b i (a + c) where
  slow := ha.slow.add hc.slow
  stray := ha.stray.add hc.stray
  fit := by rw [c_add]; exact ha.fit.add_same hc.fit

theorem small_lift {a : Skt} (h : Pale .narrow a small) (hs : Silent a) (b i) :
    Small b i (liftV a b i) where
  slow := (vert_liftV b i).tSlow h.macro.t
  stray := ((vert_liftV b i).silent hs).stray
  fit := by
    have u := trim_lift h
    rw [← playVol_liftV] at u
    exact u b i

theorem Trim.recovered {k} (h : Trim .narrow f k) :
    playVol (recoverVol f) = f :=
  funext fun b => funext fun i => (h b i).print_recover.play

theorem Trim.slow {k} (h : Trim .narrow f k) (b i) :
    TSlow .narrow (recoverVol f b i) :=
  (h b i).print_recover.slow

theorem disc_recoverVol {k} {f : 𝓡 → physS.FVol} (d : Disc f)
    (h : ∀ z, ‖z‖ < 1 → Trim .narrow (f z) k) :
    Disc (fun z => recoverVol (f z)) := by
  refine Disc.pi₂ fun b i => ?_
  rw [← deckQ.disc_play (fun z hz => (h z hz).slow b i)]
  exact (d.apply₂ b i).congr fun z hz => (h z hz b i).print_recover.play.symm

theorem Trim.totalV {k} (h : Trim .narrow f k) :
    totalV (recoverVol f) = total f :=
  (total_playVol h.slow).symm.trans (congrArg _ h.recovered)

namespace Script

theorem slow_sub (h : Script f v) (b i) :
    TSlow .narrow ((recoverVol f - v) b i) :=
  (h.trim.slow b i).sub (h.slow b i)

theorem stray_sub (h : Script f v) (b i) :
    Stray ((recoverVol f - v) b i) := by
  refine Scattered.stray ?_ (h.slow_sub b i)
  rw [Pi.sub_apply, Pi.sub_apply, c_sub, ← playVol_apply, h.trim.recovered]
  exact h.stray b i

private theorem tally_sub (h : Script f v) :
    tally (recoverVol f - v) = row f v := by
  funext b
  simp only [tally, Finset.sum_filter, row, Pi.sub_apply, c_sub, playVol_apply,
    (h.slow b _).sumQ_playQ, ← (h.trim.slow b _).sumQ_playQ]
  simp only [← playVol_apply, h.trim.recovered]

variable [Challenge] [NarrowOnly]

theorem totalInk_eq (h : Script f v) :
    totalInk (recoverVol f - v) = totalV (recoverVol f) - total0 f v := by
  simp only [totalInk, h.tally_sub, total0,
    AxisymmetricTransport.total_narrow NarrowOnly.eq, c_sub, sub_sub]

theorem columnInk_eq (h : Script f v) (b i) :
    columnInk (recoverVol f - v) b i = mount (recoverVol f) b i - mount0 f v b i := by
  simp only [columnInk, h.tally_sub, c_sub, Pi.sub_apply, sub_sub, mount0,
    AxisymmetricTransport.column_narrow NarrowOnly.eq]

omit [Challenge] [NarrowOnly] in
private theorem trim_zero : Trim .narrow (f - f) small := by
  rw [sub_self]
  exact fun _ _ => TrackFit.zero.mono (Real.exp_pos _).le

theorem pale_totalInk (h : Script f v) :
    Pale .narrow (totalInk (recoverVol f - v)) small := by
  rw [h.totalInk_eq, h.trim.totalV]
  exact (h.toPair.compare range_small trim_zero).1

theorem silent_totalInk (h : Script f v) :
    Silent (totalInk (recoverVol f - v)) :=
  (vert_totalInk.stray h.stray_sub).silent h.pale_totalInk.macro.core

theorem small_columnInk (h : Script f v) (b i) :
    Small b i (columnInk (recoverVol f - v) b i) where
  slow := (vert_columnInk b i).tSlow (fun _ => h.slow_sub _ _)
  stray := (vert_columnInk b i).stray h.stray_sub
  fit := by
    simp only [h.columnInk_eq, c_sub, ← playVol_apply, playVol_mount, h.trim.recovered]
    exact (h.toPair.compare range_small trim_zero).2 b i

end Script
end Micro

end

open Micro World

namespace Source

/-! ## Ink supply -/

section

variable [Scale]

variable [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release]

/-- Integrands, recovered as packets. -/
abbrev mV (x : Source) := recoverVol (x.m dry)
abbrev jV (x : Source) := recoverVol (x.j dry)
abbrev gV (x : Source) := recoverVol (x.g dry)

/-- At release, we have ink supply (for corrections based on released
integrands). Also rigorous analytic dependence — so we *can* feed
these corrections back. For later assembly we include here some other
properties of released solutions in narrow case. -/
class Scripts : Prop where
  m {x : Source} (hx : x.Good) : Script (x.m dry) AxisymmetricTransport.m
  j {x : Source} (hx : x.Good) : Script (x.j dry) bedJ
  g {x : Source} (hx : x.Good) : Script (x.g dry) bedG
  rig_m : RigOn mV {x | Good x}
  rig_j : RigOn jV {x | Good x}
  rig_g : RigOn gV {x | Good x}
  gr {x : Source} (hx : x.Good) : Attested .narrow (x.s dry).gr
  pressure {x : Source} (hx : x.Good) : (x.s dry).bore = (x.s dry).engine.dip

alias Good.script_m := Scripts.m
alias Good.script_j := Scripts.j
alias Good.script_g := Scripts.g
alias Good.gr := Scripts.gr
alias Good.pressure := Scripts.pressure

end

theorem scriptsStep : WStep
    (BedEst BedDustLaw SceneLaw SceneEngineLaw
      ElasticDrive.Flight BirthLaw Release.Law Spool.Law SceneRigLaw)
    (: Scripts) := by
  filter_upwards
  intros
  have f {x : Source} (hx : x.Good) := SceneEngineLaw.full hx.result.test
  have t {x : Source} (hx : x.Good) := ElasticDrive.Flight.tuned (f hx) dry
  have g {x : Source} (hx : x.Good) : Grating .narrow (x.s dry).gr := (t hx).input.gr
  refine {
    gr := fun hx => ⟨g hx, (t hx).programmed, (t hx).input.gr_real⟩
    pressure := fun hx => sub_eq_zero.mp ((ElasticDrive.Flight.same (f hx) dry).trans
      ((t hx).exact rfl))
    m := fun hx => ⟨hx.pair_m dry,
      fun b i => (hx.weld dry b i).scattered_m (g hx)⟩
    j := fun hx => ⟨hx.pair_j dry,
      fun b i => (hx.weld dry b i).scattered_j (g hx)⟩
    g := fun hx => ⟨hx.pair_g dry,
      fun b i => (hx.weld dry b i).scattered_g (g hx) (hx.okay b i)⟩
    rig_m := ?_
    rig_j := ?_
    rig_g := ?_
  }
  · intro _ d h
    refine disc_recoverVol ?_ (fun z hz => (Good.pair_m (h z hz) dry).trim)
    exact Disc.pi₂ fun b i => (rig_l dry b i d h).snd.snd
  · intro _ d h
    refine disc_recoverVol ?_ (fun z hz => (Good.pair_j (h z hz) dry).trim)
    exact Disc.pi₂ fun b i => Motion.disc_j (rig_l dry b i d h)
  · intro _ d h
    refine disc_recoverVol ?_ (fun z hz => (Good.pair_g (h z hz) dry).trim)
    refine Disc.pi₂ fun b i => ?_
    have y := Post.rig_Y b i dry (rig_sent b i d h)
      (fun z hz => Good.sent (h z hz) b i)
    exact Motion.disc_g (rig_l dry b i d h) y fun z hz => (Good.okay (h z hz) b i).small_Y dry

/-! ## Update -/

open VacuumFeedback
open scoped Pointwise

variable [Scale]

/-- The wall/vacuum shim input for discrepancies `m j g` on totals. -/
def shim (m j g : Skt) : Shore :=
  (fun | .inner => (-m, ContinuationToEmission.current m j, 0, 0)
       | .outer => 0, 0, red g)

section

variable [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release] (x : Source)

/-- The input corrections for the shim. -/
def shore : Shore :=
  shim (totalInk (x.mV - AxisymmetricTransport.m)) (totalInk (x.jV - bedJ)) (totalInk (x.gV - bedG))

/-- Microscopic area correction for a strip. Geometry from outside in, so
prefix minus total. -/
def areaInk (b : Block) (i : Strip) :=
  liftV (-(totalInk (x.mV - AxisymmetricTransport.m))) b i +
    columnInk (x.mV - AxisymmetricTransport.m) b i

/-- Raw pressure correction (for lanes; wall matching separately). -/
def pressInk (b : Block) (i : Strip) :=
  columnInk (x.gV - bedG) b i

variable [Meters]

/-- Source update: lane corrections, pressure shims, jet correction. -/
def update : Source :=
  (fun _ b i => ((playQ (veil (x.areaInk b i)), playQ (veil (x.pressInk b i))), 0),
    fun w => x.shore.inner (x.s w), fun w => x.shore.outer (x.s w),
    fun w => x.shore.jet (x.s w))

/-- The fixed point and its estimates (for use in `Bind`). -/
structure Closed (x : Source) : Prop where
  good : x.Good
  areaInk (b i) : Small b i (x.areaInk b i)
  pressInk (b i) : Small b i (x.pressInk b i)
  start : x.shore.DryStart
  sound : Shore.Sound .narrow x.shore (x.s dry)
  fixed : x = x.update

end

private theorem silent_current {m j : Skt} (hm : Silent m) (hj : Silent j) :
    Silent (ContinuationToEmission.current m j) :=
  ((hj.sub (hm.smul U)).mean.gz).sub (hm.dt.add (hm.dz.smul U)).pane

section

variable {m j g : Skt}

private theorem shim_dry (hm : Silent m) (hj : Silent j) (hg : Silent g) :
    (shim m j g).DryStart where
  dy
    | .inner => hm.neg
    | .outer => Silent.zero
  df
    | .inner => silent_current hm hj
    | .outer => Silent.zero
  p := by rintro (_ | _) <;> rfl
  w := by rintro (_ | _) <;> rfl
  ip := rfl
  jump := hg.red

private theorem shim_ad (hm : Pale .narrow m small) (hj : Pale .narrow j small)
    (hg : Pale .narrow g small) :
    Shore.Admissible .narrow (shim m j g) := by
  have z : Pale .narrow (0 : Skt) Shore.radius := Pale.zero.mono (Real.exp_pos _).le
  have lt : small ≤ Shore.radius := by tfast
  exact {
    dy := fun
      | .inner => hm.neg.mono lt
      | .outer => z
    df := fun
      | .inner => (pale_current hm hj).mono (by tfast)
      | .outer => z
    p := by rintro (_ | _) <;> exact z
    w := by rintro (_ | _) <;> exact z
    ip := z
    jump := hg.red.mono lt
  }

end

private theorem shim_disc {m j g : 𝓡 → Skt} (dm : Disc m) (dj : Disc j) (dg : Disc g) :
    Disc (fun z => shim (m z) (j z) (g z)) := by
  unfold shim
  apply Disc.prodMk
  · apply Disc.pi
    intro side
    cases side
    · exact dm.neg.prodMk ((ContinuationToEmission.disc_current dm dj).prodMk (Disc.const _))
    · exact Disc.const _
  · exact (Disc.const 0).prodMk (dg.cmap red)

private theorem good_mark
    {b i a c} (ha : Small b i a) (hc : Small b i c) :
    Scratch.Good .narrow (track b i)
      (emissionTimescale • ((playQ (veil a), playQ (veil c)), 0) : Scratch) := by
  have tiny : ‖emissionTimescale‖ * small ≤ scratchRadius := by tfast
  change Scratch.Good _ _ ((emissionTimescale • playQ (veil a),
    emissionTimescale • playQ (veil c)), emissionTimescale • 0)
  rw [smul_zero]
  exact {
    Y := ((ha.fit.veil_fit ha.slow).smul emissionTimescale).mono tiny
    p := ((hc.fit.veil_fit hc.slow).smul emissionTimescale).mono tiny
    sil_Y := (veil_silent ha.stray).playQ.smul emissionTimescale
    sil_p := (veil_silent hc.stray).playQ.smul emissionTimescale
    fz := TrackFit.zero.mono (Real.exp_pos _).le
    fa := TrackFit.zero.mono (Real.exp_pos _).le
    fm := TrackFit.zero.mono (Real.exp_pos _).le
    sil_z := TrigonometricField.Silent.zero
    sil_a := TrigonometricField.Silent.zero
    sil_m := TrigonometricField.Silent.zero
    dry _ := rfl
  }

section

variable [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release] [Scripts]

private theorem rig_shore : RigOn shore {x | Good x} := by
  intro f d h
  have dm := disc_totalInk ((Scripts.rig_m d h).sub (Disc.const AxisymmetricTransport.m))
  have dj := disc_totalInk ((Scripts.rig_j d h).sub (Disc.const bedJ))
  have dg := disc_totalInk ((Scripts.rig_g d h).sub (Disc.const bedG))
  unfold shore
  with_reducible exact shim_disc dm dj dg

private theorem rig_areaInk (b i) : RigOn (fun x => areaInk x b i) {x | Good x} := by
  intro f d h
  have s := (Scripts.rig_m d h).sub (Disc.const AxisymmetricTransport.m)
  unfold areaInk
  with_reducible
    exact (((disc_totalInk s).neg.cmap liftV).apply₂ b i).add (disc_columnInk s b i)

private theorem rig_pressInk (b i) : RigOn (fun x => pressInk x b i) {x | Good x} :=
  fun _ d h => disc_columnInk ((Scripts.rig_g d h).sub (Disc.const bedG)) b i

variable [NarrowOnly] {x : Source}

private theorem small_areaInk (hx : x.Good) (b i) : Small b i (x.areaInk b i) := by
  unfold areaInk
  with_reducible
    exact (small_lift hx.script_m.pale_totalInk.neg hx.script_m.silent_totalInk.neg b i).add
      (hx.script_m.small_columnInk b i)

private theorem small_pressInk (hx : x.Good) (b i) : Small b i (x.pressInk b i) :=
  hx.script_g.small_columnInk b i

private theorem dryStart (hx : x.Good) : x.shore.DryStart := by
  unfold shore
  with_reducible
    exact shim_dry hx.script_m.silent_totalInk hx.script_j.silent_totalInk hx.script_g.silent_totalInk

private theorem admissible (hx : x.Good) (w : World) : Shore.Admissible w.width x.shore := by
  rw [w.fits NarrowOnly.eq]
  unfold shore
  with_reducible
    exact shim_ad hx.script_m.pale_totalInk hx.script_j.pale_totalInk hx.script_g.pale_totalInk

variable [Meters] [ElasticDrive.Playbook] [SceneRule] [Release.Law]
  [SceneLaw] [BedEst] [ExteriorPotential.LowQual]
    [ExteriorPotential.WSharpAPI] [ExteriorPotential.API] [MetersLaw] [BedLaw]

-- Shim + release solution pointwise estimates.
private theorem works (hx : x.Good) : Shore.Works (fun _ => x.shore) x.scene :=
  Shore.works (admissible hx) hx.result.test

private theorem rig_update [SceneRigLaw] : RigOn (fun x => update x) {x | Good x} := by
  intro f d h
  have shim := Shore.disc (Disc.pi (fun _ : World => rig_shore d h)) (rig_scene d h)
    (fun z hz => admissible (h z hz)) (fun z hz => (h z hz).result.test)
  unfold update
  refine Disc.prodMk (.pi fun _ => .pi fun b => .pi fun i => ?_)
    (shim.inner.prodMk (shim.outer.prodMk shim.jet))
  have a := (veil_disc (rig_areaInk b i d h)).cmap playQ
  have c := (veil_disc (rig_pressInk b i d h)).cmap playQ
  with_reducible exact (a.prodMk c).prodMk (Disc.const _)

private theorem strict (hx : x.Good) : (emissionTimescale • x.update).Good := by
  have w := works hx
  refine {
    ip := w.inner.fits fun i => ((w.sound i).silence (dryStart hx)).1.smul emissionTimescale
    op := w.outer.fits fun i => ((w.sound i).silence (dryStart hx)).2.smul emissionTimescale
    jet := w.jet
    marks := ?_
  }
  intro u b i
  rw [u.fits NarrowOnly.eq]
  exact good_mark (small_areaInk hx b i) (small_pressInk hx b i)

/-- The final contraction. -/
theorem closes [SceneRigLaw] : ∃ x, Closed x := by
  have lt : ‖emissionTimescale⁻¹‖ < 1 := by tfast
  obtain ⟨x, hx, e, -⟩ := box.fixed_strict rig_update lt
    (fun _ hx => ⟨_, strict hx, inv_smul_smul₀ (cpowN_pos _).ne' _⟩)
  exact ⟨x, hx, small_areaInk hx, small_pressInk hx, dryStart hx, (works hx).sound .dry, e.symm⟩

end

end Source
end
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
