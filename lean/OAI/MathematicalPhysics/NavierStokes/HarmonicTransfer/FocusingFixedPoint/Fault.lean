module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.PressureAndForcing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.StabilityThroughTrial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
import OAI.Analysis.AsymptoticField.Scalar


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub, map_neg → c_neg,
  map_zero → c_zero

section Patch

/-!
We start with estimates on the trial as a cylinder solution (parts
of `Merit`). These are independent of the trial forcing bound.
-/

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet ThroughLayer ContinuationToEmission
open scoped FastPack
variable [Scale]

/-!
## Physical rates and LayerOK

At near distances patch demands only the physical unit frequencies,
so the memory cap suffices (including hot spots). Far away one is
off the grating, so recover plain rates and then play.
-/

open Set

abbrev physical := win.tile.physS.qSlab

abbrev qScale := scalePowerNorm (-0.002)

def patchBase (x : TZYQ) : Set TZYQ :=
  let d := {v | ‖v‖ ≤ width x.1.1.1 x.1.1.2}
  ((d ×ˢ d) ×ˢ yBand.tile.cap) ×ˢ {v | ‖v‖ ≤ qScale}

theorem patch_map (x) :
    MapsTo stageDeck.base (patch x) (patchBase (stageDeck.base x)) :=
  fun _ h => ⟨⟨h.1.1.1.1, h.1.2⟩, h.2⟩

section

variable {x : TZYQ}

theorem patch_near (h : ¬farZ x.1.1.2) :
    patchBase x ⊆ chart.thin qScale := by
  have hw : width x.1.1.1 x.1.1.2 ≤ ‖K‖⁻¹ := by
    rw [width, ite_eq_right h]
    exact physK_le
  intro v hv
  exact ⟨⟨⟨le_trans hv.1.1.1 hw, le_trans hv.1.1.2 hw⟩, hv.1.2⟩, hv.2⟩

theorem patch_plain (hx : x ∈ win.slab.qSlab.dom) :
    patchBase x ⊆ chart.dirQ x := by
  have hw : width x.1.1.1 x.1.1.2 ≤ (chart.τ x.1.1.1)⁻¹ := by
    unfold width
    split
    · apply max_le
      · exact physK_le.trans (by trop [])
      · trop [duration_bounds hx.1.1.1]
    · exact physK_le.trans (by trop [])
  have hz := hw.trans ((inv_le_inv₀ (chart.τ_pos _) (chart.ζ_pos _)).mpr (chart.ζ_le_τ x.1.1))
  intro v hv
  have q : qScale ≤ chart.B⁻¹ := by
    change qScale ≤ ‖B‖⁻¹
    trop []
  exact ⟨⟨⟨le_trans hv.1.1.1 hw, le_trans hv.1.1.2 hz⟩, hv.1.2⟩, le_trans hv.2 q⟩

variable [Theory] {f : Lanelet} {A : ℝ} {a : Atlas}

theorem patch_jet (h : Pays (chart.key a x) f A) (i) :
    JetBound (patchBase x) (f i) x A := by
  have hx : x ∈ win.slab.qSlab.dom := h.mem
  by_cases hz : farZ x.1.1.2
  · have ha := h.afar (by
      rw [chart_bar]
      change ‖P‖ * duration x.1.1.1 < _
      unfold farZ at hz
      trop [duration_bounds hx.1.1.1, hz])
    refine ((ha.cjet (chart.dirQ_zero x) i).mono ?_).mono_set (patch_plain hx)
    split
    · exact le_rfl
    · exact h.nonneg
  · have hs : qScale * ‖P‖ * duration x.1.1.1 ≤ ‖K‖⁻¹ := by
      trop [duration_bounds hx.1.1.1]
    have j := (h.sees i).cjet_cap hx.2 (by trop []) hs
    exact (j.mono (mul_le_of_le_one_right h.nonneg (LWeight.le _ _))).mono_set (patch_near hz)

theorem played_jet {v} (hv : v ∈ physical.dom)
    (h : Pays (chart.key a (stageDeck.base v)) f A) :
    JetBound (patch v) (play f) v A := by
  exact stageDeck.playJet (patch_map v)
    (fun _ hw => le_trans hw.1.1.1.2 pcap_one) (fun _ hw => le_trans hw.1.1.2 pcap_one)
    hv (patch_jet h)

end

theorem played_turns (f : Lanelet) : Turns (play f) :=
  (stageDeck.play_trig (v := ((((0, 1), 0), 0), 0)) rfl rfl rfl f).turn (by simp)

theorem played_rest [Layout] [LayoutBounds] (b i) {x} (hx : x ∈ physical.dom) :
    play (rest b i) x = design b i x.2 := by
  rw [(sole_rest b i).single, play, Deck.play_single, Deck.voice_zero,
    TrigonometricField.pull_apply _ _ hx, rest_apply _ _ (stageDeck.dom hx)]
  rfl

/-!
## Bond reports before playing

Here are the surface and interior bounds in packets. We also turn the
vacuum quiet class and estimates into inputs to gauge construction.
-/

abbrev Symbol (f : Sea) := Gauge.Symbol .pre f (cost 0.002)

theorem symbol {f : Sea} (hr : IsSelfAdjoint f)
    (h : ∀ x ∈ win.slab.dom, Pays (chart.box x) f roof) :
    Symbol f := by
  have focus (t) : Segment.pre.Focusing t := Or.inl rfl
  have q := quiet hr h
  refine Gauge.Symbol.of_low ?_ hr q.low (fun i => ?_) (fun i => ?_)
  · exact (Packet.norm_le fun i _ hx => (h _ hx).norm i).trans (by trop [])
  · refine (q.t i).mono (fun _ _ => (chart.τ_pos _).le) (fun x hx => ?_)
    rw [Segment.tFreq, ite_eq_left (focus _), τ_rule, duration, chart_S hx.1]
  · refine (q.z i).mono (fun _ _ => (chart.ζ_pos _).le) (fun x hx => ?_)
    rw [Segment.zFreq, ite_eq_left (focus _), Rectangle.ζ, chart_Z, chart_S hx.1]

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]
variable [PadPopBounds] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

namespace Bond

variable {w : Wind} {p : ProfileData} (z : Bond w p)
include z

omit [PadPopBounds] in
theorem surface {x} (hx : x ∈ win.slab.dom) : p.Surface x where
  wall j := by
    cases j <;> simp only [ProfileData.wall, Wall.mk]
    · pay z.X hx
    · pay z.N hx
    · pay z.J hx
    · pay z.G hx
    · pay z.pressure hx .inner
    · pay Pays.zero hx
  X := (z.X hx).mono (by trop [])
  ip := (z.pressure_change hx).mono (by trop [])

section

variable (b : Block) (i : Strip) {x} (hx : x ∈ tileQ.dom)
include hx

omit [PadPopBounds] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem field_size (j) :
    Pays (memBox b i x) (p.field j b i) roof := by
  have free := Pays.zero (k := memBox b i x) (b := tileQ) (by exact hx)
  cases j <;> simp only [ProfileData.field]
  · pay z.u b i hx
  · pay z.v b i hx
  · refine free.mono ?_
    trop []
  · pay z.m b i hx
  · pay undouble (z.Y2 b i hx)
  · pay z.wx b i hx
  · pay z.wa b i hx
  · refine free.mono ?_
    trop []
  · pay z.k b i hx
  · pay z.anchor.weight b i hx

omit [PadPopBounds] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem interior : p.Interior w.ground b i x where
  field := z.field_size b i hx
  dm := (z.dm b i hx).mono (by trop [])
  du := (z.du_due b i hx).mono (by trop [duration_bounds hx.1.1.1])
  v := (z.v b i hx).mono (by trop [duration_bounds hx.1.1.1])
  wx := (z.wx b i hx).mono (by trop [])
  wa := (z.dwa b i hx).mono (by trop [])

end

section

omit [PadPopBounds]

theorem flat (R e) : Normal e ((p.state R).wall.flat p.base e) := by
  rw [Wall.flat, p.wall_y, p.wall_f]
  exact (z.normal e).cvt (z.shape e)

private theorem rise (R e) : Symbol ((p.state R).wall.rise p.base e) := by
  rw [Wall.rise, p.wall_y, p.wall_f]
  refine symbol ?_ fun x hx => ?_
  · exact IsSelfAdjoint.add ((((z.normal e).qualitative (z.shape e)).intVel e _).real)
      ((z.incident e).incInt _).real
  · exact (((z.normal e).intVel (z.shape e) hx _).add
      ((z.inc_cost e hx).incInt _)).mono (by trop [])

private theorem out (R) : Symbol
    (ExteriorPotential.flatPotOut ((p.state R).wall.flat p.base .outer)) := by
  have a := z.shape .outer
  have b := z.normal .outer
  rw [Wall.flat, p.wall_y, p.wall_f, eq_sub_iff_add_eq.mpr
    (ExteriorPotential.potOut_eq _ _).symm]
  refine symbol ?_ fun x hx => ?_
  · exact IsSelfAdjoint.sub (b.qualitative a).potOut.real ((b.qualitative a).intVel _ _).real
  · pay (b.potOut a hx rfl).sub (b.intVel a hx _)

theorem gauge (R : Sea) (h : Gauge.Symbol .pre R (cost 2)) :
    Gauge.Ask .pre (p.state R).wall p.base where
  y e := by
    change Symbol ((p.state R).wall.y p.base e)
    rw [p.wall_y]
    exact symbol (z.shape e).real fun _ hx => ((z.shape e).paid hx).mono (by trop [])
  bern e := by
    change Symbol ((p.state R).wall.bern p.base e)
    rw [Wall.bern, p.wall_y, p.wall_f]
    exact symbol (z.clear_bern e) fun _ hx => (z.bern hx e).mono (by trop [])
  pot e := by
    change Symbol ((p.state R).wall.pot p.base e)
    rw [Wall.pot, p.wall_y, p.wall_f]
    exact symbol (z.clear_ψ e) fun _ hx => (z.pot hx e).mono (by trop [])
  rise e := z.rise R e
  flat e := symbol (z.flat R e).real fun _ hx => ((z.flat R e).paid hx).mono (by trop [])
  out := z.out R
  G := symbol (z.pair.G.real true (t := 0) (by simp)) fun _ hx => (z.G hx).mono (by trop [])
  R := h

end

/-! ### After playing -/

variable (R : Sea)

section

omit [PadPopBounds] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

theorem played_k (b i) {x} (hx : x ∈ physical.dom) :
    0 < cre (play (p.k b i) x) := by
  apply cre_unit_pos
  have h := (played_jet hx (z.k_sub b i (stageDeck.dom hx))).norm
  rw [c_sub, play, stageDeck.play_one,
    TrigonometricField.sub_apply, TrigonometricField.one_apply] at h
  exact h.trans_lt thin_lt

theorem layer : (p.state R).LayerOK where
  real j b i := stageDeck.play_real ((z.pair.field b i j).real true (t := 0) (by simp))
  turns _ _ _ := played_turns _
  size j b i :=
    stageDeck.norm_play_le _ |>.trans
      (Packet.norm_le fun l _ hx => (z.field_size b i hx j).norm l)
  detuned b i _ := p.state_noDrift R b i
  positive b i _ hx := z.played_k b i hx
  far b i _ _ _ := by
    rw [p.state_noDrift, p.state_noWq]
    exact ⟨rfl, rfl⟩

theorem before : (p.state R).Before where
  w := p.state_noDrift R
  glide b i x hx := by
    have hv := stageDeck.dom hx
    have ht : duration (stageDeck.base x).1.1.1 = ‖Frame.t x‖ :=
      chart_S hv.1.1.1
    rw [← ht]
    constructor
    · refine (played_jet hx (z.ferry b i hv)).congr ?_
      filter_upwards [physical.isOpen.mem_nhds hx] with v h
      rw [c_sub, TrigonometricField.sub_apply, played_rest b i h]
      rfl
    · exact (played_jet hx (z.v b i hv)).mono (by trop [])

theorem rate : (p.state R).LayerRate where
  field j b i _ hx := played_jet hx (z.field_size b i (stageDeck.dom hx) j)
  glide b i x hx := by
    have ht : ‖emissionTimescale‖ ≤ ‖Frame.t x‖ := norm_time_ge hx.1.1.1.1.1
    have h := (z.before R).glide b i x hx
    rw [max_eq_right ht]
    have hl : Real.exp (-11) / ‖Frame.t x‖ ≤ loose / ‖Frame.t x‖ := by trop [ht]
    exact ⟨h.1.mono hl, h.2.mono hl⟩

end

omit [PadPopBounds] in
theorem merit : Merit p where
  layer := z.layer
  rate := z.rate
  before := z.before
  gauge := z.gauge
  flat R e _ := (z.flat R e).paid
  flat_inner R _ hx := ((z.flat R _).balanced hx).inner rfl
  flat_pane R e _ hx := ((z.flat R e).balanced hx).pane

end Bond

end HarmonicTransfer.FocusingFixedPoint

end Patch

/-!
## Mechanics in packets and after playing

Despite defining the state in two representations, our mechanics
is purely algebraic: formulas are identical because playing
is an algebra morphism commuting with differential and vertical
operators. We also verify here the identities imposed identically
in our parametrization (angular momentum and unit thread law).

For the layer residuals, `fault*` are convenient expressions in
packet form; the lemmas beginning with `res` identify them after
playing. These residuals in free-transport form give the direct
translation from our fixed point equations.
-/

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

open ContinuationToEmission

section

variable (f g : Lanelet)

theorem play_mul : play (f * g) = play f * play g := stageDeck.play_mul ..

theorem play_one : play 1 = 1 := stageDeck.play_one

theorem play_two : play 2 = 2 := map_ofNat stageDeck.playAlg _

theorem play_pow (n) : play (f ^ n) = play f ^ n := stageDeck.play_pow ..

theorem play_dt : play (dt f) = TrigonometricField.dt (play f) := by
  apply stageDeck.play_pd <;> rfl

theorem play_dz : play (dz f) = TrigonometricField.dz (play f) := by
  apply stageDeck.play_pd <;> rfl

theorem play_da : play (da f) = Motion.da (play f) := by
  apply stageDeck.play_da <;> rfl

theorem play_inject (s : Sea) (b i) :
    play (inject s) = liftF (win.tile.deckS.play s) b i := by
  rw [← Tile.play_liftV, Tile.playV_apply, liftV_apply]
  rfl

theorem play_mount (s : Bulk) (b i) :
    play (mount s b i) = mountF (win.tile.playV s) b i :=
  congrArg (fun f => f b i) (win.tile.play_mount s)

end

section mechanics

variable [Vacuum]

namespace ProfileData

variable (p : ProfileData) (R : Sea) (b : Block) (i : Strip)
local notation "C" => p.state R
local notation "L" => State.motion C b i
local notation "S'" => State.thread C b i

private theorem play_u : play (p.u b i) = (L).u := rfl
private theorem play_v : play (p.v b i) = (L).v := rfl
private theorem play_m : play (p.m b i) = (L).m := rfl
private theorem play_Y : play (p.Y b i) = (C).Y b i := rfl
private theorem play_wx : play (p.wx b i) = (S').wx := rfl
private theorem play_wa : play (p.wa b i) = (S').wa := rfl
private theorem play_k : play (p.k b i) = (S').k := rfl
private theorem play_weight : play (p.weight b i) = (C).weight b i := rfl

theorem play_D (f) :
    play (p.D b i f) = (L).D (play f) := by
  simp only [D, Motion.D, state_noDrift, zero_mul, add_zero, c_add, play_dt,
    play_mul, play_dz, play_da, p.play_u R, p.play_v R]

theorem play_along (f) :
    play (p.along b i f) = ContinuationToEmission.along S' (play f) := by
  simp only [along, ContinuationToEmission.along, state_noWq, zero_mul, add_zero, c_add,
    play_mul, play_dz, play_da, p.play_wx R, p.play_wa R]

section

variable (h : IsUnit (2 * p.Y b i))
include h

theorem play_inv :
    play (p.inv b i) = Ring.inverse (2 * (C).Y b i) := by
  have e : play (p.inv b i) = Ring.inverse (play (2 * p.Y b i)) := stageDeck.play_inverse h
  simpa only [play_mul, play_two, p.play_Y R] using e

private theorem play_square :
    play (p.square b i) = ContinuationToEmission.square S' ((C).Y b i) := by
  simp only [square, slope, ContinuationToEmission.square,
    c_add, play_mul, play_pow, play_two, p.play_inv R b i h,
    p.play_along R, p.play_Y R, p.play_wx R, p.play_wa R]

private theorem play_force :
    (play (p.forceR b i), play (p.forceZ b i), play (p.forceA b i)) =
      force S' ((C).Y b i) ((C).weight b i) := by
  simp only [forceR, forceZ, forceA, slope, force, play_mul, c_sub, c_add,
    play_pow, play_two, p.play_inv R b i h, p.play_along R, p.play_Y R,
    p.play_weight R, p.play_k R, p.play_wx R, p.play_wa R]

private theorem play_net :
    play (p.net b i) = ContinuationToEmission.net L S' ((C).Y b i) ((C).weight b i) := by
  simp only [net, ContinuationToEmission.net, Motion.rr, c_sub, play_mul, play_pow,
    p.play_D R, p.play_Y R, p.play_v R, p.play_inv R b i h,
    ← p.play_force R b i h]

theorem momentum :
    2 * (C).Y b i * (L).v = play (p.l b i) := by
  have e : 2 * p.Y b i * p.v b i = p.l b i := by
    simp only [v, mul_comm (p.l b i), ← mul_assoc, inv, Ring.mul_inverse_cancel _ h, one_mul]
  simpa only [play_mul, play_two, p.play_Y R, p.play_v R] using congrArg play e

theorem stress_unit (u : p.square b i * p.k b i ^ 2 = 1) :
    ((C).stressRes b i).k = 0 := by
  change ContinuationToEmission.square S' ((C).Y b i) * (S').k ^ 2 - 1 = 0
  have e := congrArg play u
  simp only [play_mul, play_pow, play_one, p.play_square R b i h, p.play_k R] at e
  exact sub_eq_zero.mpr e

end

theorem wq : ((C).stressRes b i).wq = 0 := by
  change (L).D (S').wq - ContinuationToEmission.along S' (L).w = 0
  simp only [Motion.D, ContinuationToEmission.along, state_noWq,
    state_noDrift, c_zero, mul_zero, add_zero, sub_self]

section

variable (h : ∀ b i, IsUnit (2 * p.Y b i))
include h

theorem play_g :
    win.tile.playV p.g = (C).g := by
  funext b i
  change play (p.g b i) = _
  simp only [g, c_neg, play_mul, p.play_m R, p.play_net R _ _ (h b i)]
  rfl

theorem play_pz :
    play (p.pz b i) = (C).pz b i := by
  simp only [pz, c_add, play_dz, play_mount, play_g p R h, play_inject _ b i]
  rfl

theorem play_pa :
    play (p.pa b i) = (C).pa b i := by
  simp only [pa, c_add, play_da, play_mount, play_g p R h, play_inject _ b i]
  rfl

theorem moments : (C).Moments where
  N := win.tile.play_totalV p.m
  J := by
    have m : win.tile.playV (p.m * p.u) = (C).j :=
      funext fun _ => funext fun _ => play_mul _ _
    exact (win.tile.play_totalV _).trans (congrArg totalF m)
  G := (win.tile.play_totalV _).trans (congrArg totalF (p.play_g R h))

end

theorem area : (C).Y = ContinuationToEmission.area (p.y .outer) (C).m := by
  change win.tile.playV p.Y = ContinuationToEmission.area (p.y .outer) (win.tile.playV p.m)
  have i : p.y .inner = p.y .outer - totalV p.m := rfl
  simp only [Y, ContinuationToEmission.area, c_add, Tile.play_liftV, Tile.play_mount,
    i, c_sub, Tile.play_totalV]

/-!
### Packet faults and their played images

* `faultM` continuity,
* `faultX`, `faultA` for thread components wx, wa,
* `faultU`, `faultL` for momentum components u, l.

(No q drift, no q thread component.)
-/

def faultM :=
  dt (p.m b i) + dz (p.m b i * p.u b i) + da (p.m b i * p.v b i)

variable [Layout] [LayoutBounds]

def faultX :=
  free b i (p.wx b i) - p.kickX b i

def faultA :=
  free b i (p.wa b i) - p.kickA b i

def faultU :=
  free b i (p.u b i) - p.kickU b i

def faultL :=
  free b i (p.l b i) - p.kickL b i

theorem res_wx :
    ((C).stressRes b i).wx = play (p.faultX b i) := by
  simp only [faultX, kickX, sub_sub_eq_add_sub, free_plus, c_sub, p.play_D R,
    p.play_along R, p.play_wx R, p.play_u R]
  rfl

theorem res_wa :
    ((C).stressRes b i).wa = play (p.faultA b i) := by
  simp only [faultA, kickA, sub_sub_eq_add_sub, free_plus, c_sub, p.play_D R,
    p.play_along R, p.play_wa R, p.play_v R]
  rfl

variable (h : ∀ b i, IsUnit (2 * p.Y b i))
include h

theorem res :
    (C).res b i = (play (p.faultU b i), play (p.faultL b i), play (p.faultM b i)) := by
  -- First combine free and advective derivative, then play the formulas.
  simp only [faultU, faultL, kickU, kickL, sub_sub_eq_add_sub, ← add_assoc, free_plus]
  simp only [faultM, State.res, ContinuationToEmission.residual,
    p.state_noDrift, mul_zero, c_zero, add_zero, Motion.j,
    p.momentum R _ _ (h b i), ← p.play_force R _ _ (h b i), c_sub, c_add, play_mul,
    p.play_D R, p.play_net R _ _ (h b i), p.play_pz R _ _ h, p.play_pa R _ _ h,
    play_dt, play_dz, play_da, p.play_Y R, p.play_u R, p.play_v R, p.play_m R]

end ProfileData

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [NominalLaw] [NomFacts] [Theory]

namespace Bond

variable {w : Wind} {p : ProfileData} (z : Bond w p)
include z

theorem unit_Y (b i) : IsUnit (2 * p.Y b i) :=
  near_unit (z.Y_norm b i)

variable [ExRad]

omit [ExRad] in
theorem valid (R) : (p.state R).Valid p.base where
  wall e := by rw [p.wall_y]; exact (z.shape e).valid
  layer b i := by
    rw [← ProfileData.play_Y, ← play_two, ← play_mul, ← play_one, ← c_sub]
    exact (stageDeck.norm_play_le _).trans
      ((Packet.norm_le fun l _ hx => (z.Y b i hx).norm l).trans (by trop []))

variable [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

theorem mark [ExteriorPotential.SliceAPI] : p.Mark w.ground where
  toMerit := z.merit
  field j := Stable.real_bulk (fun b i => z.pair.field b i j) true (t := 0) (by simp)
  wall := funext fun j => (z.pair.wall j).real true (t := 0) (by simp)
  valid := z.valid
  moments R := p.moments R z.unit_Y
  area := p.area
  momentum R b i := p.momentum R b i (z.unit_Y b i)
  unit R b i := p.stress_unit R b i (z.unit_Y b i) (z.k_unit b i)
  surface := z.surface
  interior := z.interior

end Bond

end mechanics

/-!
## Transfer across a fault cutoff

The shadows are exact packet identities: faults of all differential
equations are multiplied by the cutoff. We show this suffices for
all the conditional and exact statements of Transfer, and derive the
shadows themselves from fixed point algebra.
-/

theorem cut_sole : Sole cut := .single_zero _

theorem cut_red (f : Sea) :
    red (cut * f) = cut * red f := by
  rw [red_scalar cut_sole, dz_cut, zero_mul, add_zero]

theorem cut_mul_zero (f : Sea) :
    Packet.Sync joinᶜ (cut * f) (0 : Sea) := by
  rw [← zero_mul f]
  exact cut_zero.mul .refl

theorem mask_zero : Packet.Sync joinᶜ mask (0 : Lanelet) := by
  have h : Packet.Sync joinᶜ mask (inject 0) :=
    cut_zero.liftY.liftQ
  rwa [c_zero] at h

private theorem pushed_cut :
    TrigonometricField.Sync joinᶜ (win.tile.deckS.play cut)
      (0 : TrigonometricField win.tile.physS) := by
  have h := cut_zero.playS
  rwa [c_zero] at h

private theorem pushed_mask :
    TrigonometricField.Sync joinᶜ (play mask) (0 : TrigonometricField physical) := by
  have h := mask_zero.playQ
  rw [c_zero] at h
  exact h

private theorem masked_zero {f g : TrigonometricField physical} (h : g = play mask * f) :
    TrigonometricField.Sync joinᶜ g (0 : TrigonometricField physical) := by
  rw [h, ← zero_mul f]
  exact pushed_mask.mul .refl

variable {s : Set TZ}

private theorem phys_mem {x : TZ} (hx : x ∈ win.slab.dom) (θ : 𝓡) :
    ((x, θ), 0) ∈ win.tile.physS.dom :=
  ⟨⟨⟨hx.1, trivial⟩, trivial⟩, trivial⟩

private theorem cut_invisible {f : Sea} (h : Invisible (s ∩ Prod.fst ⁻¹' join) f) :
    Invisible s (cut * f) := by
  intro x hx hs θ
  rw [Deck.play_mul, TrigonometricField.mul_apply]
  by_cases j : x.1 ∈ join
  · rw [h x hx ⟨hs, j⟩, mul_zero]
  · rw [pushed_cut _ (phys_mem hx θ) (phys_mem hx θ) j, TrigonometricField.zero_apply, zero_mul]

private theorem masked_hidden {f g : StripFld win.tile} (h : g = play mask * f)
    (hf : Hidden (s ∩ Prod.fst ⁻¹' join) f) :
    Hidden s g := by
  intro x hx hs θ y hy q hq
  rw [h, TrigonometricField.mul_apply]
  by_cases j : x.1 ∈ join
  · rw [hf x hx ⟨hs, j⟩ θ y hy q hq, mul_zero]
  · have m : ((((x, θ), 0), y), q) ∈ physical.dom :=
      ⟨⟨phys_mem hx θ, hy⟩, hq⟩
    rw [pushed_mask _ m m j, TrigonometricField.zero_apply, zero_mul]

private theorem invisible_zero : Invisible s (0 : Sea) := by
  intro x _ _ θ
  rw [c_zero]
  rfl

private theorem hidden_zero : Hidden s (0 : StripFld win.tile) :=
  fun _ _ _ _ _ _ _ _ => rfl

variable [Layout] [LayoutBounds] [Vacuum]

/-- Defects respected up to cutoff. -/
structure Shadows (p q : ProfileData) : Prop where
  gap : q.gap = cut * p.gap
  axial (b i) : q.faultU b i = mask * p.faultU b i
  angular (b i) : q.faultL b i = mask * p.faultL b i
  mass (b i) : q.faultM b i = mask * p.faultM b i
  wx (b i) : q.faultX b i = mask * p.faultX b i
  wa (b i) : q.faultA b i = mask * p.faultA b i

structure FittedPair (p q : ProfileData) : Prop extends Shadows p q where
  unit_old : ∀ b i, IsUnit (2 * p.Y b i)
  unit_new : ∀ b i, IsUnit (2 * q.Y b i)
  fit : q.Fit

namespace FittedPair

variable {p q : ProfileData} (h : FittedPair p q) (R : Sea)
local notation "A₀" => p.state R
local notation "B₀" => q.state (cut * R)
include h

private theorem step (b i) :
    (((B₀).res b i).1 = play mask * ((A₀).res b i).1) ∧
    (((B₀).res b i).2.1 = play mask * ((A₀).res b i).2.1) ∧
    (((B₀).res b i).2.2 = play mask * ((A₀).res b i).2.2) := by
  simp only [q.res _ b i h.unit_new, p.res _ b i h.unit_old, h.axial, h.angular, h.mass,
    play_mul, and_self]

private theorem step_wx (b i) :
    ((B₀).stressRes b i).wx = play mask * ((A₀).stressRes b i).wx := by
  simp only [q.res_wx, p.res_wx, h.wx, play_mul]

private theorem step_wa (b i) :
    ((B₀).stressRes b i).wa = play mask * ((A₀).stressRes b i).wa := by
  simp only [q.res_wa, p.res_wa, h.wa, play_mul]

theorem region (o : (A₀).Local p.base (s ∩ Prod.fst ⁻¹' join)) :
    (B₀).Local q.base s where
  R := cut_invisible o.R
  pz := by rw [q.state_pressure, sub_self, c_zero]; exact invisible_zero
  pa := by rw [q.state_pressure, sub_self, c_zero]; exact invisible_zero
  axial b i := masked_hidden (h.step R b i).1 (o.axial b i)
  angular b i := masked_hidden (h.step R b i).2.1 (o.angular b i)
  mass b i := masked_hidden (h.step R b i).2.2 (o.mass b i)
  wx b i := masked_hidden (h.step_wx R b i) (o.wx b i)
  wa b i := masked_hidden (h.step_wa R b i) (o.wa b i)
  wq b i := by rw [q.wq]; exact hidden_zero
  unit b i := by rw [h.fit.unit]; exact hidden_zero
  quiet b i := by rw [q.state_noDrift]; exact fun _ _ _ _ _ _ _ _ _ => rfl

theorem exact_new : (B₀).Exact q.base joinᶜ where
  R := cut_mul_zero R
  inner := .of_eq (q.state_pressure _)
  axial b i := masked_zero (h.step R b i).1
  angular b i := masked_zero (h.step R b i).2.1
  mass b i := masked_zero (h.step R b i).2.2
  wx b i := masked_zero (h.step_wx R b i)
  wa b i := masked_zero (h.step_wa R b i)
  wq b i := .of_eq (q.wq _ b i)
  unit b i := .of_eq (h.fit.unit _ b i)

theorem conforms (g : Packet.Sync join p.gap (red R)) : (B₀).Conforms q.base where
  valid := h.fit.valid _
  moments := h.fit.moments _
  Y := by rw [q.wall_y]; exact h.fit.area _
  gap := by
    rw [q.state_gap, h.gap]
    change _ = red (cut * R)
    rw [cut_red]
    apply Sync.eq_of_univ
    rw [← Set.union_compl_self join]
    exact (Sync.refl.mul g).union ((cut_mul_zero _).left (cut_mul_zero _).symm)

end FittedPair

/-! ### Algebraic consequence of the fixed point -/

variable [Nominal] [Green]

/-- Fixed point and the exact transport and column laws at it. -/
structure Fired (w : Wind) (d : Drive) : Prop where
  fixed : w.update d = d
  column : elastic (green d.1) = d.1
  start (j b i) :
    free b i (w.startSeed j b i) = mask * free b i (w.β j b i)
  lane (j b i) :
    free b i (d.ride j b i) = d.2 j b i

namespace Fired

variable {w : Wind} {d : Drive} (h : Fired w d)
include h

open ProfileData
local notation "q₁" => w.preview d

theorem gap : (q₁).gap = cut * w.old.gap := by
  have e : d.1 = elastic (green d.1) - (q₁).gap - cut * (elastic 0 - w.old.gap) :=
    congrArg Prod.fst h.fixed.symm
  rw [h.column, c_zero, zero_sub, mul_neg, sub_neg_eq_add] at e
  exact add_left_cancel ((sub_add_cancel d.1 _).trans e)

variable (b : Block) (i : Strip)

theorem increment (j) :
    free b i (d.ride j b i) =
      (w.fire q₁).2 j b i - mask * (w.fire w.old).2 j b i := by
  rw [h.lane]
  exact congrArg (fun d => d.2 j b i) h.fixed.symm

-- Generic component: field with baseline n, launched and driven as
-- prescribed; fire is kick minus free baseline derivative.
private theorem carry (s : SeedVar) (j : Push) (n : Lanelet) (kick : ProfileData → Bulk)
    (a : w.old.seed s b i = n + w.β s b i)
    (a' : (q₁).seed s b i = n + (w.startSeed s b i + d.ride j b i))
    (e : ∀ p, kick p b i - free b i n = (w.fire p).2 j b i) :
    free b i ((q₁).seed s b i) - kick q₁ b i =
      mask * (free b i (w.old.seed s b i) - kick w.old b i) := by
  simp only [a, a', c_add, h.start, h.increment, ← e, mul_sub, mul_add]
  abel

end Fired

section
omit [Vacuum] [Nominal] [Green]

private theorem free_one (b : Block) (i : Strip) : free b i 1 = 0 := by
  simp only [free_eq, pd_one, mul_zero, add_zero]

variable (b : Block) (i : Strip)

private theorem free_flux (f) :
    free b i f = dt f + dz (f * rest b i) := by
  simp only [free_eq, mul_comm f, pd_mul, dz_rest, zero_mul, zero_add]

private theorem free_dz (f) :
    free b i (dz f) = dz (free b i f) := by
  simp only [free_eq, c_add, pd_mul, dz_rest, zero_mul, zero_add]
  exact congrArg (· + _) (pd_comm ..)

private theorem free_da (f) :
    free b i (da f) = da (free b i f) := by
  simp only [free_eq, c_add, da_mul, da_rest, zero_mul, zero_add, pd_da]

end

variable [Challenge] [KPop] [DPop] [PadPop] [NominalLaw]
  {w : Wind} {d : Drive} (b : Block) (i : Strip)

omit [Green] in
private theorem ground_mass (hw : w.Good) :
    dt (w.ground b i) + dz (w.ground b i * nominal.u b i) = 0 := by
  have m : w.ground b i = nominal.m b i + w.boost b i := rfl
  simp only [m, add_mul, c_add]
  exact (add_add_add_comm ..).trans
    (by rw [NominalLaw.law.continuity, hw.continuity, zero_add])

-- Continuity in free-transport form on deviation from ground.
omit [Green] in
private theorem continuity_fault (hw : w.Good) (p : ProfileData) :
    p.faultM b i =
      free b i (p.m b i - w.ground b i) +
        dz ((w.fire p).2 .fluxZ b i) + da ((w.fire p).2 .fluxA b i) := by
  have m : dt (w.ground b i) = -dz (w.ground b i * nominal.u b i) :=
    eq_neg_of_add_eq_zero_left (ground_mass b i hw)
  have eq : (w.fire p).2 .fluxZ b i = w.drift p b i := rfl
  refine congrArg (· + da (p.m b i * p.v b i)) ?_
  simp only [free_flux, c_sub, m, eq, Wind.drift, mul_sub]
  abel

open ProfileData in
theorem Fired.shadows (h : Fired w d) (hw : w.Good) :
    Shadows w.old (w.preview d) where
  gap := h.gap
  axial b i := h.carry b i .u .u (nominal.u b i) kickU rfl rfl (fun _ => rfl)
  angular b i := h.carry b i .l .l 0 kickL rfl (zero_add _).symm
    (fun _ => by simp only [c_zero, sub_zero]; rfl)
  wx b i := h.carry b i .wx .wx 0 kickX rfl (zero_add _).symm
    (fun _ => by simp only [c_zero, sub_zero]; rfl)
  wa b i := h.carry b i .wa .wa 1 kickA rfl rfl
    (fun _ => by simp only [free_one, sub_zero]; rfl)
  mass b i := by
    have a : (w.preview d).m b i = w.ground b i +
        (w.startSeed .m b i - dz (d.ride .fluxZ b i) - da (d.ride .fluxA b i)) := rfl
    have p : w.old.m b i = w.ground b i + w.β .m b i := rfl
    have ma : da mask = 0 := by
      rw [mask, ← vert_inject.da, cut_sole.da_eq, c_zero]
    -- Write continuity in terms of fluxes. Free derivative commutes
    -- with negative divergence; its action on flux primitives gives
    -- a difference of fluxes as in "increment". The new flux cancels;
    -- mask commutes with divergence so the old terms all fit.
    simp only [continuity_fault b i hw, a, p, add_sub_cancel_left, c_sub, h.start,
      free_dz, free_da, h.increment]
    simp only [pd_mul, da_mul, dz_mask, ma, zero_mul, mul_add]
    abel

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
