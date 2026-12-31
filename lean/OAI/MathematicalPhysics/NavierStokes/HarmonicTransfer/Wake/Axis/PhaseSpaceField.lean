module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Hold
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Axis.CharacteristicPaths
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Base
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.DirectSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DampingInCompactSpeedTransport
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wake.Axis
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

/-!
## Extending by zero before the time tile
-/

section
variable {x : Site}

/-- The chart extends the usual tile on the past side. -/
lemma tileMem (hx : x ∈ fatTile.dom) : x ∈ chart :=
  ⟨timeMem hx.1.1.1.1, hx.1.1.2, hx.1.2⟩

lemma memTile (hx : x ∈ chart) (ht : t x ∈ timeTile.dom) : x ∈ fatTile.dom :=
  ⟨⟨⟨⟨ht, trivial⟩, hx.layer⟩, hx.speed⟩, trivial⟩

lemma not_tile (hx : x ∈ chart) (ht : x ∉ fatTile.dom) : t x < Time.start :=
  lt_of_not_ge fun h => ht (memTile hx (in_time hx.time h))

def freeze (x : Site) := here (Time.waitTime (t x)) (z x) (y x) (q x) (φ x)

lemma At.times (hx : At x) : t x ∈ timeTile.dom ∨ t x < Time.start :=
  (le_or_gt _ _).imp_left (in_time hx.time)

lemma freeze_mem (hx : x ∈ chart) : freeze x ∈ fatTile.dom :=
  ⟨⟨⟨⟨Time.wait_mem hx.times, trivial⟩, hx.layer⟩, hx.speed⟩, trivial⟩

lemma freeze_reg : RegularOn freeze chart := by
  have h : RegularOn (fun x => x) chart := .id
  exact (((Time.regular_waitTime.comp (h.clm t) (fun _ _ => trivial)).prod
    (h.clm z) |>.prod (h.clm y)).prod (h.clm q)).prod (h.clm φ)

lemma freeze_plain (hx : InverseSweeps.Plain (t x)) : InverseSweeps.Plain (t (freeze x)) := by
  change InverseSweeps.Plain (Time.waitTime _)
  rcases Time.wait_plain (t x) with h | h
  · rwa [h]
  · exact h.1

variable {K : Type} [RCLike K] {f : Site → Col K}

def PastZero (f : Site → Col K) : Prop :=
  ∀ x ∈ fatTile.dom, InverseSweeps.Plain (t x) → f x = 0

lemma PastZero.eq (hf : PastZero f) (hx : x ∈ fatTile.dom) : f (freeze x) = f x := by
  rcases Time.wait_plain (t x) with e | ⟨e, h⟩
  · rw [freeze, e]; rfl
  · rw [hf x hx h]
    exact hf _ (freeze_mem (tileMem hx)) e

lemma PastZero.early (hf : PastZero f) (hx : x ∈ chart) (h : InverseSweeps.Plain (t x)) :
    (fun x => f (freeze x)) =ᶠ[𝓝 x] 0 := by
  filter_upwards [openChart.mem_nhds hx,
    (t.continuous.tendsto x) (Iio_mem_nhds h)] with y hy he
  exact hf _ (freeze_mem hy) (freeze_plain he)

lemma PastZero.jet (hf : PastZero f) (hx : x ∈ chart) {Q : Set Site} {R : ℝ} (hR : 0 ≤ R)
    (h : x ∈ fatTile.dom → JetBound Q f x R) :
    JetBound Q (fun x => f (freeze x)) x R := by
  by_cases ht : x ∈ fatTile.dom
  · exact (h ht).congr (Eventually.mono (fatTile.isOpen.mem_nhds ht) (fun _ => hf.eq))
  · exact (JetBound.zero hR).congr
      (hf.early hx (InverseSweeps.plain_start.mono (not_tile hx ht).le))

end

/-!
## Coefficients in the speed gauge

We record jet bounds on pitch and damping throughout our extended chart,
as well as the exact value of the latter in the wake.
-/

section
open Compact

/-- Pitch used in the speed gauge. -/
def ℓ (x : Site) : 𝓡 := cre (pitchFn (q x))

/-- Log stream derivative in the speed gauge. -/
def damping (x : Site) := Attenuation.rate x.1

variable {x : Site} {P : Set Site}

lemma ℓ_reg : RegularOn ℓ chart :=
  (pitchFn.reg.comp (by fun_prop) (fun _ hx => hx.speed)).cre

lemma ℓ_cast (x) : (ℓ x : 𝓒) = pitchFn (q x) :=
  TrigonometricField.ofReal_cre_apply pitchOk.real _

lemma pitch_match (hx : x ∈ fatTile.dom) :
    pitchFld x.1 = ℓ x := by
  rw [pitchFld, TrigonometricField.snd_apply _ hx.1, ℓ_cast]
  rfl

lemma ℓ_sharp (hx : x ∈ chart)
    (hq : ∀ v ∈ P, ‖q v‖ ≤ ‖B‖⁻¹) {R : ℝ}
    (h : ∀ a ∈ qBand.dom, ‖a - q x‖ ≤ ‖B‖⁻¹ → ‖pitchFn a‖ ≤ R) :
    JetBound P ℓ x R := by
  have hy := pitchOk.rate.promote
    (Band.rateOK (by norm_num [qBand, Band.len, qBandMk]) (by tfast))
    (by simpa using hx.speed : 0 + q x • (1 : 𝓡) ∈ qBand.tile.dom)
    (fun a ha ha' => h _ ha' (by simpa using ha.le))
  have k := (TrigonometricField.rateAt_iff_cjet_line (by tfast) (by simpa using hx.speed)).mp hy
  simp only [smul_eq_mul, mul_one, zero_add] at k
  exact (k.comp_linear q (fun v => hq v)).cre

lemma ℓ_jet (hx : x ∈ chart)
    (hq : ∀ v ∈ P, ‖q v‖ ≤ ‖B‖⁻¹) :
    JetBound P ℓ x 1 :=
  ℓ_sharp hx hq (fun _ _ _ => (TrigonometricField.norm_apply_le ..).trans pitchOk.bound)

lemma damping_regular : Regular damping :=
  Attenuation.regular_rate.comp (by fun_prop) (fun _ _ => trivial)

lemma damping_match (hx : x ∈ fatTile.dom) :
    dampFld x.1 = damping x :=
  Attenuation.formula hx.1

lemma damping_support (ho : Outer (q x)) : damping x = 0 := by
  by_contra h
  have hd : q x ∈ Icc (3 / 4) (5 / 2) := (Attenuation.rate_support (x := x.1) h).2.2
  rcases ho with hl | hr
  · exact (hd.1.trans hl.le).not_gt (by norm_num)
  · exact (hr.le.trans hd.2).not_gt (by norm_num)

lemma damping_awake (hz : 0 < z x)
    (hl : ‖Bw‖ < ‖z x‖) (hr : ‖z x‖ ≤ ‖emissionTimescale‖)
    (hc : Compact.Central (q x)) :
    damping x = q x / z x := by
  have hq : q x ∈ Icc (9 / 10) (21 / 10) := by
    suffices h : q x ∈ Ioo (1 - 1 / 100) (2 + 1 / 100) from
      Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self h)
    rcases hc with h | h <;> exact near_Icc (by constructor <;> norm_num) h
  exact Attenuation.rate_awake (x := x.1) hz hl hr hq

lemma damping_jet (hx : x ∈ chart) (hq : ∀ v ∈ P, ‖q v‖ ≤ ‖B‖⁻¹)
    (hz : ∀ v ∈ P, ‖z v‖ ≤ zSpan (z x)) :
    JetBound P damping x (zSpan (z x))⁻¹ := by
  have hs : zSpan (z x) ≤ max ‖B‖ ‖z x‖ :=
    (min_le_right ..).trans (max_le_max (by tfast) le_rfl)
  refine ((Attenuation.rate_jet (x := x.1) hx.norm.le).comp_linear (x := x)
    (ContinuousLinearMap.fst ..) ?_).mono (inv_anti₀ (zSpan_pos _) hs)
  exact fun v hv => ⟨(hz v hv).trans hs, (hq v hv).trans (by tfast)⟩

end

/-!
## The lifted field

Cut off the velocities at the base of the wake; freeze to zero for
earlier times. In this chart we never need phase space derivatives in a
*second* fast variable. The resulting field, real and quantitatively tame,
gives the characteristic construction from Flow. We include covariance
under phase shifts along these characteristics.
-/

section

/-- Compact narrow packet, slow even in layer. -/
structure Packet (f : Qpkt) : Prop where
  compact : CompactSym .narrow f
  y : Qpkt.YRate f
  real : star f = f

/-- Packet carried through phase lift and cutoff: axial departure or angular velocity. -/
structure Velocity (f : Qpkt) : Prop extends Packet f where
  norm : ‖f‖ ≤ Real.exp (-0.289)
  silent : Packet.Silent f
  short : Ride.Short f

variable {x : Site} {f : Qpkt}

def readout (f : Qpkt) (x : Site) : 𝓡 := cre (Packet.lift f x)

lemma read_reg (f) : RegularOn (readout f) fatTile.dom := (Packet.lift f).reg.cre

lemma read_cast (hf : Packet f) (x) :
    (readout f x : 𝓒) = Packet.lift f x := by
  have h := Packet.lift_star f
  rw [hf.real] at h
  exact TrigonometricField.ofReal_cre_apply h.symm x

lemma read_zero (hx : x ∈ fatTile.dom) (h : ∀ i, f i x.1 = 0) :
    readout f x = 0 := by
  have e : Packet.lift f x = 0 := norm_le_zero_iff.mp
    (Packet.norm_lift_apply_le hx (fun i => by simp [h]))
  simp [readout, e]

lemma read_past (hf : Velocity f) : PastZero (readout f) := fun _ hx he =>
  read_zero hx (fun i => hf.silent i _ hx.1 he.early)

/-- Region where the cutoff could be active. -/
def Lit (x : Site) : Prop := Bs / 4 ≤ z x

lemma Lit.pos (hx : Lit x) : 0 < z x :=
  lt_of_lt_of_le (div_pos (cpowN_pos _) (by norm_num)) hx

lemma Lit.ge (hx : Lit x) : ‖Bs‖ ≤ ‖z x‖ := by
  exact le_trans (by tfast : ‖Bs‖ ≤ ‖Bs / 4‖)
    (norm_mono (div_pos (cpowN_pos _) (by norm_num)).le hx)

lemma Lit.big (hx : Lit x) : ‖B‖ < ‖z x‖ := lt_of_lt_of_le (by tfast) hx.ge

lemma litDirs (hx : Lit x) : cap ⊆ Fat.dirs 1 x := by
  intro v hv
  refine ⟨le_trans (show ‖t v‖ ≤ ξ from hv.1.1.1.1) (by tfast),
    le_trans (show ‖z v‖ ≤ 1 from hv.1.1.1.2) ?_, ?_, hv.1.2, hv.2⟩
  · change 1 ≤ zSpan (z x) / _
    unfold zSpan; trop [hx.big]
  · rw [inv_one]; exact hv.1.1.2

lemma read_jet (hf : Packet f) (hx : x ∈ fatTile.dom) (hl : Lit x) :
    JetBound cap (readout f) x ‖f‖ :=
  (hf.compact.lift_jet le_rfl hf.y hx).cre.mono_set (litDirs hl)

def active (f : Qpkt) (x : Site) :=
  cstep (z x - Bs / 4) * readout f (freeze x)

lemma active_reg (f) : RegularOn (active f) chart :=
  (regular_cstep.comp (by fun_prop) (fun _ _ => trivial)).mul
    ((read_reg _).comp freeze_reg (fun _ => freeze_mem))

lemma active_dark (f) (h : ¬ Lit x) : active f x = 0 := by
  rw [active, cstep_zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), zero_mul]

lemma active_short (hf : Velocity f) (hx : x ∈ chart)
    (h : ‖emissionTimescale‖ < ‖z x‖) : active f x = 0 := by
  rw [active, read_zero (freeze_mem hx) (fun i => hf.short i _ (freeze_mem hx).1 h), mul_zero]

lemma active_early (hf : Velocity f) (hx : x ∈ chart) (he : InverseSweeps.Plain (t x)) :
    active f x = 0 := by
  rw [active, read_past hf _ (freeze_mem hx) (freeze_plain he), mul_zero]

lemma active_jet (hf : Velocity f) (hx : x ∈ chart) :
    JetBound cap (active f) x E := by
  by_cases hl : Lit x
  · have g : JetBound cap (fun x => cstep (z x - Bs / 4)) x 1 := by
      have hz : CJetOffset cap z x 1 := CJetOffset.of_clm _ zero_le_one fun _ h => h.1.1.1.2
      exact (cjet_cstep _).comp (hz.sub_const _).toMap
    exact (g.mul ((read_past hf).jet hx (norm_nonneg _)
      (fun ht => read_jet hf.toPacket ht hl))).mono ((one_mul _).le.trans hf.norm)
  · refine (JetBound.zero (by tfast)).congr ?_
    filter_upwards [(z.continuous.tendsto x) (Iio_mem_nhds (lt_of_not_ge hl))] with _ hy
    exact active_dark _ (not_le.mpr hy)

lemma Hot.deep (hx : Hot x) : Bs / 4 < z x := by
  unfold Hot at hx
  linarith [show 0 < Bs from cpowN_pos _]

lemma Hot.lit (hx : Hot x) : Lit x := hx.deep.le

lemma hot_nhds (hx : Hot x) : ∀ᶠ y in 𝓝 x, Hot y :=
  (z.continuous.tendsto x) (Ioi_mem_nhds hx)

lemma active_local (hf : Velocity f) (hx : x ∈ fatTile.dom) (hh : Hot x) :
    active f x = readout f x := by
  have h : (12 : 𝓡) ≤ Bs := by
    by_contra! e; trop [norm_mono (cpowN_pos _).le e.le]
  unfold Hot at hh
  rw [active, cstep_one_of_one_le (by linarith), one_mul, (read_past hf).eq hx]

/-! ### Shifts and streams -/

/-- Symmetry along a phase period or a physical turn. -/
def Spin (x : Site) (e : 𝓡) : Prop :=
  wave e = 1 ∨ ∃ (l : Line) (d : 𝓡), l.Valid (q x) ∧ wave d = 1 ∧ e = l.m * d

variable {e : 𝓡}

lemma Spin.shift (hs : Spin x e) {x'} (hq : ‖q x' - q x‖ ≤ ‖B‖⁻¹) : Spin x' e :=
  hs.imp id (fun ⟨l, d, h, hd, he⟩ => ⟨l, d, h.shift hq, hd, he⟩)

lemma active_turn (hf : Velocity f) (hx : x ∈ chart) (he : Spin x e) :
    active f (turn x e) = active f x := by
  by_cases h : Lit x
  · rw [active, active]
    apply congrArg (fun u => cstep (z x - Bs / 4) * cre u)
    rcases he with he | ⟨l, d, hv, hd, rfl⟩
    · exact Packet.lift_periodic f _ (freeze_mem hx).1 _ _ he
    · exact hf.compact.lift_cov (freeze_mem hx).1 h.big hv _ hd
  · rw [active_dark (x := turn x e) _ h, active_dark _ h]

structure Stream where
  (axial angular : Qpkt)
  f : Velocity axial
  g : Velocity angular

namespace Stream

variable (s : Stream)

def b := active s.axial
def v := active s.angular
def w (x : Site) := damping x * (s.b x + q x * ℓ x * s.v x)

lemma reg : RegularOn s.v chart := active_reg _

lemma jet (hx : x ∈ chart) : JetBound cap s.v x E := active_jet s.g hx

lemma early (hx : x ∈ chart) (he : InverseSweeps.Plain (t x)) :
    s.b x = 0 ∧ s.v x = 0 ∧ s.w x = 0 := by
  simp [w, b, v, active_early s.f hx he, active_early s.g hx he]

lemma turnB (hx : x ∈ chart) (he : Spin x e) : s.b (turn x e) = s.b x :=
  active_turn s.f hx he

lemma turnV (hx : x ∈ chart) (he : Spin x e) : s.v (turn x e) = s.v x :=
  active_turn s.g hx he

def wind : Wind where
  b := s.b
  w := s.w
  regB := active_reg _
  regW := (damping_regular.mono (subset_univ _)).mul
    ((active_reg _).add (((show RegularOn q chart by fun_prop).mul ℓ_reg).mul s.reg))
  jetB _ hx := active_jet s.f hx
  jetW x hx := by
    have hq : ∀ v ∈ cap, ‖q v‖ ≤ ‖B‖⁻¹ := fun _ h => h.1.2
    have hz : ∀ v ∈ cap, ‖z v‖ ≤ zSpan (z x) := fun _ h =>
      le_trans (show ‖z _‖ ≤ 1 from h.1.1.1.2) (by unfold zSpan; trop)
    exact ((damping_jet hx hq hz).mul ((active_jet s.f hx).add
      (((q_jet hx hq).mul (ℓ_jet hx hq)).mul (s.jet hx)))).mono
      (by trop [zSpan_pos (z x)])
  support _ _ ho := by rw [w, damping_support ho, zero_mul]

def trip : Trip := (Trip.exists_good s.wind).choose

lemma good : s.trip.Good s.wind := (Trip.exists_good s.wind).choose_spec

lemma speed_eq (x) : s.wind.u x = q x + s.b x := rfl

lemma turnU (hx : x ∈ chart) (he : Spin x e) :
    s.wind.u (turn x e) = s.wind.u x := by
  rw [speed_eq, speed_eq, s.turnB hx he]; rfl

lemma turnI (hx : x ∈ chart) (he : Spin x e) :
    s.wind.i (turn x e) = s.wind.i x := by rw [Wind.i, Wind.i, s.turnU hx he]

lemma turnW (hx : x ∈ chart) (he : Spin x e) :
    s.wind.w (turn x e) = s.wind.w x := by
  change s.w _ = s.w _
  rw [w, w, s.turnB hx he, s.turnV hx he]
  rfl

variable {p : Pt}

lemma foot_mem (hp : p ∈ domain) : s.trip.foot p ∈ chart := s.good.toTrial.maps hp

lemma foot_close (hp : p ∈ domain) : ‖q (s.trip.foot p) - q p.1‖ ≤ ‖B‖⁻¹ :=
  (s.good.close hp).trans (by tfast)

lemma spin (hp : p ∈ domain) (he : Spin p.1 e) : Spin (s.trip.foot p) e :=
  he.shift (s.foot_close hp)

lemma turnFoot (hp : p ∈ domain) (he : Spin p.1 e) :
    s.trip.foot (turn p.1 e, p.2) = turn (s.trip.foot p) e := by
  apply s.good.turnFoot hp
  intro d hd
  have hp' : (p.1, d) ∈ domain := ⟨hp.1, shorter hp.2 hd⟩
  have hx := s.foot_mem hp'
  have hs := s.spin hp' he
  rw [Wind.V, Wind.V, Wind.j, Wind.j, s.turnI hx hs, s.turnW hx hs]

lemma turnTau (hp : p ∈ domain) (he : Spin p.1 e) :
    s.trip.tau (turn p.1 e, p.2) = s.trip.tau p := by
  have ht : (turn p.1 e, p.2) ∈ domain := ⟨turn_mem hp.1 e, hp.2⟩
  rw [s.good.avg_eq ht, s.good.avg_eq hp]
  refine intervalIntegral_congr (fun r hr => ?_)
  change s.wind.i (s.trip.foot (turn (step r p).1 e, (step r p).2)) =
    s.wind.i (s.trip.foot (step r p))
  have hp' := step_mem hp hr
  rw [s.turnFoot hp' he, s.turnI (s.foot_mem hp') (s.spin hp' he)]

end Stream

end

/-!
## Rays in phase space

Sampling a nominal packet at its phase recovers physical values.
At resonant speeds this phase is dynamically invariant, as long as
we stay in the wake.
-/

section

variable {x : Site} {p : QSite}

def beat (a m r : 𝓡) (p : QSite) :=
  a * (Frame.z p / p.2 - Frame.t p) + m * deckQ.θ p + r * deckQ.ψ p

def beatSlope (a m r : 𝓡) (p v : QSite) :=
  a * ((Frame.z v * p.2 - Frame.z p * v.2) / p.2 ^ 2 - Frame.t v) + m * deckQ.θ v + r * deckQ.ψ v

lemma beat_cd (hq : p.2 ≠ 0) (v : QSite) (a m r : 𝓡) :
    HasRegularDerivAlongAt p v (beat a m r) (beatSlope a m r p v) := by
  unfold beat beatSlope
  jets
  · exact hq
  · simp

/-- A line to sample on with an offset: any wave-period. On the zero line
we allow any offset (where valid and in the wake, narrow packet
samples then only use the zero mode). -/
structure Pickup where
  l : Line
  e : 𝓡
  period : wave e = 1 ∨ l = 0

namespace Pickup

variable (g : Pickup)

def angle (p : QSite) := beat g.l.ω g.l.m g.l.r p + g.e

def site (p : QSite) : Site := (deckQ.base p, g.angle p)

def slope := beatSlope g.l.ω g.l.m g.l.r

lemma angle_cd (hq : p.2 ≠ 0) (v : QSite) : HasRegularDerivAlongAt p v g.angle (g.slope p v) :=
  ((beat_cd hq v ..).add (.const g.e)).of_eq (add_zero _)

lemma cd (hq : p.2 ≠ 0) (v : QSite) :
    HasRegularDerivAlongAt p v g.site (deckQ.base v, g.slope p v) :=
  (HasRegularDerivAlongAt.id.clm deckQ.base).prod (g.angle_cd hq v)

/-- Active region of a pickup. -/
structure At (p : QSite) : Prop where
  mem : p ∈ physQ.dom
  hot : Hot (g.site p)
  valid : g.l.Valid p.2

lemma site_mem (hp : p ∈ physQ.dom) : g.site p ∈ fatTile.dom :=
  ⟨deckQ.dom hp, trivial⟩

variable {g}

lemma At.tile (h : g.At p) : g.site p ∈ fatTile.dom := g.site_mem h.mem
lemma At.chart (h : g.At p) : g.site p ∈ Axis.chart := tileMem h.tile
lemma At.qne (h : g.At p) : p.2 ≠ 0 := h.chart.ne

lemma At.nhds (h : g.At p) : ∀ᶠ p in 𝓝 p, g.At p := by
  have c := (g.cd h.qne 0).reg.continuousAt.tendsto
  filter_upwards [physQ.isOpen.mem_nhds h.mem, c.eventually (hot_nhds h.hot),
    continuous_snd.tendsto p (Metric.closedBall_mem_nhds p.2 (by tfast : 0 < ‖B‖⁻¹))]
      with y hy hh hq
  exact ⟨hy, hh, h.valid.shift (by rw [← dist_eq_norm]; exact hq)⟩

lemma At.read_eq (h : g.At p) {f} (hf : Packet f) :
    Packet.playQ f p = readout f (g.site p) := by
  rw [read_cast hf, ← hf.compact.lift_sample h.mem h.hot.lit.big h.valid]
  rcases g.period with he | he
  · exact (Packet.lift_periodic f _ (deckQ.dom h.mem) _ _ he).symm
  · have hi : (0 : Line).Valid p.2 := he ▸ h.valid
    rw [hf.compact.lift_inactive h.tile h.hot.lit.big hi]
    exact hf.compact.lift_inactive ⟨deckQ.dom h.mem, trivial⟩ h.hot.lit.big hi

end Pickup

/-! ### Stationarity -/

/-- A physically sampled phase. -/
def Sample (p : QSite) (a : 𝓡) : Prop :=
  ∃ g : Pickup, g.l.Valid p.2 ∧ a = g.angle p

namespace Stream

variable (s : Stream)

/-- Rate of change along a trajectory. -/
def slide (x) := here 1 (s.wind.u x) 0 (s.w x) 0

/-- Corresponding vector in physical space. -/
def vector (x : Site) : QSite := (((((1, s.wind.u x), s.v x), 0), 0), s.w x)

lemma slide_eq (x) : s.slide x = et + s.wind.u x • ez + s.w x • eQ := by
  simp [slide, et, ez, eQ, here]

lemma drift_eq (hx : x ∈ chart) : s.wind.V x = s.wind.i x • s.slide x := by
  simp [Wind.V, Wind.j, Wind.i, slide, here, s.wind.une hx, mul_comm (s.wind.w x)]
  rfl

lemma defect (hx : x ∈ chart) (hc : Compact.Central (q x)) :
    (s.wind.u x * q x - z x * s.w x) / (q x) ^ 2 - 1 = -(ℓ x * s.v x) := by
  replace hc : z x * s.w x = q x * (s.b x + q x * ℓ x * s.v x) := by
    rw [w, ← mul_assoc]
    by_cases hl : Lit x
    · by_cases hf : ‖emissionTimescale‖ < ‖z x‖
      · simp [b, v, active_short s.f hx hf, active_short s.g hx hf]
      · have hd := damping_awake hl.pos (lt_of_lt_of_le (by tfast) hl.ge)
          (le_of_not_gt hf) hc
        rw [hd, mul_div_cancel₀ _ hl.pos.ne']
    · simp [b, v, active_dark _ hl]
  rw [hc, speed_eq]
  rw [sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero _ hx.ne)]
  ring

private lemma match_line (hx : x ∈ chart) {l : Line} (hv : l.Active (q x)) :
    ℓ x * l.ω = l.m := by
  obtain ⟨i, _, he, rfl⟩ := hv
  have h : ℓ x * Label.ω i = Label.m i := by
    apply (algebraMap 𝓡 𝓒).injective
    rw [map_mul, ℓ_cast, map_intCast]
    exact Compact.pitchOk.twine _ hx.speed he
  simp [Label.pitch, ← mul_div_assoc, h]

/-- Along the **physical** drift direction, based on the phase-space
field at *any* phase, the phase of the active line does not change. -/
lemma stationary {g : Pickup} (hx : x ∈ chart) (hv : g.l.Valid (q x))
    (hz : Frame.z p = z x) (hq : p.2 = q x) :
    g.slope p (s.vector x) = 0 := by
  rw [Pickup.slope, beatSlope, hz, hq]
  change g.l.ω * ((s.wind.u x * q x - z x * s.w x) / _ - 1) +
    g.l.m * s.v x + (g.l.r : 𝓡) * 0 = 0
  rcases hv with hv | ⟨hv, _⟩
  · rw [s.defect hx hv.central, ← match_line hx hv]
    ring
  · simp [hv]

lemma follows {g : Pickup} (h : g.At p) :
    HasRegularDerivAlongAt p (s.vector (g.site p)) g.site (s.slide (g.site p)) :=
  (g.cd h.qne _).of_eq (by rw [s.stationary h.chart h.valid rfl rfl]; rfl)

end Stream

/-! ### Transfer between physical and chart derivatives -/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f g : X → Y} {a v : X} {d : Y}

lemma via (hf : HasRegularDerivAlongAt a v f d) (he : g =ᶠ[𝓝 a] f) :
    dirDerivWithin univ v g a = d :=
  (dirDerivWithin_congr_near he v).trans hf.eqn

end

variable {g : Pickup} {r : Motion}

private abbrev angularDir : QSite := ((((0, 1), 0), 0), 0)
private abbrev speedDir : QSite := (0, 1)

namespace Stream

open HarmonicTransfer.Packet (playQ)

/-- Physical velocity components of the packets. -/
structure Plays (s : Stream) (r : Motion) : Prop where
  axial : r.u = Packet.playQ Compact.speed + Packet.playQ s.axial
  angular : r.v = Packet.playQ s.angular
  drift : r.w = Packet.playQ Compact.damp *
    (r.u - Packet.playQ Compact.speed + Packet.playQ Compact.speed * Packet.playQ Compact.pitch * r.v)

structure Match (s : Stream) (x : Site) (r : Motion) (p : QSite) : Prop where
  u : r.u p = s.wind.u x
  v : r.v p = s.v x
  w : r.w p = s.w x

variable {s : Stream}

lemma Plays.match_site (hr : s.Plays r) (a : 𝓡) (hp : p ∈ physQ.dom)
    (hh : Hot (deckQ.base p, a))
    (hb : Packet.playQ s.axial p = readout s.axial (deckQ.base p, a))
    (hv : Packet.playQ s.angular p = readout s.angular (deckQ.base p, a)) :
    s.Match (deckQ.base p, a) r p := by
  have hx : (deckQ.base p, a) ∈ fatTile.dom := ⟨deckQ.dom hp, trivial⟩
  have hq : Packet.playQ Compact.speed p = q (deckQ.base p, a) :=
    (Packet.playQ_single _ hp).trans (Compact.speedFld_apply hx.1)
  have hl : Packet.playQ Compact.pitch p = ℓ (deckQ.base p, a) :=
    (Packet.playQ_single _ hp).trans (pitch_match (x := (deckQ.base p, a)) hx)
  have hd : Packet.playQ Compact.damp p = damping (deckQ.base p, a) :=
    (Packet.playQ_single _ hp).trans (damping_match (x := (deckQ.base p, a)) hx)
  rw [← active_local s.f hx hh] at hb
  rw [← active_local s.g hx hh] at hv
  constructor <;>
    simp only [hr.drift, hr.axial, hr.angular, TrigonometricField.mul_apply,
      TrigonometricField.add_apply, add_sub_cancel_left,
      hq, hb, hv, hd, hl, w, s.speed_eq, map_mul, map_add] <;> rfl

lemma Plays.matching (hr : s.Plays r) (h : g.At p) : s.Match (g.site p) r p :=
  hr.match_site _ h.mem h.hot (h.read_eq s.f.toPacket) (h.read_eq s.g.toPacket)

private lemma vector_eq (s : Stream) (x) :
    s.vector x = Frame.et + s.wind.u x • Frame.ez + s.v x • angularDir + s.w x • speedDir := by
  simp [vector, Frame.et, Frame.ez, angularDir, speedDir]

lemma Match.D (hr : s.Match x r p) (hp : p ∈ physQ.dom) (F : PhysQ) :
    r.D F p = dirDerivWithin univ (s.vector x) F p :=
  r.D_apply F hp hr.u hr.v hr.w

def drift (s : Stream) (f : Site → 𝓡) (x : Site) := dirDerivWithin univ (s.slide x) f x

lemma Plays.drift_at (hr : s.Plays r) (h : g.At p) (F : PhysQ)
    {f : Site → 𝓡} (hf : RegularAt f (g.site p))
    (he : ∀ y, g.At y → F y = f (g.site y)) :
    r.D F p = s.drift f (g.site p) := by
  rw [(hr.matching h).D h.mem]
  exact via ((s.follows h).after f hf).ofReal (h.nhds.mono he)

/-! #### Divergence

Under the phase substitution, the extra terms in the divergence
cancel by phase differentiation of the stationarity identity.
-/

def div (s : Stream) (x) := dirDerivWithin univ ez s.wind.u x + dirDerivWithin univ eQ s.w x

private abbrev twist (f : Site → 𝓡) (x : Site) := dirDerivWithin univ (0, 1) f x

private lemma extra (s : Stream) (h : g.At p) :
    twist s.wind.u (g.site p) * g.slope p Frame.ez +
      twist s.v (g.site p) * g.slope p angularDir +
      twist s.w (g.site p) * g.slope p speedDir = 0 := by
  let L := fderivWithin 𝓡 g.angle univ p
  have key v : g.slope p v = L v := (g.angle_cd h.qne v).eqn.symm
  simp only [key]
  let x (a : 𝓡) : Site := (deckQ.base p, a)
  have eq (a) :
      L Frame.et + s.wind.u (x a) * L Frame.ez +
        s.v (x a) * L angularDir + s.w (x a) * L speedDir = 0 := by
    have hx : x a ∈ chart := tileMem ⟨deckQ.dom h.mem, trivial⟩
    have k := s.stationary (p := p) hx h.valid rfl rfl
    simpa only [key, vector_eq, map_add, map_smul, smul_eq_mul] using k
  have hdx : HasRegularDerivAlongAt (g.angle p) 1 x
    (0, 1) := (HasRegularDerivAlongAt.const _).prod .id
  have hn := openChart.mem_nhds h.chart
  have weight (f : Site → 𝓡) (hf : RegularOn f chart) (v) :
      HasRegularDerivAlongAt (g.angle p) 1 (fun a => f (x a) * L v) (twist f (g.site p) * L v) :=
    ((hdx.after f (hf.regAt hn)).mul (.const _)).of_eq (by rw [mul_zero, add_zero]; rfl)
  have d := ((HasRegularDerivAlongAt.const (L Frame.et)).add (weight _ s.wind.regU Frame.ez)).add
    (weight _ s.reg angularDir) |>.add (weight _ s.wind.regW speedDir)
  have z := via (g := fun _ => 0) d (Eventually.of_forall (fun a => (eq a).symm))
  rw [zero_add, dirDerivWithin_const] at z
  exact z.symm

private lemma pd_at (h : g.At p)
    (v : QSite) (F : PhysQ) (f : Site → 𝓡) (hf : RegularOn f chart)
    (he : ∀ y, g.At y → F y = f (g.site y)) :
    TrigonometricField.pd v F p = ((dirDerivWithin univ (deckQ.base v, 0) f (g.site p) +
      twist f (g.site p) * g.slope p v : 𝓡) : 𝓒) := by
  have d := (g.cd h.qne v).after f (hf.regAt (openChart.mem_nhds h.chart))
  rw [TrigonometricField.pd_apply _ _ h.mem, via d.ofReal (h.nhds.mono he),
    show ((deckQ.base v, g.slope p v) : Site) =
      (deckQ.base v, 0) + g.slope p v • ((0, 1) : Site) by simp,
    dirDerivWithin_add_dir, dirDerivWithin_smul_dir, smul_eq_mul, mul_comm]

lemma Plays.div_at (hr : s.Plays r) (h : g.At p) :
    TrigonometricField.dz r.u p + Motion.da r.v p + Motion.dq r.w p = s.div (g.site p) := by
  change TrigonometricField.pd Frame.ez r.u p +
    TrigonometricField.pd angularDir r.v p + TrigonometricField.pd speedDir r.w p = _
  have ha := pd_at h angularDir r.v _ s.reg (fun _ e => (hr.matching e).v)
  rw [show ((deckQ.base angularDir, 0) : Site) = 0 from rfl, dirDerivWithin_zero_dir, zero_add] at ha
  rw [ha, pd_at h _ _ _ s.wind.regU (fun _ e => (hr.matching e).u),
    pd_at h _ r.w s.w s.wind.regW (fun _ e => (hr.matching e).w), ← map_add, ← map_add,
    add_assoc (dirDerivWithin _ _ s.wind.u _), add_add_add_comm
      (dirDerivWithin _ _ s.wind.u _), s.extra h, add_zero]
  rfl

end Stream

end

end HarmonicTransfer.Wake.Axis
end

end OAI.MathematicalPhysics.NavierStokes
