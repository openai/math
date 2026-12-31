module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PB.Cord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBCounter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBPrep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Isolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGearKeeper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.CuffAcross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Preparation by feedback on a stage (Ha, Xg, Ir)

We give an abstract preparation result in three versions (shrinking
chamber, expanding chamber, reversed shrinking chamber), in terms of

* bare gauge settings;
* a stage with geometric aperture for feedback (or pin crossing);
* frequency control.

This combines:

* machine geometry, propagation, spectral preparation criterion
  and radial enlargement;
* listening, playing and installing the resulting channels;
* damping, geometric optics and machine correspondence.

We install the auxiliary channels first and the allocator channels
(if needed, only in E) second.

Then prepare at heart sites. Main providers: `counterApi`, `prepApi`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

section

open Set Filter Ground Ultra Micro WJ EAlg
open scoped ContDiff Topology

open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

namespace PB

namespace House

variable {p : House} {γ : ℕ} {c : Shop} {b : Rack} {a : CordA}
  {θ : Turf} {σ : ℝ}

structure Breeze (p : House) (θ : Turf) (σ : ℝ) : Prop where
  valid : θ.Valid
  wind : ∃ ν < σ / (θ.S : ℝ), Gear.Zephyr p.P ν (met p.u) p.K

theorem Breeze.aux (h : Breeze p θ 0.9) : Breeze p θ 1.1 where
  valid := h.valid
  wind :=
    let ⟨_, hn, hz⟩ := h.wind
    ⟨_, hn.trans (by upar at h.valid.tower), hz⟩

structure Seat (p : House) (γ : ℕ) (c : Shop) : Prop extends Ok p where
  ready : Ready γ p.K p.u
  theater : Theater c
  accepts : ∃ st, c.Accepts st
  out : Shop.Past (panelMet γ p.u) univ (fun _ => c.out)
  inlet : Shop.Past (panelMet γ p.u) univ c.inner
  inside : pitch c ⊆ p.K
  window : p.Ω ⊆ tube (pitch c)

structure Stage (p : House) (γ : ℕ) (c : Shop) : Prop extends Seat p γ c where
  aperture : Aperture (met p.u) c p.P p.Ω
  eyes : Eyes p.ch p.u p.P p.Ω

theorem Stage.zone (h : Stage p γ c) : Zone p.P p.Ω where
  pos := h.pos
  isOpen := h.aperture.isOpen
  small z hz := by
    have g := h.theater.sub (h.window hz)
    rwa [cube, interior_closedBall _ (by norm_num), Metric.mem_ball, dist_zero_right] at g
  period := h.aperture.period

theorem Stage.panel [ClipAPI] (h : Stage p γ c) :
    Aperture (panelMet γ p.u) c p.P p.Ω := by
  refine h.aperture.congr (fun y hy => ?_)
  unfold panelMet uncurry
  rw [(ClipAPI.clips γ).eq _ (h.ready _ _ (h.inside hy))]
  exact conformal (h.good _ (h.inside hy))

theorem Install.senses (hi : Install p b a) (z) (hz : z ∈ (p.setup b a).sensors) :
    sp z ∈ p.K :=
  hi.sub (hi.sensors (.inl hz))

theorem Seat.match_clip [ClipAPI] (h : Seat p γ c) (hi : Install p b a) :
    MatchClip γ (p.rig b a) p.u :=
  ClipAPI.match_ready h.ready hi.senses

/-! ## Auxiliary machines -/

def aux (p : House) (γ : ℕ) (b : Rack) (a : CordA) (i : Aux) : Machine Ix :=
  (p.rig b a).auxMach γ i p.u

lemma aux_g (p : House) (γ : ℕ) (b : Rack) (a : CordA) (i : Aux) :
    (aux p γ b a i).g = panelMet γ p.u := by cases i <;> rfl

namespace Seat

variable (h : Seat p γ c) (hi : Install p b a)
include h hi

theorem harbor : Harbor (p.rig b a) γ p.u (pitch c) c :=
  ⟨h.theater.toStatic,
    fun _ hz => h.window (hi.sensors (.inl hz)),
    fun _ hz => (h.window (hi.senders (.inl hz))).2,
    fun _ _ hx => h.ready _ _ (h.inside hx), h.out, h.inlet⟩

theorem boreas : Boreas (p.rig b a) γ p.u (pitch c) c p.P 250000 :=
  hi.station.boreas hi.long (h.harbor hi) (gap_250 h.lo)

variable [ClipAPI]

theorem raw_aux (i : Aux) (w t x) (hx : x ∈ p.K) :
    (aux p γ b a i).raw w t x = (p.rig b a).aux i p.u w t x :=
  h.ready.windRaw (s := p.rig b a) hi.senses i w t hx

variable [RegAPI] [LabelAPI]

theorem serve_aux (i : Aux) : Service (aux p γ b a i) c 250000 :=
  (h.boreas hi).service i

theorem armored [RunAPI]
    (hn : ∀ i, (aux p γ b a i).NoTrail c 32 (-2)) :
    (p.rig b a).Armored p.u p.K c :=
  fun i w hc hf he => ((h.boreas hi).armored_iff.mpr hn) i w hc hf
    (fun _ ht _ hx => he _ ht _ (h.inside hx))

end Seat

section
variable [ClipAPI] [RegAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]

theorem Stage.role_aux (h : Stage p γ c) (hf : Breeze p θ 1.1)
    (hi : Install p b a) (i : Aux) : Role (aux p γ b a i) c p.P (-2) p.Ω where
  theater := h.theater
  accepts := h.accepts
  fit := (h.serve_aux hi i).fit
  est := (h.boreas hi).est i
  cold j hj :=
    let ⟨_, hn, hz⟩ := hf.wind
    (h.boreas hi).cold_big i hi.compact h.inside h.ready hf.valid hi.damped hn hz
      ⟨hj.1, hj.2.trans (by upar at hf.valid.tower)⟩
  aperture := by rw [aux_g]; exact h.panel
  span := by cases i <;> rfl
  confined _ _ := i.senders.trans ((p.setup b a).senders_subset.trans hi.locus)
  aural _ _ := i.sensors.trans
    ((p.setup b a).sensors_subset.trans (hi.locus.trans h.window))

variable [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]
  [WardAPI] [Coord.CK_API] [GeometryAPI] [Weak.API]

/-- Install X and C channels. Stability is independent of future
allocator channels. -/
theorem Stage.obtain_aux (h : Stage p γ c) (hf : Breeze p θ 1.1) :
    ∃ b, p.Fits b ∧ ∀ a, p.Plays a → ∀ i, (aux p γ b a i).NoTrail c 32 (-2) := by
  have ht := h.test h.zone h.eyes
  have hr := h.role_aux hf h.mute_install
  obtain ⟨x, hx, sx⟩ := (hr .x).wire _ _ (fun _ => rfl) ht.hearsX (ht.voiceX.plays h.pos)
  obtain ⟨d, hd, sd⟩ := (hr .c).wire _ _ (fun _ => rfl) h.zone.hears_plain (ht.voiceC.plays h.pos)
  let b : Rack := ⟨x, d⟩
  have hb : p.Fits b := ⟨hx, hd⟩
  refine ⟨b, hb, fun a ha i => ?_⟩
  have hi : Install p b a := ⟨h.toOk, hb, ha⟩
  have s : Sound (aux p γ mute hush i) c (-2) (p.auxDelay b i) := by
    cases i
    · exact sd
    · exact sx
  refine s.stable h.theater (h.serve_aux hi i) (fun w t x hx => ?_)
  rw [h.raw_aux hi _ _ _ _ (h.inside hx), hi.aux,
    h.raw_aux h.mute_install _ _ _ _ (h.inside hx), p.rig_mute]
  rfl

end

/-! ## Metric machine -/

def main (p : House) (γ : ℕ) (b : Rack) (a : CordA) : Machine SymIx :=
  (p.rig b a).realMach γ 0 0 p.u

namespace Seat

variable [LabelAPI] (h : Seat p γ c) (hi : Install p b a)
include h hi

theorem est : (main p γ b a).Established p.P 250000 :=
  (hi.station.label hi.long (n := 300000) le_rfl
    (le_trans (by decide) h.lo)).established γ (gap_250 h.lo).1 (by norm_num)

theorem fit : (main p γ b a).Fit c where
  shop := h.theater.shop
  out := h.out
  inner := h.inlet
  sender i hi' :=
    ((clip γ).duty (p.rig b a) p.u).sender_safe h.theater.shop
      (fun z hz => by rw [h.theater.inner]; exact (h.window (hi.senders hz)).2)
      ((h.est hi).sender_per i hi') hi'

theorem serve_main : Service (main p γ b a) c 250000 :=
  Service.of_station (h.est hi) (h.fit hi)

variable [ClipAPI]

theorem raw_main (w t x) (hx : x ∈ p.K) :
    (main p γ b a).raw w t x = (p.rig b a).dF p.u w t x := by
  rw [main, LabelAPI.raw_eq, He.Damp.op_off, add_zero]
  exact (h.match_clip hi).deval (v := w) (ξ := 0) (h.ready t x hx)

theorem zero [RunAPI] (hn : (main p γ b a).NoTrail c 32 0)
    (w : Ground G) (hw : (Wave 32 (Iic 0)).mem w)
    (hc : w.Class 2 (Iic 0)) (hf : c.FitsOn (Iic 0) w)
    (he : ∀ t ≤ 0, ∀ x ∈ p.K, (p.rig b a).dF p.u w t x = 0) :
    ∀ t ≤ 0, w t = 0 := by
  obtain ⟨B, hb⟩ := hw
  intro t ht
  refine hn (((h.serve_main hi).trail_iff h.theater.toStatic).mpr
    ⟨hc, hf, fun t ht x hx => ?_, B, by simpa using hb.pair⟩) ht
  rw [h.raw_main hi w t x (h.inside hx), he t ht x (h.inside hx)]

variable [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]

theorem cold (hf : Breeze p θ 0.9) (he : p.ch = .e)
    {j : ℝ} (hj : j ∈ Icc 1 40) :
    (main p γ b a).Cold c p.P j 0 := by
  obtain ⟨ν, hn, hz⟩ := hf.wind
  have hm : Gear.Realizes p.P p.K ((p.rig b a).lc p.u) (main p γ b a).w :=
    Machine.realizes ⟨(h.est hi).region, (h.est hi).w_periodic⟩
      (fun t _ hx => (h.match_clip hi).lc (h.ready t _ hx))
  have hv : (p.rig b a).paint = Paint.basic (- -1) := by
    change p.paint = _
    rw [paint, he, neg_neg]; rfl
  have rates := ((h.boreas hi).season hi.compact).rates hi.damped.dry hv hz
    (hn.le.trans (by upar at hf.valid.tower)) le_rfl (by norm_num)
  refine h.theater.shop.cold_panel (h.theater.covers.trans h.inside)
    (hz.cold rates.1 hm ?_)
  have hj' : |j - 1/2| ≤ 40 := abs_le.mpr (by constructor <;> linarith only [hj.1, hj.2])
  have e := mul_le_mul hn.le hj' (abs_nonneg _) (by positivity)
  exact (add_le_add le_rfl e).trans_lt (by upar at hf.valid.tower)

end Seat

section
variable [ClipAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]

theorem Stage.role_main (h : Stage p γ c) (hf : Breeze p θ 0.9)
    (he : p.ch = .e) (hi : Install p b a) : Role (main p γ b a) c p.P 0 p.Ω where
  theater := h.theater
  accepts := h.accepts
  fit := h.fit hi
  est := h.est hi
  cold _ hj := h.cold hi hf he hj
  aperture := h.panel
  span := rfl
  confined i _ :=
    (((clip γ).duty (p.rig b a) p.u).delay_sender_subset _ i).trans hi.senders
  aural i _ :=
    (((clip γ).duty (p.rig b a) p.u).delay_sensor_subset _ i).trans (hi.sensors.trans h.window)

variable [RegAPI] [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI] [Reduced.ReducedAPI]

/-- Install allocator channels to stabilize the metric equation. -/
theorem Stage.obtain_main (h : Stage p γ c) (hf : Breeze p θ 0.9)
    (he : p.ch = .e) (hin : c.inner 0 ≠ ∅) (hb : p.Fits b) :
    ∃ a, p.Plays a ∧ (main p γ b a).NoTrail c 32 0 := by
  have ht := h.test h.zone h.eyes
  have hi : Install p b hush := ⟨h.toOk, hb, p.plays_hush⟩
  obtain ⟨a, ha, s⟩ := (h.role_main hf he hi).wire _ _ (fun e => (hin e).elim)
    h.zone.hears_plain (ht.voiceA.plays h.pos)
  have hi' : Install p b a := ⟨h.toOk, hb, ha⟩
  refine ⟨a, ha, s.stable h.theater (h.serve_main hi') (fun w t x hx => ?_)⟩
  rw [h.raw_main hi' w t x (h.inside hx), h.raw_main hi w t x (h.inside hx)]
  exact hi'.linear w t x (h.inside hx)

end

/-! ## The three preparation problems -/

structure Draft (p : House) (θ : Turf) (c : Shop) (σ : ℝ) : Prop extends
    Ok p, Breeze p θ σ where
  aperture : Aperture (met p.u) c p.P p.Ω
  eyes : Eyes p.ch p.u p.P p.Ω

def roomI : Set (V 4) := {z | rad (sp z) < 0.120}
def roomE : Set (V 4) := {z | rad (sp z) ∈ Ioo 0.138 cap}

structure West (p : House) (θ : Turf) : Prop extends Draft p θ shopI 1.1 where
  chamber : p.ch = .i
  domain : p.K = ki
  room : p.Ω ⊆ roomI
  out : Outflow (met p.u) (Icc 0.112 0.133)

structure Reverse (p : House) (θ : Turf) : Prop extends Draft p θ (shopR 0.120) 1.1 where
  chamber : p.ch = .e
  domain : p.K = ki
  room : p.Ω ⊆ roomI
  rim : Inflow (met p.u) (Icc 0.120 0.133)

structure East (p : House) (θ : Turf) (r : ℝ) : Prop extends Draft p θ (shopE cap) 0.9 where
  chamber : p.ch = .e
  domain : p.K = ke r
  room : p.Ω ⊆ roomE
  radius : r ∈ Icc 0.193 0.202
  rim : Outflow (met p.u) (Icc 0.123 0.140)
  edge : Outflow (met p.u) (Icc 0.182 r)

variable (p b a)

lemma shrink (he : p.ch = .i) :
    (p.setup b hush).shrink = p.rig b hush := by
  rw [rig, paint, he, p.xi_hush]; rfl

lemma expand (he : p.ch = .e) :
    (p.setup b a).expand (p.xi a) = p.rig b a := by
  rw [rig, paint, he]; rfl

lemma reverse (he : p.ch = .e) :
    (p.setup b hush).expand 0 = p.rig b hush :=
  p.xi_hush ▸ p.expand b hush he

variable {p b a}

namespace Install

theorem rightI (h : Install p b hush) (hs : p.Ω ⊆ roomI) :
    (p.setup b hush).RightI p.k p.P :=
  ⟨h.smooth, h.periodic, h.timed, rfl, h.locus.trans hs⟩

theorem rightE (h : Install p b a) (hs : p.Ω ⊆ roomE) :
    (p.setup b a).RightE p.k p.P :=
  ⟨h.smooth, h.periodic, h.timed, (h.locus.trans hs).trans
    (fun _ hz => ⟨hz.1, hz.2.trans (by norm_num [cap])⟩)⟩

theorem gauge_zero (h : Install p b a) (t x) (hx : x ∈ p.K) :
    (p.rig b a).C p.u t x = 0 := by
  simpa using h.gz (tx t x) (by simpa)

theorem eqn [WardAPI] (h : Install p b a) (t x) (hx : x ∈ p.K) :
    (p.rig b a).F p.u t x = 0 := by
  simpa using h.fz (tx t x) (by simpa)

theorem quiet (h : Install p b a) (he : p.Ω = ∅) :
    (p.setup b a).nx = 0 ∧ (p.setup b a).nc = 0 ∧ (p.setup b a).na = 0 :=
  ⟨h.fits.1.quiet he, h.fits.2.quiet he, Wired.quiet h.plays he⟩

end Install

namespace Ok

variable (h : Ok p)
include h

theorem per : p.u.Per univ :=
  fun _ _ => h.regular.per _

theorem good_tx (t x) (hx : x ∈ p.K) : Reduced.Good (p.u t x) := by
  simpa using h.good (tx t x) (by simpa)

theorem ready [ClipAPI] : ∃ γ, Ready γ p.K p.u :=
  (ClipAPI.eventually_ready h.compact h.regular.cd.continuous h.pos h.period h.good_tx).exists

theorem efflux [PanelAPI] (hr : Ready γ p.K p.u) {σ : ℝ} {J}
    (hk : ∀ x, rad x ∈ J → x ∈ p.K)
    (hf : ∀ z, rad (sp z) ∈ J →
      (Cone.ofSlice (met p.u z)).temporal (σ • grad (fun y => rad (sp y)) z)) :
    Efflux (panelMet γ p.u) σ J :=
  PanelAPI.efflux_panel (fun _ _ hx => hr _ _ (hk _ hx))
    ⟨fun _ hz => (Reduced.sliced_decode _).mpr (h.good _ (hk _ hz)), hf⟩

end Ok

/-! ### West -/

namespace West

variable (h : West p θ)
include h

theorem hall (hi : Install p b hush) :
    HallI (p.setup b hush) p.u p.k p.P :=
  ⟨hi.rightI h.room, h.regular, h.period, h.domain ▸ h.good_tx, h.out⟩

variable [PanelAPI]

theorem stage (hr : Ready γ p.K p.u) : Stage p γ shopI :=
  ⟨⟨h.toOk, hr, theaterI, ⟨_, PanelAPI.acceptsI⟩,
    PanelAPI.pastI h.out (h.domain ▸ hr) h.per, Shop.past_empty,
    by rw [pitchI, h.domain], h.aperture.sub⟩, h.aperture, h.eyes⟩

variable [ClipAPI] [RegAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]
  [WardAPI] [Coord.CK_API] [GeometryAPI] [Weak.API]

theorem prepare : ∃ b, Install p b hush ∧ ArmorI θ (p.setup b hush) p.u p.P := by
  obtain ⟨γ, hr⟩ := h.ready
  have g := h.stage hr
  obtain ⟨b, hb, hn⟩ := g.obtain_aux h.toBreeze
  have hi : Install p b hush := ⟨h.toOk, hb, p.plays_hush⟩
  refine ⟨b, hi, ?_, h.domain ▸ h.wind, ?_⟩
  · rw [p.shrink b h.chamber]
    exact h.domain ▸ hi.damped
  · rw [p.shrink b h.chamber]
    exact h.domain ▸ g.armored hi (hn hush hi.plays)

end West

/-! ### Reverse -/

namespace Reverse

variable [PanelAPI] (h : Reverse p θ)
include h

theorem flow (hr : Ready γ p.K p.u) : Efflux (panelMet γ p.u) (-1) (Icc 0.120 0.133) :=
  h.efflux hr (fun _ hx => by rw [h.domain]; exact hx.2)
    (fun _ hz => by rw [neg_one_smul]; exact h.rim _ hz)

theorem stage (hr : Ready γ p.K p.u) : Stage p γ (shopR 0.120) := by
  have hf := h.flow hr
  have g : {(0.120 : ℝ)} ⊆ Icc 0.120 0.133 := by norm_num
  exact ⟨⟨h.toOk, hr, theaterR, ⟨_, acceptsR⟩, Shop.past_univ,
    PanelAPI.past_outer (by norm_num) (by norm_num) (panel_per _ h.per)
      ⟨fun _ hz => hf.sliced _ (g hz), fun _ hz => hf.temporal _ (g hz)⟩,
    by rw [h.domain]; exact staticR.pitch_sub, h.aperture.sub⟩, h.aperture, h.eyes⟩

variable [ClipAPI] [RegAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]
  [WardAPI] [Coord.CK_API] [GeometryAPI] [Weak.API] [GridAPI]

theorem prepare :
    ∃ i : Setup, i.RightI p.k p.P ∧
      (∀ t x, x ∈ ki → (i.expand 0).C p.u t x = 0) ∧
      (∀ t x, x ∈ ki → (i.expand 0).F p.u t x = 0) ∧
      (i.expand 0).Damped p.P p.u ki ∧
      (i.expand 0).Counter p.u := by
  obtain ⟨γ, hr⟩ := h.ready
  have g := h.stage hr
  obtain ⟨b, hb, hn⟩ := g.obtain_aux h.toBreeze
  have hi : Install p b hush := ⟨h.toOk, hb, p.plays_hush⟩
  refine ⟨p.setup b hush, hi.rightI h.room, ?_⟩
  rw [p.reverse b h.chamber, ← h.domain]
  refine ⟨hi.gauge_zero, hi.eqn, hi.damped, ?_⟩
  intro i w T hc hb hz he
  have m := g.role_aux h.toBreeze hi i
  refine m.toCast.reverse m.aural (fun j hj => (m.confined j hj).trans h.room)
    (by rw [aux_g]; exact h.flow hr) (hn hush hi.plays i)
    ⟨hc, hb, hz, fun z ht hx => ?_⟩
  exact (g.raw_aux hi i w (z 0) _ (h.domain.symm ▸ hx)).trans (he z ht hx)

end Reverse

/-! ### East -/

namespace East

variable {r : ℝ} (h : East p θ r)
include h

theorem allowed : Allowed r :=
  ⟨le_trans (by norm_num) h.radius.1, h.radius.2.trans (by norm_num)⟩

theorem wide : cap ≤ r :=
  le_trans (by norm_num [cap]) h.radius.1

theorem hall (hi : Install p b a) :
    HallE (p.setup b a) (p.xi a) r p.u p.k p.P :=
  ⟨⟨hi.rightE h.room, hi.valid, h.radius, h.domain ▸ h.good_tx, h.rim, h.edge⟩,
    h.regular, h.period⟩

variable [PanelAPI]

theorem flow (hr : Ready γ p.K p.u) : Efflux (panelMet γ p.u) 1 (Icc cap r) :=
  h.efflux hr
    (fun _ hx => by rw [h.domain]; exact ⟨le_trans (by norm_num [cap]) hx.1, hx.2⟩)
    (fun _ hz => by rw [one_smul]; exact h.edge _ ⟨le_trans (by norm_num [cap]) hz.1, hz.2⟩)

variable [ClipAPI]

theorem seat (hr : Ready γ p.K p.u) {s : ℝ} (hl : cap ≤ s) (hs : s ≤ r) :
    Seat p γ (shopE s) := by
  have ha : Allowed s := ⟨allowed_cap.1.trans hl, hs.trans h.allowed.2⟩
  have sub : ke s ⊆ p.K := by rw [h.domain]; exact fun _ hx => ⟨hx.1, hx.2.trans hs⟩
  have hi := h.mute_install
  have g := harbor_east (h.hall hi).studio h.per ⟨ha.1, hs⟩
    (b := 0.130) (by constructor <;> norm_num)
    (fun _ hz => ((h.room (hi.locus (.inl hz))).2.le.trans hl))
    (fun _ _ hx => hr _ _ (sub hx))
  refine ⟨h.toOk, hr, theaterE ha,
    ⟨_, PanelAPI.acceptsE ⟨le_trans (by norm_num) ha.1, ha.2⟩⟩,
    g.out, g.inlet, (static_e ha).pitch_sub.trans sub, fun _ hz => ?_⟩
  have hk := h.room hz
  exact (pitchE ha).mpr ⟨le_trans (by norm_num) hk.1.le, hk.2.le.trans hl⟩

theorem stage (hr : Ready γ p.K p.u) : Stage p γ (shopE cap) :=
  ⟨h.seat hr le_rfl h.wide, h.aperture, h.eyes⟩

variable [RegAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]
  [WardAPI] [Coord.CK_API] [GeometryAPI] [Weak.API]
  [GridAPI] [Reduced.ReducedAPI]

theorem prepare :
    ∃ b a, Install p b a ∧ ArmorE θ (p.setup b a) (p.xi a) r p.u p.P := by
  obtain ⟨γ, hr⟩ := h.ready
  have g := h.stage hr
  have f := h.seat hr h.wide le_rfl
  -- X, C.
  obtain ⟨b, hb, hn⟩ := g.obtain_aux h.toBreeze.aux
  -- Allocator.
  have inlet : (shopE cap).inner 0 ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨0, mem_ball.mpr ((torRad_le _).trans_lt (by norm_num))⟩
  obtain ⟨a, ha, hna⟩ := g.obtain_main h.toBreeze h.chamber inlet hb
  have hi : Install p b a := ⟨h.toOk, hb, ha⟩
  have hm : p.Ω ⊆ {z | rad (sp z) < cap} := fun _ hz => (h.room hz).2
  refine ⟨b, a, hi, ⟨?_, h.domain ▸ h.wind, ?_⟩, ?_⟩
  · rw [p.expand b a h.chamber, ← h.domain]; exact hi.damped
  · have m := g.role_main h.toBreeze h.chamber hi
    rw [p.expand b a h.chamber, ← h.domain]
    exact f.zero hi (m.enlarge m.aural (fun j hj => (m.confined j hj).trans hm)
      h.allowed h.wide (h.flow hr) (f.fit hi) hna)
  · rw [p.expand b a h.chamber, ← h.domain]
    refine f.armored hi (fun i => ?_)
    have m := g.role_aux h.toBreeze.aux hi i
    exact m.enlarge m.aural (fun j hj => (m.confined j hj).trans hm)
      h.allowed h.wide (by rw [aux_g]; exact h.flow hr) (f.serve_aux hi i).fit (hn a ha i)

end East
end House

/-! ## Shapes of the feedback aperture

For later use: topological and measure lemmas on chambers cut by
radial fronts. We can puncture along finitely many rails without
changing the connectivity and closure.
-/

namespace Shapes

open MeasureTheory

variable {Ω : Set (V 4)}

theorem tube_null {s : Set (V 3)} (h : IsClosed s) (hn : volume s = 0) :
    volume (tube s) = 0 := by
  rw [← Feedback.tx_volume.measure_preimage
    (h.preimage continuous_sp).measurableSet.nullMeasurableSet]
  have e : (fun p : ℝ × V 3 => tx p.1 p.2) ⁻¹' sp ⁻¹' s = univ ×ˢ s := by ext; simp
  rw [e, Measure.prod_prod, hn, mul_zero]

theorem rank : 1 < Module.rank ℝ (V 3) :=
  Module.one_lt_rank_of_one_lt_finrank (by simp [V])

/-- Connectedness survives removing a thin set provided we retain
local connectedness across it. -/
theorem thinner {s t : Set (V 4)} (hs : IsPreconnected s) (ht : t ⊆ s)
    (hd : s ⊆ closure t)
    (hl : ∀ x ∈ s, ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ t)) :
    IsPreconnected t := by
  intro u v hu hv h ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  have hc : s ⊆ closure (t ∩ u) ∪ closure (t ∩ v) := by
    rwa [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left h]
  obtain ⟨z, hz, hzu, hzv⟩ := (isPreconnected_closed_iff.mp hs) _ _
    isClosed_closure isClosed_closure hc ⟨x, ht hx, subset_closure ⟨hx, hxu⟩⟩
      ⟨y, ht hy, subset_closure ⟨hy, hyv⟩⟩
  obtain ⟨U, hU, hh⟩ := hl z hz
  obtain ⟨a, ha, hat, hau⟩ := mem_closure_iff_nhds.mp hzu U hU
  obtain ⟨b, hb, hbt, hbv⟩ := mem_closure_iff_nhds.mp hzv U hU
  obtain ⟨c, ⟨_, hc⟩, hcu, hcv⟩ := hh u v hu hv (inter_subset_right.trans h)
    ⟨a, ⟨ha, hat⟩, hau⟩ ⟨b, ⟨hb, hbt⟩, hbv⟩
  exact ⟨c, hc, hcu, hcv⟩

variable {R : Set (V 3)}

theorem ball_diff (h : R.Finite) (x : V 3) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ R) := by
  let e : V 3 ≃ₜ Metric.ball x r :=
    Homeomorph.unitBall.trans
      (OpenPartialHomeomorph.unitBallBall x r hr).toHomeomorphSourceTarget
  let f := fun y => (e y).val
  have eq : Metric.ball x r \ R = f '' (f ⁻¹' R)ᶜ := by
    refine Subset.antisymm (fun y hy => ⟨e.symm ⟨y, hy.1⟩, ?_, by simp [f]⟩) ?_
    · simpa [f] using hy.2
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(e y).property, hy⟩
  rw [eq]
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  exact ((h.countable.preimage hi).isConnected_compl_of_one_lt_rank rank).isPreconnected.image _
    e.continuous.subtype_val.continuousOn

theorem rail_null (h : R.Finite) : volume (tube R) = 0 :=
  tube_null h.isClosed (h.countable.measure_zero _)

theorem rail_dense (ho : IsOpen Ω) (h : R.Finite) :
    closure (Ω \ tube R) = closure Ω := by
  refine Subset.antisymm (closure_mono sdiff_subset)
    (closure_minimal (fun x hx => mem_closure_iff.mpr ?_) isClosed_closure)
  intro U hU hxU
  by_contra hn
  exact ((hU.inter ho).measure_pos volume ⟨x, hxU, hx⟩).ne'
    (measure_mono_null (fun y hy => by_contradiction fun e =>
      hn ⟨y, hy.1, hy.2, e⟩) (rail_null h))

theorem rails (ho : IsOpen Ω) (hc : IsPreconnected Ω) (h : R.Finite) :
    IsPreconnected (Ω \ tube R) := by
  refine thinner hc sdiff_subset ((rail_dense ho h).symm ▸ subset_closure) (fun x hx => ?_)
  let e := (txCLE 3).symm
  obtain ⟨r, hr, g⟩ := Metric.mem_nhds_iff.mp <|
    e.symm.continuous.continuousAt (x := e x) (ho.mem_nhds (by simpa))
  let U := e ⁻¹' Metric.ball (e x) r
  have u : U ⊆ Ω := fun y hy => by simpa using g (a := e y) hy
  have eq : U ∩ (Ω \ tube R) =
      e.symm '' (Metric.ball (x 0) r ×ˢ (Metric.ball (sp x) r \ R)) := by
    rw [← inter_sdiff_assoc, inter_eq_self_of_subset_left u,
      ContinuousLinearEquiv.image_eq_preimage_symm]
    ext y
    simp [U, tube, e, Metric.mem_ball, Prod.dist_eq, and_assoc]
    rfl
  refine ⟨U, e.continuous.continuousAt (Metric.ball_mem_nhds _ hr), ?_⟩
  rw [eq]
  exact ((convex_ball _ _).isPreconnected.prod (ball_diff h _ hr)).image _ e.symm.continuous.continuousOn

variable {f : RadGraph} {b : ℝ}

def inner (f : RadGraph) := {z | f.gap z < 0}
def outer (f : RadGraph) (b : ℝ) := {z | 0 < f.gap z ∧ rad (sp z) < b}
def sphere (b : ℝ) : RadGraph := ⟨fun _ => b⟩

abbrev Graph (f : RadGraph) : Prop := f.Reg 2 univ

theorem sphere_reg (h : 0 < b) : Graph (sphere b) :=
  ⟨fun _ _ => h, fun _ _ => contDiffAt_const⟩

namespace Graph

variable (h : Graph f)
include h

theorem null : volume {z | f.gap z = 0} = 0 := by
  let s := (Metric.sphere (0 : V 3) 1)
  have hn : volume (tube s) = 0 := tube_null Metric.isClosed_sphere (volume.addHaar_sphere _ _)
  have hd : DifferentiableOn ℝ f.proj (tube s) := by
    intro z hz
    refine ((h.cd_proj trivial (norm_pos_iff.mp ?_)).differentiableAt (by decide)).differentiableWithinAt
    rw [← dist_zero_right, Metric.mem_sphere.mp hz]; norm_num
  refine measure_mono_null (fun z hz => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hn)
  have hp := norm_pos_iff.mpr (h.sp_ne trivial hz)
  refine ⟨tx (z 0) (‖sp z‖⁻¹ • sp z), ?_, Eq.trans ?_ (RadGraph.proj_eq hz)⟩
  · rw [tube, mem_preimage, sp_tx, Metric.mem_sphere, dist_zero_right,
      norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  · simp [RadGraph.proj, RadGraph.base, angle_smul (inv_pos.mpr hp)]

theorem open_inner : IsOpen (inner f) :=
  isOpen_iff_mem_nhds.mpr (fun _ => h.eventually_neg trivial)

theorem open_pos : IsOpen {z | 0 < f.gap z} :=
  isOpen_iff_mem_nhds.mpr (fun _ => h.eventually_pos trivial)

theorem open_outer : IsOpen (outer f b) :=
  h.open_pos.inter (isOpen_Iio.preimage (continuous_rad.comp continuous_sp))

variable {t : ℝ} {x : V 3} {z : V 4}

theorem radial_inner (hx : rad x = 1) {r} (hr : r ∈ Ico 0 (f.r (t, x))) :
    tx t (r • x) ∈ inner f := by
  rw [inner, mem_ofPred, RadGraph.gap_tx, sub_neg, rad_smul, hx, mul_one, abs_of_nonneg hr.1]
  rcases hr.1.eq_or_lt with e|e
  · rw [← e]; exact h.pos trivial (rad_angle _)
  rw [angle_smul e, angle_eq hx]
  exact hr.2

theorem radial_outer (hx : rad x = 1) {r} (hr : r ∈ Ioo (f.r (t, x)) b) :
    tx t (r • x) ∈ outer f b := by
  have hp := (h.pos trivial hx).trans hr.1
  rw [outer, mem_ofPred, RadGraph.gap_tx, sp_tx, sub_pos, rad_smul, hx,
    mul_one, abs_of_pos hp, angle_smul hp, angle_eq hx]
  exact hr

omit h in
theorem radial_closure {D : Set ℝ}
    (hz : rad (sp z) ∈ closure D)
    (hr : ∀ r ∈ D, tx (z 0) (r • angle (sp z)) ∈ Ω) :
    z ∈ closure Ω := by
  have g : Continuous (fun r : ℝ => tx (z 0) (r • angle (sp z))) :=
    (txCLE 3).continuous.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
  simpa using MapsTo.closure (fun _ => hr _) g hz

theorem closure_inner : closure (inner f) = {z | f.gap z ≤ 0} := by
  refine Subset.antisymm (closure_minimal (fun z hz => (show f.gap z < 0 from hz).le)
    (by simpa only [compl_ofPred, not_lt] using h.open_pos.isClosed_compl)) (fun z hz => ?_)
  refine radial_closure ?_ (fun _ => h.radial_inner (rad_angle _))
  rw [closure_Ico (h.pos trivial (rad_angle _)).ne]
  exact ⟨rad_nonneg _, sub_nonpos.mp hz⟩

theorem closure_outer (hb : ∀ t x, rad x = 1 → f.r (t, x) < b) :
    closure (outer f b) = {z | 0 ≤ f.gap z ∧ rad (sp z) ≤ b} := by
  have hc : IsClosed {z | 0 ≤ f.gap z} := by
    simpa only [inner, compl_ofPred, not_lt] using h.open_inner.isClosed_compl
  refine Subset.antisymm (closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
    (hc.inter (isClosed_Iic.preimage (continuous_rad.comp continuous_sp)))) (fun z hz => ?_)
  refine radial_closure ?_ (fun _ => h.radial_outer (rad_angle _))
  rw [closure_Ioo (hb _ _ (rad_angle _)).ne]
  exact ⟨sub_nonneg.mp hz.1, hz.2⟩

theorem null_inner : volume (frontier (inner f)) = 0 := by
  rw [frontier, h.closure_inner, h.open_inner.interior_eq]
  exact measure_mono_null (fun _ hz => le_antisymm hz.1 (not_lt.mp hz.2)) h.null

theorem null_outer (hb : ∀ t x, rad x = 1 → f.r (t, x) < b) :
    volume (frontier (outer f b)) = 0 := by
  have bp : 0 < b :=
    (h.pos (mem_univ 0) (rad_angle 0)).trans (hb _ _ (rad_angle _))
  rw [frontier, h.closure_outer hb, h.open_outer.interior_eq]
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h.null (sphere_reg bp).null)
  rcases hz.1.1.eq_or_lt with e|e
  · exact .inl e.symm
  · exact .inr (sub_eq_zero.mpr (hz.1.2.antisymm (not_lt.mp fun g => hz.2 ⟨e, g⟩)))

theorem rail_null_inner (hr : R.Finite) :
    volume (frontier (inner f \ tube R)) = 0 := by
  rw [frontier, rail_dense h.open_inner hr,
    (h.open_inner.sdiff (hr.isClosed.preimage continuous_sp)).interior_eq]
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h.null_inner (rail_null hr))
  by_cases hy : z ∈ tube R
  · exact .inr hy
  · exact .inl ⟨hz.1, fun e => hz.2 ⟨interior_subset e, hy⟩⟩

variable {T D : Set ℝ}

omit h in
theorem angles : IsPreconnected {x : V 3 | rad x = 1} := by
  have e : angle '' ({0}ᶜ) = {x | rad x = 1} := by
    refine Subset.antisymm (image_subset_iff.mpr fun x _ => rad_angle x)
      (fun x hx => ⟨x, ?_, angle_eq hx⟩)
    exact rad_pos_iff.mp (by rw [show rad x = 1 from hx]; norm_num)
  rw [← e]
  exact (isConnected_compl_singleton_of_one_lt_rank rank 0).isPreconnected.image _
    (fun _ hx => (contDiffAt_angle (k := 0) hx).continuousAt.continuousWithinAt)

theorem connected (ht : IsPreconnected T) (hd : IsPreconnected D)
    (p : ℝ × ℝ → ℝ) (hc : Continuous p)
    (hm : ∀ t x, rad x = 1 → ∀ r ∈ (fun y => p (f.r (t, x), y)) '' D, tx t (r • x) ∈ Ω)
    (hs : ∀ z ∈ Ω, rad (sp z) ∈ (fun y => p (f.r (RadGraph.base z), y)) '' D) :
    IsPreconnected (sector Ω T) := by
  let S := (T ×ˢ {x : V 3 | rad x = 1}) ×ˢ D
  let q (v : (ℝ × V 3) × ℝ) := tx v.1.1 (p (f.r v.1, v.2) • v.1.2)
  have e : q '' S = sector Ω T := by
    refine Subset.antisymm (image_subset_iff.mpr (fun v hv =>
      ⟨hm _ _ hv.1.2 _ ⟨_, hv.2, rfl⟩, hv.1.1⟩)) (fun z hz => ?_)
    obtain ⟨y, hy, he⟩ := hs z hz.1
    refine ⟨(RadGraph.base z, y), ⟨⟨hz.2, rad_angle _⟩, hy⟩, ?_⟩
    dsimp only at he
    rw [show q _ = tx (z 0) (p (f.r (RadGraph.base z), y) • angle (sp z)) from rfl,
      he, rad_smul_angle, tx_sp]
  rw [← e]
  refine ((ht.prod angles).prod hd).image q (fun v hv => ContinuousAt.continuousWithinAt ?_)
  have hr : ContinuousAt (fun w => f.r w.1) v :=
    (h.cd trivial hv.1.2).continuousAt.comp (f := Prod.fst) (x := v) continuousAt_fst
  refine (txCLE 3).continuous.continuousAt.comp (x := v) (f :=
    fun v => (v.1.1, p (f.r v.1, v.2) • v.1.2)) ?_
  exact continuousAt_fst.fst.prodMk
    ((hc.continuousAt.comp (hr.prodMk continuousAt_snd)).smul continuousAt_fst.snd)

theorem conn_inner (ht : IsPreconnected T) : IsPreconnected (sector (inner f) T) := by
  have eq (r : ℝ) (hr : 0 < r) : (fun y => r*y) '' Ico 0 1 = Ico 0 r := by
    simpa using image_affine_Ico hr 0 0 1
  refine h.connected ht (isPreconnected_Ico (a := 0) (b := 1)) (fun z => z.1*z.2)
    (continuous_fst.mul continuous_snd) ?_ ?_
  · intro t x hx
    rw [eq _ (h.pos trivial hx)]
    exact fun _ => h.radial_inner hx
  · intro z hz
    rw [RadGraph.base, eq _ (h.pos trivial (rad_angle _))]
    exact ⟨rad_nonneg _, sub_neg.mp hz⟩

theorem conn_outer (hb : ∀ t x, rad x = 1 → f.r (t, x) < b)
    (ht : IsPreconnected T) : IsPreconnected (sector (outer f b) T) := by
  have eq (r : ℝ) (hr : r < b) : (fun y => (b-r)*y+r) '' Ioo 0 1 = Ioo r b := by
    simpa using image_affine_Ioo (sub_pos.mpr hr) r 0 1
  refine h.connected ht (isPreconnected_Ioo (a := 0) (b := 1)) (fun z => (b-z.1)*z.2+z.1)
    (((continuous_const.sub continuous_fst).mul continuous_snd).add continuous_fst) ?_ ?_
  · intro t x hx
    rw [eq _ (hb _ _ hx)]
    exact fun _ => h.radial_outer hx
  · intro z hz
    rw [RadGraph.base, eq _ (hb _ _ (rad_angle _))]
    exact ⟨sub_pos.mp hz.1, hz.2⟩

theorem rail_conn_inner (ho : IsOpen T) (ht : IsPreconnected T) (hr : R.Finite) :
    IsPreconnected (sector (inner f \ tube R) T) := by
  have e : sector (inner f \ tube R) T = sector (inner f) T \ tube R :=
    Set.ext fun _ => and_right_comm
  rw [e]
  exact rails (h.open_inner.inter (ho.preimage (continuous_apply _))) (h.conn_inner ht) hr

end Graph
end Shapes

/-! ## Counter preparation (Ir)

The aperture can be the entire interior in reverse preparation. The required witness condition is
exclusion on interior slabs of length at least .1.
-/

open Shapes House

lemma room_eq : roomI = inner (sphere 0.120) :=
  Set.ext fun z => show rad (sp z) < 0.120 ↔ rad (sp z) - 0.120 < 0 from sub_neg.symm

theorem apertureR [PanelAPI] (g : V 4 → Mat 4 4) (P : ℝ) :
    Aperture g (shopR 0.120) P roomI := by
  have hg := sphere_reg (by norm_num : (0 : ℝ) < 0.120)
  refine ⟨room_eq.symm ▸ hg.open_inner, ?_, room_eq.symm ▸ hg.null_inner, ?_, ?_⟩
  · simp [roomI, sp_add]
  · exact fun z hz => pitchR.mpr (show rad (sp z) < _ from hz).le
  · refine .inr (.inl (fun z hz => (hz.2 ?_).elim))
    rw [room_eq, hg.closure_inner]
    exact sub_nonpos.mpr (pitchR.mp hz.1)

end PB

open PB PB.House PB.Shapes

public theorem counterApi [PanelAPI] [ClipAPI] [RegAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]
  [WardAPI] [Coord.CK_API] [GeometryAPI] [Weak.API] [GridAPI] [BareAPI] : CounterAPI where
  prepare {u θ P ν} k hk hθ hl hu pu gu hi hv hz hn hw := by
    obtain ⟨s, hb, hd, hg⟩ := BareAPI.reverse k (hu.of_le (by gcongr; norm_num)) pu gu
      (zero_lt_one.trans_le hl)
    let p : House := ⟨.e, P, k, u, ki, s, roomI⟩
    have ns (a b : ℝ) (h : a + 0.1 ≤ b) :
        Coord.NoHomothety (physical .e u) (sector roomI (Ioo a b)) := by
      have e : sector roomI (Ioo a b) = {z | z 0 ∈ Ioo a b ∧ rad (sp z) < 0.120} :=
        Set.ext fun _ => and_comm
      rw [e]
      exact hw _ _ h
    have he : Eyes .e u P roomI :=
      ⟨room_eq.symm ▸ (sphere_reg (by norm_num)).conn_inner isPreconnected_Ioo,
        ns 0 _ (by linarith only [hl]), (ns _ _ (by linarith only [hl])).noKilling⟩
    have ok : Ok p :=
      ⟨by simp only [p]; exact_mod_cast hk, hl, hu.of_le (by simp [p]), pu,
        hb.smooth.localS, hb.periodic.localS, isCompact_ki, fun _ => closure_sp_ki,
        fun z hz => (show rad (sp z) < _ from hz).le.trans (by norm_num),
        fun _ => gu _ _, hv, fun _ => hg _ _, hd⟩
    have hh : Reverse p θ :=
      ⟨⟨ok, ⟨hθ, _, hn, hz⟩, apertureR _ _, he⟩, rfl, rfl, Subset.rfl, hi⟩
    exact hh.prepare

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.counterApi

end

/-!
# Preparation at a heart (Ha3, Xg)

At a vacuum geometry with chamber metrics in reduced variables
and all the geometry requirements, we now build settings in both chambers.
This is the feedback construction in its geometric context. We

* verify the causal and Killing-field hypotheses on the shrinking
  and expanding apertures; in creased geometry use instead the
  pin-narrowing criterion in expansion;
* use the damping, frequency control and bare gauge preparation;
* prepare in each chamber, keeping compatibility.

The shell may also have a filled-hole comparison metric.
We use that the actual metric has the interior geometry we need (outward
finite propagation applies strictly outside the sheet).
-/

open Set Filter Ground Ultra EAlg
open scoped ContDiff Topology

open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace PB

open Shapes House Cal Geometry

variable {s : Shell} {ch : Cyl.Ch} {c : Shop} {Ω : Set (V 4)}
  {φ : Farm} {r : ℝ}

def level : Cyl.Ch → ℝ
  | .i => 0.099
  | .expanding _ | .d => 0.181

structure Sky (s : Shell) (ch : Cyl.Ch) (c : Shop) (Ω : Set (V 4)) : Prop
    extends Aperture (Cyl.back ch s.g) c s.P Ω where
  conn (a b) : IsPreconnected (sector Ω (Ioo a b))
  band : Ω = ∅ ∨ ∀ z, |rad (sp z) - level ch| < 0.0001 → z ∈ Ω

def inside (s : Shell) (R : Set (V 3)) :=
  inner s.sheet.radGraph \ tube R

abbrev front (s : Shell) := edge s.e World.rim World.stop

def outside (s : Shell) :=
  Shapes.outer (front s).radGraph cap

lemma gap_periodic {d : Geometry.Sheet} {g P} (h : d.Periodic g P) (z) :
    d.radGraph.gap (z + tx P 0) = d.gap z := by
  simp only [Sheet.gap, RadGraph.gap, Sheet.radGraph, RadGraph.base,
    sp_add, sp_tx, add_zero, Pi.add_apply]
  change _ - (d.shift P).r (z 0) (angle (sp z)) = _
  rw [h.sheet]

/-! ## Shrinking aperture -/

section

variable [SiteCore] [HeaderFace] {R : Set (V 3)} (h : Header φ r s)
include h

lemma band_i (z : V 4) :
    s.sheet.radGraph.r (RadGraph.base z) ∈ Ioo 0.0995 0.104 :=
  h.front.band _ _

lemma below {z} (hz : 0 ≤ s.sheet.gap z) : φ.rho < rad (sp z) :=
  h.farm.rho_lt.trans ((lt_trans (by norm_num) (band_i h z).1).trans_le (sub_nonneg.mp hz))

lemma only_i :
    s.sheet.Only s.i (shell 0 Sector.R ∩ s.sheet.exterior (-1)) := by
  refine h.only.mono fun z hz => ⟨hz.1, h.notMem_dirty (below h ?_).le⟩
  simpa only [Sheet.exterior, mem_ofPred, neg_neg, one_mul] using hz.2

lemma graph_i : Graph s.sheet.radGraph :=
  h.setting.valid.radGraph_reg

lemma room_i : inside s R ⊆ roomI :=
  fun z hz => (sub_neg.mp hz.1).trans ((band_i h z).2.trans (by norm_num))

variable [Sheet.BasinAPI] (hr : R.Finite)
include hr

theorem exit_i : Exit s.i ki (inside s R) := by
  intro L hc hs
  have g := graph_i h
  rw [inside, rail_dense g.open_inner hr, g.closure_inner] at hs
  have hp (z) (hz : z ∈ L) : 0 < s.sheet.gap z := not_le.mp (hs hz).2
  rcases L.eq_empty_or_nonempty with he|hne
  · exact ⟨0, fun _ hz => (he ▸ hz).elim⟩
  have cg : ContinuousOn s.sheet.gap L := fun z hz =>
    (g.cd_gap trivial
      (rad_pos_iff.mp (h.farm.rho_pos.trans (below h (hp z hz).le)))).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn hne cg
  obtain ⟨D, hd⟩ := h.setting.lifetime (.inl rfl) h.gentle.gentle_strict (only_i h) _ (hp x hx)
  refine ⟨D, fun y hy z e => hd _ _ (Lor.Causal.mono e ?_) (fun _ => hm hy) (by norm_num)⟩
  exact fun u hu => ⟨rad_nonneg _, (show rad (sp u) ≤ 0.133 from hu).trans (by norm_num [Sector.R])⟩

theorem sky_i [PanelAPI] (hb : ∀ x ∈ R, rad x < φ.rho) : Sky s .i shopI (inside s R) where
  isOpen := (graph_i h).open_inner.sdiff (hr.isClosed.preimage continuous_sp)
  period z := by
    change (_ ∧ _) ↔ (_ ∧ _)
    simp only [Shapes.inner, tube, mem_ofPred,
      gap_periodic h.setting.periodic, mem_preimage, sp_add, sp_tx, add_zero]
  null := (graph_i h).rail_null_inner hr
  sub := by
    rw [pitchI]
    exact fun z hz => (show rad (sp z) < 0.120 from room_i h hz).le.trans (by norm_num)
  geometry := .inl ⟨rfl, by rw [pitchI]; exact exit_i h hr⟩
  conn _ _ := (graph_i h).rail_conn_inner isOpen_Ioo isPreconnected_Ioo hr
  band := .inr (by
    intro z hz
    rw [level, abs_lt] at hz
    exact ⟨sub_neg.mpr (lt_trans (by linarith only [hz.2]) (band_i h z).1),
      fun he => ((hb _ he).trans h.farm.rho_lt).not_ge (by linarith only [hz.1])⟩)

end

/-! ## Expanding aperture -/

section

lemma pitch_sub [PanelAPI] :
    tube (pitch (shopE cap)) ⊆ shell World.rim World.stop := by
  intro z hz
  obtain ⟨hx, hy⟩ := (pitchE allowed_cap).mp hz
  exact ⟨le_trans (by norm_num [World.rim]) hx, hy.trans (by norm_num [World.stop, cap])⟩

structure Edge (s : Shell) : Prop extends
    Sheet.Edge (front s) s.e World.rim World.stop where
  periodic : (front s).Periodic s.e s.P
  band : ∀ t x, (front s).r t x ∈ Ioo 0.14 0.18

namespace Edge

variable (h : Edge s)
include h

lemma range (z : V 4) :
    (front s).radGraph.r (RadGraph.base z) ∈ Ioo 0.14 0.18 :=
  h.band _ _

lemma high (t x) (_ : rad x = 1) : (front s).radGraph.r (t, x) < cap :=
  (h.band t x).2.trans (by norm_num [cap])

lemma graph : Graph (front s).radGraph :=
  h.radGraph_reg

lemma room : outside s ⊆ roomE :=
  fun z hz => ⟨lt_trans (by norm_num) ((h.range z).1.trans (sub_pos.mp hz.1)), hz.2⟩

variable [PanelAPI] [Sheet.BasinAPI]

lemma rise : Rise s.e (pitch (shopE cap)) (outside s) := by
  intro z hz
  rw [outside, h.graph.closure_outer h.high] at hz
  have hneg : (front s).gap z < 0 :=
    not_le.mp fun e => hz.2 ⟨e, ((pitchE allowed_cap).mp hz.1).2⟩
  obtain ⟨T, ht⟩ := h.finite z hneg
  refine ⟨z 0 - T, fun y e =>
    ⟨?_, sub_le_sub_left (ht y (Lor.Causal.mono e pitch_sub)) _⟩⟩
  have hy := (h.gap_causal h.face e).1 hneg
  exact fun g => hy.not_ge g.1.le

theorem sky : Sky s .e (shopE cap) (outside s) where
  isOpen := h.graph.open_outer
  period z := by simp [outside, Shapes.outer, gap_periodic h.periodic, sp_add]
  null := h.graph.null_outer h.high
  sub _ hz := (pitchE allowed_cap).mpr
    ⟨le_trans (by norm_num) (h.room hz).1.le, hz.2.le⟩
  geometry := .inr (.inl h.rise)
  conn _ _ := h.graph.conn_outer h.high isPreconnected_Ioo
  band := .inr (by
    intro z hz
    rw [level, abs_lt] at hz
    exact ⟨sub_pos.mpr ((h.range z).2.trans (by linarith only [hz.1])),
      by unfold cap; linarith only [hz.2]⟩)

end Edge

variable [PanelAPI]

lemma pitch_ke (hr : cap ≤ r) : pitch (shopE cap) ⊆ ke r := by
  intro x hx
  obtain ⟨ha, hb⟩ := (pitchE allowed_cap).mp hx
  exact ⟨le_trans (by norm_num) ha, hb.trans hr⟩

lemma pitch_compact : IsCompact (pitch (shopE cap)) := by
  refine (isCompact_ke cap).of_isClosed_subset ?_ (pitch_ke le_rfl)
  rw [show pitch (shopE cap) = rad ⁻¹' (Icc 0.130 cap)
    from Set.ext fun _ => pitchE allowed_cap]
  exact isClosed_Icc.preimage continuous_rad

variable [SiteCore] [SiteBridge] [HeaderWorld] (h : Heart φ r s)
include h

lemma pinch_e [ReachAPI] [Pin.IsolationAPI] (hc : φ.crease = true) :
    Pinch s.e (pitch (shopE cap)) s.P := by
  have hu := h.header.edgeSetup
  obtain ⟨e, ht⟩ := h.tangent
  have pin : φ.pinned = true := by
    cases hp : φ.pinned
    · exact (Bool.false_ne_true ((h.header.farm.unpinned hp).2.symm.trans hc)).elim
    · rfl
  have ht := ht pin
  rw [Tangency, h.header.farm.proper.full hc] at ht
  have hp := Pin.IsolationAPI.pinned (g := s.e) ht hu.setup hu.pos hu.period
  exact pinch_of_pin hp hu.pos pitch_compact pitch_sub
    (fun _ hz => (hu.setup.regular _ (pitch_sub hz)).sliced_near.self_of_nhds)

omit [PanelAPI] in
lemma edge_e [EdgeFacts] (hc : φ.crease = false) : Edge s := by
  cases pin : φ.pinned
  · have he := h.header.world.unpinned pin
    exact ⟨he.strict.toEdge, he.strict.toEdge.periodic h.header.P_pos h.header.edgeSetup.period,
      he.bounds⟩
  obtain ⟨_, ht⟩ := h.tangent
  have ht := ht pin
  have hg := h.header.egood
  have he := hg.north _ ht.toUp hc
  exact ⟨he.toEdge, he.toEdge.periodic h.header.P_pos h.header.edgeSetup.period,
    hg.bounds _ ht.toUp hc⟩

theorem sky_e [EdgeFacts] [Sheet.BasinAPI] [ReachAPI] [Pin.IsolationAPI] :
    ∃ Ω, Sky s .e (shopE cap) Ω ∧ Ω ⊆ roomE ∧ Ω ⊆ outside s ∧ (φ.crease = true → Ω = ∅) := by
  cases hc : φ.crease with
  | false =>
    have g := edge_e h hc
    exact ⟨_, g.sky, g.room, Subset.rfl, by simp⟩
  | true =>
    refine ⟨∅, ?_, empty_subset _, empty_subset _, fun _ => rfl⟩
    exact ⟨⟨isOpen_empty, by simp, by simp, empty_subset _,
      .inr (.inr ⟨rfl, pinch_e h hc⟩)⟩, by simp [sector, isPreconnected_empty], .inl rfl⟩

end

/-! ## Transfer to chamber variables -/

structure Patch (p : House) (s : Shell) (c : Shop) : Prop extends Ok p where
  span : p.P = s.P
  eqn : EqOn (met p.u) (Cyl.back p.ch s.g) (tube p.K)
  sky : Sky s p.ch c p.Ω
  ch : p.ch = .i ∨ p.ch = .e
  covers : pitch c ⊆ p.K

namespace Patch

open Coord
variable {p : House} (h : Patch p s c) {z : V 4}
include h

lemma aperture : Aperture (met p.u) c p.P p.Ω := by
  rw [h.span]
  exact h.sky.toAperture.congr
    (fun _ hz => ⟨1, one_pos, by rw [one_smul]; exact h.eqn (h.covers hz)⟩)

lemma phys (hz : z ∈ tube p.K) :
    pullback (Cyl.place p.ch) (Cyl.met s.g) z = physical p.ch p.u z := by
  rw [physical, mat_gland, ← Cyl.exp_back, ← h.eqn hz]; rfl

lemma cd (z) : ContDiffAt ℝ 2 p.u.uncurry z :=
  (h.regular.of_le (le_trans (by decide) h.hi)).cd.contDiffAt

lemma regular_met (hz : z ∈ tube p.K) : Bichar.Regular (met p.u) z :=
  ⟨Reduced.decode_cd (h.cd z),
    ((h.cd z).continuousAt.eventually (Reduced.isOpen_good.mem_nhds (h.good z hz))).mono
      (fun _ hy => (Reduced.sliced_decode _).mpr hy)⟩

lemma zephyr [Gear.ZephyrAPI] {ν} (hz : Gear.Zephyr s.P ν (Cyl.back p.ch s.g) p.K) :
    Gear.Zephyr p.P ν (met p.u) p.K := by
  rw [← h.span] at hz
  exact hz.eqOn (fun z => congrArg Reduced.decode (Mantle.uncurry_shift h.period z))
    (fun _ => h.regular_met) (fun _ hx => h.eqn hx)

lemma metric (hz : z ∈ tube p.K) : IsMetricAt 2 (physical p.ch p.u) z :=
  ⟨mat.contDiff.contDiffAt.comp z (gland_cd _ (h.cd z)),
    Eventually.of_forall (fun _ => isSymm_mat _),
    gland_det _ (h.good _ hz)⟩

omit h in
lemma ball_sub (hb : ∀ z, |rad (sp z) - level ch| < 0.0001 → z ∈ Ω)
    {a b : ℝ} (ht : a + 0.1 ≤ b) {x : V 3} (hx : rad x = level ch) :
    Metric.ball (tx ((a+b)/2) x) 0.00001 ⊆ sector Ω (Ioo a b) := by
  let y := tx ((a+b)/2) x
  intro z hz
  have hd : ‖z - y‖ < 0.00001 := dist_eq_norm z y ▸ Metric.mem_ball.mp hz
  refine ⟨hb _ ?_, ?_⟩
  · rw [← show rad (sp y) = level ch by simpa [y]]
    refine (abs_rad_sub_rad_le _ _).trans_lt ((rad_le _).trans_lt ?_)
    rw [← sp_sub]
    exact lt_of_le_of_lt (mul_le_mul (show _ ≤ (2 : ℝ) by rw [Real.sqrt_le_iff]; norm_num)
      ((norm_sp_le _).trans hd.le) (norm_nonneg _) (by norm_num)) (by norm_num)
  · have hl := (norm_le_pi_norm (z-y) 0).trans_lt hd
    rw [Pi.sub_apply, show y 0 = _ from tx_zero _ _, Real.norm_eq_abs, abs_lt] at hl
    constructor <;> linarith only [hl.1, hl.2, ht]

variable (hw : Cyl.Wards s.g)
include hw

lemma wball (t : ℝ) {x} (hx : rad x = level p.ch) :
    WBall (pullback (Cyl.place p.ch) (Cyl.met s.g)) (tx t x) 0.00001 := by
  rcases h.ch with he|he <;> rw [he] at hx ⊢
  · exact hw.inner t x hx
  · exact hw.post t x hx

variable [KillingAPI]

theorem no_symmetry {a b : ℝ} (ht : a + 0.1 ≤ b) :
    NoHomothety (physical p.ch p.u) (sector p.Ω (Ioo a b)) := by
  rcases h.sky.band with hem|hb
  · exact fun _ _ _ _ _ _ hz => (hem ▸ hz.1).elim
  have hl : 0 < level p.ch := by cases p.ch <;> norm_num [level]
  let x := level p.ch • angle 0
  have hx : rad x = level p.ch := by simp [x, rad_smul, hl.le]
  obtain ⟨v, hv, _, hn⟩ := h.wball hw ((a+b)/2) hx
  have hp : (0 : ℝ) < 0.00001 / (16*v) := div_pos (by norm_num) (by linarith only [hv])
  have hs := (Metric.ball_subset_ball
    (div_le_self (by norm_num) (show 1 ≤ 16*v by linarith only [hv]))).trans (ball_sub hb ht hx)
  refine hn.transfer Metric.isOpen_ball ⟨_, Metric.mem_ball_self hp⟩
    (h.sky.isOpen.inter (isOpen_Ioo.preimage (continuous_apply _))) (h.sky.conn _ _)
    (fun _ hz => h.metric (h.sub hz.1)) id hs
    (fun _ _ => contDiffAt_id) (by simp [jacmat_id]) one_ne_zero (fun z hz => ?_)
  rw [h.phys (h.sub (hs hz).1), one_smul]
  simp [pullback, pull, jacmat_id]

theorem eyes : Eyes p.ch p.u p.P p.Ω :=
  ⟨h.sky.conn _ _, h.no_symmetry hw (by linarith only [h.long]),
    (h.no_symmetry hw (by linarith only [h.long])).noKilling⟩

end Patch

/-! ## Preparing a cipher -/

namespace House.Install

theorem compatible {p q : House} {b d : Rack} {a : CordA}
    (hi : p.Install b hush) (he : q.Install d a)
    (wi : p.Ω ⊆ roomI) (we : q.Ω ⊆ roomE)
    (hc : Compatible (Setup.bare p.P p.S) (Setup.bare q.P q.S)) :
    Compatible (p.setup b hush) (q.setup d a) := by
  obtain ⟨ε, hε, h⟩ := hc
  refine ⟨min 0.001 ε, lt_min (by norm_num) hε, fun z hz => ?_⟩
  have r : rad (sp z) ∈ Icc 0.122 0.134 := by
    constructor <;> linarith only [hz.1, hz.2, min_le_left 0.001 ε]
  have hx : sp z ∈ cube := by
    rw [cube, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_rad _).trans (r.2.trans (by norm_num))
  have ni : World.switch z ∉ p.Ω := by
    intro hy
    have ry : rad (sp (World.switch z)) < 0.120 := wi hy
    rw [World.sp_switch] at ry
    exact ry.not_ge (le_trans (by norm_num) r.1)
  have ne : z ∉ q.Ω :=
    fun hy => (we hy).1.not_ge (r.2.trans (by norm_num))
  rw [he.local_eq hx ne, hi.local_eq (by simpa) ni]
  exact h z (by constructor <;> linarith only [hz.1, hz.2, min_le_right 0.001 ε])

end House.Install

section

variable [ClipAPI] [RegAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]
  [WardAPI] [Coord.CK_API] [GeometryAPI] [Weak.API]
  [GridAPI] [PanelAPI] [Reduced.ReducedAPI]

theorem fort {p q : House} {θ : Turf} {g : Cyl.Fabric}
    (hw : p.West θ) (he : q.East θ r)
    (hk : q.k = p.k) (hp : q.P = p.P)
    (hb : Cyl.Base g) (hma : Mantle r g p.u q.u)
    (hc : Compatible (Setup.bare p.P p.S) (Setup.bare q.P q.S)) :
    ∃ i e ξ, Fort θ i e ξ r p.u q.u p.k p.P ∧ i.locus ⊆ p.Ω ∧ e.locus ⊆ q.Ω ∧
      (q.Ω = ∅ → e.nx = 0 ∧ e.nc = 0 ∧ e.na = 0) := by
  obtain ⟨b, hi, hai⟩ := hw.prepare
  obtain ⟨d, a, h, hae⟩ := he.prepare
  refine ⟨p.setup b hush, q.setup d a, q.xi a,
    ⟨?_, hw.hall hi, by rw [← hk, ← hp]; exact he.hall h, hai, hp ▸ hae, ?_, ?_, ?_⟩,
    hi.locus, h.locus, h.quiet⟩
  · exact ⟨hi.rightI hw.room, by rw [← hk, ← hp]; exact h.rightE he.room,
      hp.symm, hi.compatible h hw.room he.room hc⟩
  · rw [p.shrink b hw.chamber, ← hw.domain]
    exact hi.eqn
  · refine ⟨hma.tunnel hb, hma.rim hb (le_trans (by norm_num) he.radius.1), ?_⟩
    rw [q.expand d a he.chamber, ← he.domain]
    exact h.eqn
  · rw [q.expand d a he.chamber, q.output]

end

theorem Patch.draft [SiteCore] [HeaderWorld] [Coord.KillingAPI] [Gear.ZephyrAPI]
    {p : House} (h : Patch p s c) (hh : Header φ r s)
    {ν σ : ℝ} (hz : Gear.Zephyr s.P ν (Cyl.back p.ch s.g) p.K)
    (hlt : ν < σ / (φ.θ.S : ℝ)) :
    Draft p φ.θ c σ :=
  ⟨h.toOk, ⟨hh.farm.turf, _, hlt, h.zephyr hz⟩, h.aperture, h.eyes hh.wards⟩

end PB

/-! ## Preparation -/

open PB PB.House Cal Geometry

section

variable [SiteCore] [HeaderWorld] [HeaderFace] [SiteBridge]
  [Gear.BreezeAPI] [Gear.ZephyrAPI] [Coord.KillingAPI]
  [Sheet.BasinAPI] [ReachAPI] [Pin.IsolationAPI] [EdgeFacts]
  [BareAPI]
  [ClipAPI] [RegAPI] [LabelAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [ThermAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]
  [WardAPI] [Coord.CK_API] [GeometryAPI] [Weak.API]
  [GridAPI] [PanelAPI] [Reduced.ReducedAPI]

public theorem prepApi : PrepAPI where
  prepare {φ r s} rails {u v} k hk h hl hr hu hv pu pv ma vac := by
    have hh := h.header
    have hb := hh.base
    have r1 : 0.133 ≤ r := le_trans (by norm_num) hh.r_lo
    have r2 : PB.cap ≤ r := le_trans (by norm_num [PB.cap]) hh.r_lo
    have r3 : r ≤ 0.203 := hh.r_hi.trans (by norm_num)
    have oi := ma.out_i hb
    have oe := ma.rim_e hb (le_trans (by norm_num) hh.r_lo)
    -- Local gauges first.
    have bu := ma.goodI hb
    have bv := ma.goodE hb
    obtain ⟨wi, we, hc, di, de, gi, ge⟩ := BareAPI.pair k
      (hu.of_le (by gcongr; norm_num)) (hv.of_le (by gcongr; norm_num)) pu pv bu bv
      hh.P_pos ⟨r1, r3⟩
      (fun _ hz => oi _ ⟨le_trans (by norm_num) hz.1, hz.2⟩)
      (fun _ hz => oe _ ⟨hz.1, hz.2.trans (by norm_num)⟩)
      (fun _ hz => by simpa [gland, seam, Cyl.scaleLog] using ma.cuff r1 hz)
    have high : (10000000 : ℕ∞) ≤ k := by exact_mod_cast hk
    have ks : (k : ℕ∞) ≤ k + 10000 := by simp
    -- Shrinking chamber.
    have si := sky_i hh rails.finite_toSet hr
    let p : House := ⟨.i, s.P, k, u, ki, wi, inside s rails⟩
    have pi' : Patch p s shopI :=
      ⟨⟨high, hl, hu.of_le ks, pu,
        hc.west.smooth.localS, hc.west.periodic.localS, isCompact_ki, fun _ => closure_sp_ki,
        fun _ hz => pitchI.subset (si.sub hz), fun _ => bu _ _, vac.i, fun _ => gi _ _, di⟩,
        rfl, fun _ hz => ma.met_i hz, si, .inl rfl, pitchI.subset⟩
    have w : West p φ.θ :=
      ⟨pi'.draft hh hh.breeze_i (by upar at hh.farm.turf.tower),
        rfl, rfl, room_i hh, oi⟩
    -- Expanding chamber.
    obtain ⟨Ω, se, re, out, quiet⟩ := sky_e h
    let q : House := ⟨.e, s.P, k, v, ke r, we, Ω⟩
    have pe : Patch q s (shopE PB.cap) :=
      ⟨⟨high, hl, hv.of_le ks, pv,
        hc.east.smooth.localS, hc.east.periodic.localS, isCompact_ke r,
        fun _ => closure_sp_ke (lt_of_lt_of_le (by norm_num) r1),
        fun _ hz => pitch_ke r2 (se.sub hz), fun _ => bv _ _, vac.e, fun _ => ge _ _, de⟩,
        rfl, fun _ hz => ma.met_e hz, se, .inr rfl, pitch_ke r2⟩
    have hz := hh.breeze_e (a := 0.123) (by constructor <;> norm_num)
      ⟨le_trans (by norm_num) hh.r_lo, r3⟩
    have e : East q φ.θ r :=
      ⟨pe.draft hh hz (by upar at hh.farm.turf.tower), rfl, rfl, re,
        ⟨hh.r_lo, hh.r_hi⟩, oe, ma.edge_e hb r3⟩
    -- Install.
    obtain ⟨i, e', ξ, hf, li, le, Q⟩ := fort w e rfl rfl hb ma hc.compatible
    exact ⟨i, e', ξ, hf, fun _ hz => li hz, fun _ hz => (out (le hz)).1, fun h => Q (quiet h)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.prepApi

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
