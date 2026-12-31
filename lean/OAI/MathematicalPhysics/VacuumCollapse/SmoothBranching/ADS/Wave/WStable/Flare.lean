module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Typhon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Launch

/-!
# The coherent Jacobi lamp

Assemble past-coordinate Jacobi fields for a running pump with a
spool matching the route (eventually the rendering of the score).
`Route.focuses` gives all the analytical and geometric field estimates.

* `Quill.paper_back`: past vacuum and radial normal from actual
  Puffer data.
* `Postcard.ribbon`: complex version of the Jacobi field. We do not
  need to differentiate with complex metric parameter — arbitrary
  real phase sees exactly our real beam.
* Estimates: complex jnorms (via two real parts); `Route.sharp`
  includes coherence from `Safe.coherent` and thus uses the quadratic
  generator, including the detuning.
* `Route.writes`: solve Jacobi approximately, with smooth vacuum
  residual and linearized vacuum defects tiny up to the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

/-!
## The window tickets along the route

Finish the two-term model, including its estimates for optics
(`sleeveProof`), and attach the cards to a running pump:

* `Route`: at **future** lab time s take a card glancing at the nominal
  phase s • ν; nearby times have compatible cards (`Rhyme`).
* `Route.window`: metric comparison in the window. Uses the slow phase,
  the models property, and interpolation.
* `Route.mark`: transport the Jacobi certificate to the pump.
* `Route.emit`: launch signal (in **past** time) and optics windows
  (in **future** time); `launchProof`.
* Also: `Route.pilot` gives a pilot for the secular score, ready to use
  `Pilot.rotor`.

As in `Typhon`, internal proofs leave section-variable dependencies
uncurated (no unused-section-variable lint).
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

open Tune Trine
variable [OptNorm] [SecMetric] [SecNorm] [Ward.MetricTheory] [OscAPI] [SchAPI]
variable [Collar.Theory] [Collar.ShiftAPI]
variable {s t : Hy ℝ} {p q : Family Postcard} {m : Hy Spindle} {x : BTune}
variable [TT.Theory]

namespace Postcard

section
variable [UIdx]

lemma both_core (x) : both (core x).1 = core x := apo_core _

lemma line1_eq (x) : line1 (core x).1 = solo x := by unfold line1; rw [both_core]; rfl

lemma line12_eq (x y) : line12 (core x).1 (core y).1 = duet x y := by
  unfold line12; rw [both_core, both_core]; rfl

lemma line2_eq (x) : line2 (core x).1 = (1/2:ℝ) • duet x x := by rw [line2, line12_eq]

variable {p : Postcard} (h : p.meter.Nice)
include h

lemma wave : p.prism.wave = (core p.tune).1 := by
  rw [core_eq (show real p.tune from h.real)]
  rfl

lemma k1 : p.prism.k1 = solo p.tune := by rw [Prism.k1, wave h, line1_eq]

lemma k2 : p.prism.k2 = (1/2:ℝ) • duet p.tune p.tune := by
  rw [Prism.k2, wave h, line2_eq]

lemma cross (x) : p.prism.cross (core x).1 = duet x p.tune := by
  rw [Prism.cross, wave h, line12_eq, duet_swap]

lemma shine (x) : p.prism.shine (core x).1 = p.flash x := by
  rw [Prism.shine, cross h, line1_eq]
  rfl

lemma mirrors :
    reflector p.prism.k1 = p.prism.k1 ∧ reflector p.prism.k2 = p.prism.k2 := by
  rw [k1 h, k2 h, inv_solo, map_smul, inv_duet, show inv p.tune = _ from h.even]
  exact ⟨rfl, rfl⟩

lemma dress : p.prism.dress = p.sheet + (p.base-bg) := by
  rw [Prism.dress, k1 h, k2 h, smul_smul, mul_one_div]
  rw [show p.prism.base = p.base from rfl, show p.prism.a = glow from rfl]
  unfold sheet stage jet
  abel

end
end Postcard

def Glints [UIdx] (g : Rep) : Prop :=
  ∀ x, 0 ≤ defZ x → jnorm 20 g x ≤ M ^ (-0.001:ℝ)

lemma glints {g : Hy Rep} (hg : ∀ s, Mist s Uₘ (-Uₘ) g) :
    Ev (Glints g) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (hg _ x (Veil.here hx)).le_M width_pos.le (by price [])

lemma sparkle (hx : RPrice (-Fₘ) x) :
    Ev (Glints (line1 (core x).1) ∧ Glints (line2 (core x).1)) := by
  simp only [Postcard.line1_eq, Postcard.line2_eq]
  refine (glints (fun _ => hx.solo_mist.mono (by price []))).and (glints (fun _ => ?_))
  exact ((hx.duet_mist hx).scale (.const _)).mono (by price [])

lemma flippant {g} (h : reflector g = g) (x) :
    pull (g (-eta 4 *ᵥ x)) (-eta 4) = g x := by
  rw [show -eta 4 *ᵥ x = _ from (flip_ice x).symm]
  exact congrFun h _

namespace Safe

theorem ready (hp : Safe p) : Ev p.prism.Ready := by
  let h := hp.spray
  filter_upwards [hp.nice, hp.spindle.clock.le_M (show -0.001*Pₘ < _ by price []),
    hp.spindle.axis.le_M (show -0.001*Pₘ < _ by price []), h.smooth, h.cd_gain, h.shift,
    h.gain_period, h.ice_lens, h.ice_gain, h.pos, h.ratio, h.small_lens, h.small_gain, h.collar,
    sparkle hp.tune]
    with _ hn hc ha sm cd sh per ic ig pos rat sm1 sm2 co sp
  rw [← Postcard.wave hn] at sp
  exact ⟨⟨glow_pos, hc, ha, contDiff_id.add sm, cd, sh, per, ic, ig, pos, rat, sm1, sm2, co,
    (data_state p.tune).pos, sp.1, sp.2,
    (fun x _ => flippant (Postcard.mirrors hn).1 x),
    (fun x _ => flippant (Postcard.mirrors hn).2 x)⟩, rfl⟩

variable (hp : Safe p)
include hp

lemma window : Mist s Uₘ (1.497*Pₘ) (p.day s - p.prism.image) :=
  (Flect.on_sub hp.veil hp.twisted).eq (hp.nice.mono fun h => by rw [← Postcard.dress h]; rfl)

lemma sunrise :
    Mist s Uₘ (0.997*Pₘ) (p.prism.image - (p.veil bg + glow • solo p.tune)) := by
  refine ((((hp.veil hp.sheet).2.mono (by price [])).add
    ((hp.veil hp.spindle.gap).1.mono (by price []))).add
    ((hp.duet0.scale (Mistake.sq_half .alpha)).mono (by price []))).eq ?_
  filter_upwards [hp.nice] with _ h
  rw [map_sub, show p.prism.image = p.veil _ from rfl, Postcard.dress h, map_add]
  unfold Postcard.sheet stage jet
  abel

lemma image : Mist s Uₘ 0 p.prism.image :=
  ((hp.sunrise.mono (by price [])).add (((hp.veil (Still.background.mist width_pos.le)).1).add
    ((hp.solo0.scale .alpha).mono (by price [])))).eq (.of_forall (sub_add_cancel ..))

end Safe

lemma Veil.window {x : Hy (V 4)} (hx : Ev (Within s x)) : Veil s x where
  wall := hx.mono fun h => h.2
  time := by
    refine (RPrice.of_le (p:=-3) ?_).mono (by norm_num)
    filter_upwards [hx] with _ h
    rw [stepR_eq]
    exact h.1

theorem Safe.caught [WAction.Theory] [FG.Theory]
    (hp : Safe p) (hx : RPrice 0 x) :
    Ev (p.prism.Caught (core x).1 (p.beam s x) s) := by
  have h := hp.mark (s:=s) hx
  have k : Ev (∀ y, Within s y →
      ContDiffAt ℝ ∞ (p.beam s x) y ∧ (p.beam s x y).IsSymm ∧
      (defZ y = 0 → p.beam s x y = 0) ∧
      ‖p.beam s x y - p.flash x y‖ ≤ M ^ (0.85:ℝ)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have l := Veil.window hy
    filter_upwards [(h.budget _ l).cd, h.ink l, l.wall,
      ((hp.through hx).val l).le_M (show 0.85*Pₘ < _ by price [])]
      with _ hc hi hw he using
        ⟨hc, hi.side.isSymm hw, fun hz => hi.lead.order.eq_zero hz (by decide), he⟩
  filter_upwards [hp.nice, sparkle (hx.mono (by price [])), glints (fun _ => hp.part hx), k]
    with _ hn ha hc hk
  rw [← Postcard.cross hn] at hc
  rw [← Postcard.shine hn] at hk
  exact ⟨(core_state x).pos, ha.1, ha.2, hc, (fun y hy => (hk y hy).1), (fun y hy => (hk y hy).2.1),
    (fun y hy => (hk y hy).2.2.1), (fun y hy => (hk y hy).2.2.2)⟩

variable [Loom] {f : Fabric}
variable [Pack.BridgeTheory] [Pack.KIPTheory] [ZoomCalc.TransferTheory]

theorem Mail.glance {μ φ b} (h : Mail f μ φ b) (hf : f.Good) {θ} {a : Hy RawPhase}
    (ha : Reads θ a) : Glance f θ (b a) :=
  (h.sent ha).peek hf h.spacing (fun _ => ((h.sent ha).safe hf).spindle.gap)

variable [ArcTheory] [Pack.RotateTheory] [Pack.FockTheory] [Pack.ModeTheory]
variable [Ward.AlignTheory] [FilterTheory] [KGeom]

theorem sleeveProof : SleeveTheory where
  cover {f} hf θ :=
    let ⟨_, hm⟩ := sets_exists f
    let ⟨_, _, h⟩ := mail_exists hf hm
    let k := h.glance hf (.rep θ)
    ⟨_, k.view k.safe.ready, k.shows⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.sleeveProof

end

/-!
## The postcards encountered along the route
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

open Tune Trine
variable [OptNorm] [SecMetric] [SecNorm] [Ward.MetricTheory] [OscAPI] [SchAPI]
variable [Collar.Theory] [Collar.ShiftAPI]
variable {s t : Hy ℝ} {p q : Family Postcard} {x : BTune}
variable [TT.Theory]
variable [Loom] [Puffer] {f : Fabric}

abbrev File := ∀ [UIdx], ℝ → Postcard

/-- Cards indexed by **future** center time. -/
structure Route (f : Fabric) (l : File) : Prop extends f.Runs where
  nice [UIdx] (s) : (l s).meter.Nice
  glance {s : Hy ℝ} {a : K} : Reads a s → Glance f (a • f.speed.ν) (l s)
  rhyme {s t : Hy ℝ} : Moderate s → RPrice (-4) (s-t) → Rhyme s (l s) (l t)
  base [UIdx] (s) : (l s).base = Collar.shift Puffer.d0 Puffer.ω

variable {l : File}

lemma Fabric.Good.flick (hf : f.Good) : Reads f.kick flick := by
  simp only [flick_eq]; exact hf.reads_kick

lemma Fabric.Good.kick_ne (hf : f.Good) : f.kick ≠ 0 := by
  have h := (Reads.mon Pₘ).mul ((Reads.real π).inv K.pi_ne_zero)
  rw [hf.reads_kick.eq h (.of_forall (by intro; rw [stepR_eq]; rfl))]
  exact mul_ne_zero (mon_pos _).ne' (inv_ne_zero K.pi_ne_zero)

lemma Fabric.Good.phase (hf : f.Good) {a b : K} (ha : Reads a s) (hb : Reads b t)
    (hd : RPrice (-4) (s-t)) :
    Price (0.998 * Pₘ) (a • f.speed.ν - b • f.speed.ν) := by
  rw [← sub_smul]
  exact (((reads_price (ha.sub hb)).mpr hd).smul hf.nu_price).mono (by price [])

theorem Route.pilot (h : Route f l) (r : K) :
    Pilot (f.staff r) (fun s => (l (-s)).meter) where
  nice _ := h.nice _
  wave ht := (h.glance ht.neg).sings
  rate _ := h.toGood.flick
  d0 ht := (h.glance ht.neg).spindle.d0
  omega ht := (h.glance ht.neg).spindle.omega

lemma Fabric.Runs.sets (hf : f.Runs) :
    ∃ μ : Hy Spindle, Sets f μ ∧ ∀ [UIdx], μ.base = Collar.shift Puffer.d0 Puffer.ω := by
  have k := hf.toGood.flick.inv hf.toGood.kick_ne
  refine ⟨⟨flick⁻¹ * Puffer.d0, flick⁻¹ • Puffer.ω⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [← inv_mul_cancel_left₀ hf.toGood.kick_ne f.σ.d0]
    exact k.mul hf.d0
  · rw [← inv_smul_smul₀ hf.toGood.kick_ne f.σ.Ω]
    exact k.smul hf.omega
  · intro
    simp only [Spindle.base, Spindle.clock, Spindle.axis, mul_inv_cancel_left₀ flick_pos.ne',
      smul_inv_smul₀ flick_pos.ne']

lemma RPrice.mod {p} (h : RPrice p s) : Moderate s :=
  moderate_iff.mpr ⟨_, h.le (sub_one_lt _)⟩

section
variable [Pack.BridgeTheory] [Pack.KIPTheory] [ZoomCalc.TransferTheory]
variable [ArcTheory] [Pack.RotateTheory] [Pack.FockTheory] [Pack.ModeTheory]
variable [Ward.AlignTheory] [FilterTheory] [KGeom]

theorem route_exists (hf : f.Runs) : ∃ l, Route f l := by
  obtain ⟨_, hm, e⟩ := hf.sets
  obtain ⟨_, b, h⟩ := mail_exists hf.toGood hm
  have ν := Reads.rep f.speed.ν
  refine ⟨fun s => b (s • rep f.speed.ν), hf, fun _ => h.nice _,
    fun ha => h.glance hf.toGood (ha.smul ν), ?_, fun _ => by rw [h.spindle, e]⟩
  intro s t hs hd
  have ht : Moderate t := by simpa only [sub_sub_cancel] using hs.sub hd.mod
  obtain ⟨_, ha⟩ := hs.exists_value
  obtain ⟨_, hb⟩ := ht.exists_value
  exact h.spacing.rhyme hf.toGood (h.sent (ha.smul ν)) (h.sent (hb.smul ν))
    (.of_forall ((h.spindle _).trans (h.spindle _).symm))
    (hf.toGood.phase ha hb hd) hs

end

/-! ### Long-range windows -/

def Afloat (s : Hy ℝ) : Prop := Ev (|s| ≤ 10 / m)

namespace Afloat

local notation "Z" => (ADS.s 800 : ℝ)

lemma inv [UIdx] : m⁻¹ = stepR (-Z) := by rw [stepR_neg, stepR_eq]; rfl

lemma zero : Afloat 0 :=
  .of_forall (by intro; rw [abs_zero]; exact div_nonneg (by norm_num) m_pos.le)

lemma neg (hs : Afloat s) : Afloat (-s) := hs.mono fun h => by rwa [abs_neg]

lemma active (hs : Ev (Active s)) : Afloat s := by
  have h [UIdx] : m ^ (-0.95:ℝ) = stepR (Z*(-0.95)) := by
    rw [m, ← Real.rpow_mul d_pos.le, stepR_eq]; rfl
  filter_upwards [hs, (RPrice.step (Z*(-0.95))).le (show -Z < _ by price [])] with _ hs he
  refine hs.trans ?_
  rw [h, div_eq_mul_inv, inv]
  exact (le_abs_self _).trans (he.trans (le_mul_of_one_le_left (stepR_pos _).le (by norm_num)))

lemma price (hs : Afloat s) : RPrice (-Z) s := by
  simp only [Afloat, div_eq_mul_inv, inv] at hs
  simpa only [zero_add] using ((RPrice.const 10).mul (RPrice.step (-Z))).of_le_real hs

lemma mod (hs : Afloat s) : Moderate s := hs.price.mod

lemma float (hs : Afloat s) {x : Hy (V 4)} (hx : Veil s x) :
    Ev (∀ᶠ y in 𝓝 x, Puffer.active y) := by
  filter_upwards [hs, hx.wall, hx.time.le (show -Z < _ by price [])] with _ hs hx he
  have h : |x 0| < 20/m := by
    rw [← inv] at he
    calc
      _ ≤ |x 0-s|+|s| := by simpa using abs_add_le (x 0-s) s
      _ ≤ _ := add_le_add he hs
      _ < _ := by rw [← one_div, ← add_div]; exact div_lt_div_of_pos_right (by norm_num) m_pos
  have k : -(d ^ c 158) < defZ x :=
    (neg_neg_of_pos (pow_pos d_pos _)).trans_le hx
  exact (((continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds h)).and
    (Still.Z.smooth.continuous.continuousAt.eventually (lt_mem_nhds k))).mono
      fun _ h => ⟨h.1.le, h.2.le⟩

end Afloat

variable [PufferOK]

lemma Afloat.subtle (hs : Afloat s) : Subtle s Uₘ Puffer.g := by
  refine ⟨width_pos.le, 0.49*Pₘ, by price [], fun x hx => ⟨?_, fun n => ?_⟩⟩
  · exact PufferOK.gloss.mono fun h =>
      .of_forall fun _ => (h.smooth.sub Still.background.smooth).contDiffAt
  refine (((RPrice.step (Pₘ/2)).mul (RPrice.step (-(c 158:ℝ)*(n+1)))).mono ?_).of_le_real ?_
  · rw [mul_add, mul_one, add_comm _ (-(c 158:ℝ)), ← add_assoc, sub_eq_add_neg,
      mul_comm (-(c 158:ℝ)), ← mul_neg]
    exact add_le_add (by price []) (mul_le_mul_of_nonneg_left (by price []) (Nat.cast_nonneg n))
  filter_upwards [PufferOK.small n, hs.float hx] with _ he ha
  rw [← sqrt_step, stepR_eq]
  exact (iteratedFDeriv_le_jnorm le_rfl).trans (he _ ha.self_of_nhds)

lemma Afloat.metric (hs : Afloat s) {x : Hy (V 4)} (hx : Veil s x) :
    Ev (FG.MetricSide Puffer.g x) := by
  filter_upwards [hs.subtle.mist.nice hx, hs.subtle.det hx, PufferOK.gloss] with _ hn hd hg
  exact ⟨⟨hn, .of_forall hg.symm⟩, hd⟩

variable [KGeom] [ArcTheory]
namespace Route

variable (h : Route f l) (hs : Afloat s)
include h hs

lemma safe : Safe (l s) :=
  (h.glance hs.mod.reads).safe

theorem window : Mist s Uₘ (1.49*Pₘ) (Puffer.g - (l s).prism.image) := by
  obtain ⟨_, ha⟩ := hs.mod.exists_value
  have k := h.glance ha
  refine (hs.subtle.mist.sub k.safe.image).interp width_pos.le fun y hy => ?_
  obtain ⟨z, hz⟩ := hy.sample hs.mod
  have ht : z ∈ kTube := by
    have v : Reads (ksp z ⬝ᵥ ksp z) (sp y ⬝ᵥ sp y) :=
      Reads.sum (fun i _ => (hz.ksp i).mul (hz.ksp i))
    exact v.le Reads.one (hy.wall.mono fun e => Strip.tube_iff.mpr e)
  obtain ⟨r, hr, he⟩ := k.peek z (tube_shell ▸ ht)
  have hm := h.models (tube_shell ▸ ht) hz
  simp only [Lab.stamp, zero_add] at hm
  exact (hm.sub (he y hz hy.wall)).price_norm_iff.mp
    (((Ticket.drift_metric h.toGood (h.toGood.phase (hz 0) ha hy.time) ht).mono
      (by price [])).sub_trans hr.sub_symm)

theorem fits : Ev ((l s).prism.Fits Puffer.g s) :=
  let e : Ev (∀ x, Within s x → jnorm 20 (Puffer.g - (l s).prism.image) x ≤ M ^ (1.4:ℝ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (h.window hs _ (Veil.window hx)).le_M width_pos.le (by price [])
  ((h.safe hs).ready.and e).mono fun k => ⟨k.1, k.2⟩

theorem mark [WAction.Theory] [FG.Theory] (hx : RPrice 0 x) :
    Mark s Uₘ (1.48*Pₘ) Puffer.g ((l s).beam s x) := by
  have p := h.safe hs
  refine ((p.mark hx).mono (by price [])).adjust width_pos
    ((h.window hs).sub_trans (p.window.sub_symm.mono (by price [])))
    (by price []) (by price []) (fun y hy => hs.metric (x:=y) hy) ?_
  intro y hy
  filter_upwards [p.wall, PufferOK.wall, hs.float hy] with _ he hw hf hz
  rw [he s _ hz, h.base, hw _ hf.self_of_nhds hz]

end Route

/-! ### Time-zero echo -/

def Postcard.cry [UIdx] (p : Postcard) : Tune := (√(2*qOpt))⁻¹ • p.tune

def Postcard.ring [UIdx] (p : Postcard) :=
  √M • (castHue 1 (xray p.cry) + sweep (Spray.pen p.ink))

lemma Postcard.ring_eq [UIdx] (p : Postcard) :
    p.ring = glow • aurora (solo p.tune) + √M • sweep (Spray.pen p.ink) := by
  rw [ring, smul_add, hue_xray, one_smul, cry, solo_mul]
  change √M • aurora _ + _ = _
  rw [map_smul, smul_smul, glow_eq, div_eq_mul_inv]

theorem Route.ring (h : Route f l) :
    Mist 0 Uₘ (0.997*Pₘ) (WGeo.Yard.past - bg - (l 0).ring) := by
  have hp := h.safe .zero
  have k := ((h.window .zero).mono (by price [])).sub_trans hp.sunrise
  have e := Mist.dawn (s:=0) (by simpa only [neg_zero] using k)
  refine (e.add (hp.spray.dawn.mono (by price []))).eq (.of_forall ?_)
  intro
  rw [Postcard.ring_eq, map_sub, map_add, map_smul]
  change WGeo.Yard.past - _ + (aurora ((l 0).veil bg) - _ - _) = _
  abel

lemma Postcard.shout [UIdx] {p : Postcard} (h : p.meter.Nice) :
    real p.cry ∧ inv p.cry = p.cry ∧ cut low p.cry = p.cry := by
  rw [cry, show p.tune = p.meter.wave from rfl]
  refine ⟨by rw [real, map_smul, h.real], by rw [inv.map_smul_of_tower, h.even], ?_⟩
  rw [(cut low).map_smul_of_tower, ← h.band, cut_cut, min_eq_right (half_le_self low_pos.le)]

theorem Route.echoes (h : Route f l) : Ev (Echoes (l 0).cry WGeo.Yard.past) := by
  have hp := h.safe .zero
  have he : Ev (∀ x, Within 0 x →
      jnorm 100 (WGeo.Yard.past - bg - (l 0).ring) x ≤ M ^ (0.9:ℝ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (h.ring _ (Veil.window hx)).le_M width_pos.le (by price [])
  have hb : Ev (‖(l 0).cry‖ ≤ low) := by
    simp only [low_step]
    exact ((RPrice.const _).smul hp.tune).le (by price [])
  filter_upwards [hp.nice, hb, hp.spray.pen_smooth, hp.spray.pen_period, hp.spray.pen_compact,
    hp.spray.pen_small, he] with _ hn hb sm per co sz he
  obtain ⟨hr, hi, hc⟩ := Postcard.shout hn
  exact ⟨hr, hi, hc, hb, _, sm, per, co, sz, he⟩

variable [Pack.BridgeTheory] [Pack.KIPTheory] [ZoomCalc.TransferTheory]

lemma Route.view (h : Route f l) {a : K} (ha : Reads a s) :
    f.View (a • f.speed.ν) (l s).prism :=
  (h.glance ha).view (h.glance ha).safe.ready

theorem Route.emit (h : Route f l) : ∃ _ : Signal, SignalOK ∧ f.Shots := by
  let r : Signal := ⟨(l 0).cry⟩
  refine ⟨r, ⟨h.echoes⟩, ?_, fun ha hs => ⟨_, h.view ha, h.fits hs⟩⟩
  change Pack.RapLift _ (Tune.data (√(2*qOpt) • (l 0).cry)).1
  simpa only [Postcard.cry, smul_inv_smul₀ opt_pos.ne', zero_smul] using
    (h.glance Reads.zero).sings.lift

variable [Pack.RotateTheory] [Pack.FockTheory] [Pack.ModeTheory]
variable [Ward.AlignTheory] [FilterTheory]

omit [Puffer] [PufferOK] in
theorem launchProof : LaunchTheory where
  emit hf :=
    let ⟨_, h⟩ := route_exists hf
    h.emit

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.launchProof

end

/-!
## Past vacuum
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

namespace Quill
open ADS.Cal Collar FG WAction Canvas WGeo

variable [Collar.Theory] [WAction.Theory]
variable {g r : Rep} {x : V 4}

lemma solved_back (hg : MetricSide g (timeFlip x)) (hx : 0 < z x)
    (h : Yard.Solves g r (timeFlip x)) :
    Yard.Solves (rev g) (rev r) x := by
  have f := fold_rev (x:=x)
  have hz := f.positive hx
  have e : N z (rev g) x = rev (N z g) x := by
    rw [← pull_rev, ← pull_rev]
    exact (WAction.Theory.covariant (Fintype.card_fin _) f.smooth f.det f.gauge f.pos.ne'
      (nice_z _) hz.ne' f.eqn (interior hg hz) 0 0 0 (by simp)).T_pull .ric
  have hm := f.metric hg
  rw [pull_rev] at hm
  rw [solves_iff hm hx, e, rev, (solves_iff hg hz r).mp h, z_timeFlip, rev]
  rw [SmoothBranching.pull, Matrix.mul_smul, Matrix.smul_mul]
  rfl

omit [Collar.Theory] [WAction.Theory] in
lemma radial_back (h : (g (timeFlip x) - bg (timeFlip x)) *ᵥ tx 0 (sp (timeFlip x)) = 0) :
    FG.Radial (rev g) x := by
  simp only [sp_timeFlip] at h
  change (aurora g - bg) x *ᵥ tx 0 (sp x) = 0
  rw [← aurora_bg, ← map_sub]
  change SmoothBranching.pull _ _ *ᵥ _ = 0
  rw [SmoothBranching.pull, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [show eta 4 *ᵥ tx 0 (sp x) = _ from timeFlip_tx .., neg_zero, Pi.sub_apply, h, Matrix.mulVec_zero]

lemma paper_back [Request] [Design] [Moment] {δ : ℝ} {w : V 3}
    (ha : ∀ᶠ y in 𝓝 (timeFlip x), Puffer.active y)
    (hm : MetricSide g (timeFlip x)) (hg : Puffer.Gloss δ w g)
    (hr : Puffer.WithError g r) :
    Paper (rev g) x := by
  have hs := fold_rev.metric hm
  rw [pull_rev] at hs
  have hb := fold_rev.tendsto.eventually ha
  refine ⟨hs, ?_, order_of_solves (r:=rev r) hs ?_ ?_⟩
  · filter_upwards [hs.eventually, hb] with y hy ha hz
    have he : z (timeFlip y) ≤ d ^ c 158 := by rw [z_timeFlip, hz]; exact (pow_pos d_pos _).le
    exact (radial_back (hg.radial _ ha he)).unitNormal hz hy.det_ne
  · filter_upwards [hb] with y ha hz
    have hh := (hr.smooth _ ha (fold_rev.nonneg hz.ge)).continuousAt
    have ht : ContinuousAt timeFlip y := fold_rev.tendsto
    exact (continuousAt_const.mul (hh.comp ht)).mul continuousAt_const
  · refine eventually_side.mpr ?_
    filter_upwards [fold_rev.tendsto.eventually hm.eventually, hb] with y hy ha hz
    exact solved_back hy hz (hr.solves _ ha (fold_rev.positive hz))

end Quill

open scoped ComplexConjugate
open WGeo

def joint : Mat 4 4 × Mat 4 4 →L[ℝ] CM 4 := LinearMap.toContinuousLinearMap {
  toFun a := Matrix.of fun i j => ⟨a.1 i j, -(a.2 i j)⟩
  map_add' a b := by ext i j; apply Complex.ext <;> simp [add_comm]
  map_smul' c a := by ext i j; apply Complex.ext <;> simp }

def dye (c : ℂ) (a : CM 4) := (c • a).map Complex.re

lemma dye_joint (c a b) : dye c (joint (a, b)) = c.re • a + c.im • b := by
  ext i j
  change (c * (⟨_, _⟩ : ℂ)).re = _ + _
  rw [Complex.mul_re, mul_neg, sub_neg_eq_add]
  rfl

lemma dye_both (a : CM 4) : joint (dye 1 a, dye Complex.I a) = a := by
  ext i j
  apply Complex.ext
  · change (1 * (a i j)).re = _
    rw [one_mul]
  · change -(Complex.I * (a i j)).re = _
    simp

lemma dye_ext {a b} (h : ∀ c, dye c a = dye c b) : a = b := by
  rw [← dye_both a, h, h, dye_both]

lemma dye_conj (c a) : dye c (conjugateM a) = dye (conj c) a := by
  ext i j
  simp [dye, conjugateM]

lemma dye_mul (c : ℂ) (r : ℝ) (a) : dye c (r • a) = r • dye c a := by
  unfold dye
  rw [smul_comm]
  ext i j; exact Complex.smul_re ..

lemma dye_pull (c a b) : dye c (pullBoth a b) = pull (dye c a) b := by
  rw [dye, ← pullBoth_smul, re_pullBoth]; rfl

lemma cast_mul (c) (r : ℝ) (g) : castHue c (r • g) = r • castHue c g :=
  funext fun _ => dye_mul ..

lemma cast_sub (c g h) : castHue c (g - h) = castHue c g - castHue c h := by
  ext x i j
  rw [castHue, Pi.sub_apply, smul_sub]
  rfl

lemma mirror_twice (g) : reflector (aurora g) = aurora (reflector g) := by
  rw [← tug_reflector, ← tug_night, ← tug_night, ← tug_reflector]
  exact tug_comm night.differentiable night.differentiable ice.differentiable
    (fun x => night_ice x) (fun _ => rfl) g

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

open Tune Trine
variable [OptNorm] [SecMetric] [SecNorm] [Ward.MetricTheory] [OscAPI] [SchAPI]
variable [Collar.Theory] [Collar.ShiftAPI]
variable {s t : Hy ℝ} {p q : Family Postcard} {m : Hy Spindle} {x : BTune}
variable [TT.Theory]

namespace Postcard
variable [UIdx] (p : Postcard) (s : ℝ)

/-- Complex column, with the argument put in past coordinates.
The center s here is still **future**. -/
def ribbon (i : Cal) : Pert := fun x =>
  joint (aurora (p.beam s (one i)) x, aurora (p.beam s (Complex.I • one i)) x)

lemma dye_ribbon (i x c) :
    dye c (p.ribbon s i x) = aurora (p.beam s (c • one i)) x := by
  rw [ribbon, dye_joint]
  conv_rhs =>
    rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul,
      beam_add, beam_mul, beam_mul, map_add, map_smul, map_smul]
  rfl

lemma cast (i c) : castHue c (p.ribbon s i) = aurora (p.beam s (c • one i)) :=
  funext fun x => p.dye_ribbon s i x c

lemma beam_rev (x) : p.beam s (rev x) = p.beam s x := by
  have : re (rev x) = re x := by rw [re_eq, rev_rev, add_comm, re_eq]
  rw [← beam_re _ _ (rev x), this, beam_re]

lemma conj_ribbon (i : Cal) (x) : p.ribbon s i.flip x = conjugateM (p.ribbon s i x) := by
  refine dye_ext fun c => ?_
  rw [dye_conj, dye_ribbon, dye_ribbon,
    ← beam_rev _ _ (conj c • _), rev_smul, starRingEnd_self_apply, rev_one]

lemma inv_unit (i : Cal) : inv (one i) = i.parity • one i := by
  ext j
  by_cases h : j = i
  · subst j; simp [inv_apply, one_apply]
  · simp [inv_apply, one_apply, h]

lemma flip_ribbon (h : ∀ x, reflector (p.beam s x) = p.beam s (inv x)) (i : Cal) (x) :
    pullBoth (p.ribbon s i (Yard.flip x)) (-eta 4) = i.parity • p.ribbon s i x := by
  refine dye_ext fun c => ?_
  rw [dye_pull, dye_ribbon, dye_mul, dye_ribbon]
  change reflector (aurora _) x = _
  rw [mirror_twice, h, map_smul, inv_unit, smul_comm c, beam_mul, map_smul]
  rfl

end Postcard

lemma two_color {p : ℝ} {f : Hy Pert} (h : ∀ c : ℂ, Mist s Uₘ p (castHue c f)) :
    Mist s Uₘ p f :=
  (((h 1).pair (h Complex.I)).map joint).eq (.of_forall (funext fun _ => dye_both _))

lemma Mist.diff_step {p : ℝ} {g : Hy Rep} (h : Mist s Uₘ p g) (a : ℝ) :
    Mist s Uₘ p (fun y => g (y + tx a 0) - g y) := by
  intro y hy
  have hz : Veil s (y + tx a 0) :=
    hy.drift (hy.wall.mono fun h => by simpa [defZ, sp_add] using h) (by
      simpa only [add_sub_cancel_left] using
        (RPrice.const _).mono (by norm_num : (-4:ℝ) ≤ 0))
  refine (((h _ hz).comp_sub (f:=fun y => y + tx a 0) ?_)).sub (h y hy)
  simp only [add_sub_add_right_eq_sub]
  exact .shift

lemma per_dawn {g : Rep} {a : ℝ} (h : Function.Periodic g (tx a 0)) :
    Function.Periodic (aurora g) (tx a 0) := by
  intro x
  have e : night (tx a 0) = -tx a 0 := by rw [night_tx, ← tx_neg, neg_zero]
  change pull (g (night _)) _ = _
  rw [map_add, e, h.neg]
  rfl

lemma Safe.repeat (hp : Safe p) (hx : RPrice 0 x) :
    Mist s Uₘ (0.997*Pₘ) (fun y =>
      aurora (p.beam (-s) x) (y + tx (2*π) 0) - aurora (p.beam (-s) x) y) :=
  ((hp.through hx).dawn.diff_step (2*π)).eq (hp.flash_period.mono fun h => funext fun y => by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, per_dawn (h x), sub_sub_sub_cancel_right])

variable (i : Family Cal)

lemma price_note : RPrice 0 (one i) :=
  (RPrice.const (1:ℝ)).of_le_real (.of_forall (Tune.norm_one _).le)

lemma price_c (c : ℂ) : RPrice 0 (c • one i) := by
  simpa only [zero_add] using (RPrice.const c).smul (price_note i)

lemma mist_canon : Mist s Uₘ (-Uₘ) (canon i) := by
  refine two_color fun c => ?_
  simp only [← xray_one, hue_xray]
  exact ((price_c i c).solo_mist.mono (by price [])).dawn

lemma Safe.ribbon (hp : Safe p) : Mist s Uₘ (-Uₘ) (p.ribbon (-s) i) := by
  refine two_color fun c => ?_
  simp only [Postcard.cast]
  exact (hp.beam (price_c i c)).dawn

lemma Safe.ribbon_diff (hp : Safe p) :
    Mist s Uₘ (0.497*Pₘ) (p.ribbon (-s) i - canon i) := by
  refine two_color fun c => ?_
  simp only [cast_sub, Postcard.cast, ← xray_one, hue_xray]
  exact (hp.first (price_c i c)).dawn.eq (.of_forall (map_sub aurora _ _))

lemma cast_gap (c f v) :
    castHue c (fun y => f (y+v) - f y) =
      fun y => castHue c f (y+v) - castHue c f y :=
  cast_sub c (fun y => f (y+v)) f

lemma Safe.ribbon_step (hp : Safe p) :
    Mist s Uₘ (0.997*Pₘ) (fun y =>
      p.ribbon (-s) i (y+tx (2*π) 0) - p.ribbon (-s) i y) := by
  refine two_color fun c => ?_
  simp only [cast_gap, Postcard.cast]
  exact hp.repeat (price_c i c)

end

/-!
## Along the route
-/

open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

open Tune Trine
variable [OptNorm] [SecMetric] [SecNorm] [Ward.MetricTheory] [OscAPI] [SchAPI]
variable [Collar.Theory] [Collar.ShiftAPI]
variable {s t : Hy ℝ} {p q : Family Postcard} {x : BTune}
variable [TT.Theory]
variable [Loom] [Puffer] {f : Fabric}

open Years
variable [Dial] [PufferOK] [KGeom] [ArcTheory] [CombTheory]
variable {l : File} {z : Family Spool} {i : Family Cal} {y : Hy (V 4)}

def lamp [UIdx] (l : ℝ → Postcard) : Loupe where
  J s := (l (-s)).ribbon (-s)

def Linked (l : File) (z : Family Spool) : Prop :=
  ∀ s : Hy ℝ, Moderate s → RPrice (2*Pₘ) ((l (-s)).meter.motor - z.B s)

lemma Linked.sync (k : Linked l z) (hs : Afloat s) (hx : RPrice 0 x) :
    RPrice (2*Pₘ+0) ((l (-s)).tick x - z.rhs s x) :=
  ((k s hs.mod).app hx).of_norm_le (.of_forall (by
    intro
    change ‖J _ - J _‖ ≤ _
    rw [← map_sub, norm_J]
    exact le_rfl))

namespace Route

variable (h : Route f l) (k : Linked l z)
include h k

lemma coherent (hs : Afloat s) (ht : Afloat t) (hd : RPrice (-4) (t-s))
    (hx : RPrice 0 x) (hb : Ev (cut (mid/2) x = x)) :
    Mist (-s) Uₘ (1.495*Pₘ)
      ((l (-s)).beam (-s) x - (l (-t)).beam (-t) x - (t-s) • solo (z.rhs s x)) := by
  have hd' : RPrice (-4) (-s - -t) := by simpa only [neg_sub_neg] using hd
  have e := (h.safe hs.neg).coherent (h.safe ht.neg) (h.rhyme hs.neg.mod hd') hd' hx hb
  refine e.sub_trans ((((k.sync hs hx).solo_mist.scale hd).mono (by price [])).eq ?_)
  exact .of_forall (fun [UIdx] => by rw [neg_sub_neg, solo_sub, smul_sub])

omit h k in
lemma muted [UIdx] {i : Cal} (hi : i.vol ≤ mid/2) (c : ℂ) :
    cut (mid/2) (c • one i) = c • one i := by
  rw [map_smul]
  congr 1
  ext j
  by_cases e : j = i
  · subst j; rw [cut_apply, ite_eq_left hi]
  · simp [cut_apply, one_apply, e]

lemma err (hs : Afloat s) (ht : Afloat t) (hd : RPrice (-4) (t-s))
    (hi : Ev (i.vol ≤ mid/2)) :
    Mist s Uₘ (1.495*Pₘ)
      ((lamp l).J s i - (lamp l).J t i - (t-s) • xray (z.rhs s (one i))) := by
  refine two_color fun c =>
    (h.coherent k hs ht hd (price_c i c) (hi.mono fun hi => muted hi c)).dawn.eq (.of_forall ?_)
  intro
  rw [map_sub, map_sub, map_smul, cast_sub, cast_sub, cast_mul, hue_xray]
  simp only [lamp, Postcard.cast, Spool.rhs, map_smul]
  rfl

lemma sharp (hs : Ev (Active s)) (hi : Ev (i.vol ≤ mid/2)) (hy : Ev (Within s y)) :
    Ev ((lamp l).Sharp z s i y) := by
  have sf := Afloat.active hs
  have ys := Veil.window hy
  have hp := h.safe sf.neg
  have e : Ev (∀ t, Active t → Within t y →
      jnorm 100 ((lamp l).J s i - (lamp l).J t i - (t-s) • xray (z.rhs s (one i))) y ≤ M ^ (1.4:ℝ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_imp.mpr fun hy =>
      (h.err k sf (.active ht) ((Veil.window hy).time.sub_symm.sub_trans ys.time) hi _ ys).le_M
        width_pos.le (by price [])
  filter_upwards [e, hp.ice_beam, (hp.ribbon i).smooth ys,
    (hp.ribbon_diff i _ ys).le_M (k:=100) (q:=0.469) width_pos.le (by price []),
    (hp.ribbon_step i _ ys).le_M (k:=100) (q:=0.9) width_pos.le (by price [])]
    with _ he hic sm di st using
    ⟨Postcard.conj_ribbon .., Postcard.flip_ribbon _ _ (hic _) i y, sm, di, st, he⟩

omit h k in
lemma canon_ok (hy : Ev (0 ≤ defZ y)) :
    Ev (ContDiffAt ℝ ∞ (canon i) y ∧ jnorm 100 (canon i) y ≤ M ^ (-0.011:ℝ)) :=
  let g := mist_canon i _ (.here hy)
  g.cd.and (g.le_M width_pos.le (by price []))

omit h k
open Quill WGeo

variable [WAction.Theory] [FG.Theory]

lemma paper (hs : Afloat s) (hy : Veil s y) : Ev (Paper Yard.past y) := by
  obtain ⟨_, hr, _⟩ := PufferOK.euler
  filter_upwards [hs.neg.float hy.flip, hs.neg.metric hy.flip, PufferOK.gloss, hr]
    with _ ha hm hg hr using paper_back ha hm hg hr

include h

lemma writes (hs : Ev (Active s)) (hy : Ev (Within s y)) (i : Family Cal) (c : Hy ℂ) :
    Ev (let g := castHue c ((lamp l).J s i)
        Writes Yard.past g (nib Yard.past g) y ∧
        jnorm 100 (delta (nib Yard.past g)) y ≤ M ^ (1.4:ℝ) * ‖c‖) := by
  have hs := Afloat.active hs
  have hc : RPrice 0 (‖c‖⁻¹ • c) :=
    (RPrice.const (1:ℝ)).of_le_real (.of_forall (by
      intro
      by_cases e : c = 0
      · rw [e, smul_zero, norm_zero]; exact zero_le_one
      exact (norm_smul_inv_norm e).le))
  have hx := hc.smul (price_note i)
  rw [zero_add] at hx
  have m := (h.mark hs.neg hx).dawn
  filter_upwards [m.write (fun _ => paper hs) 100 (show 1.4*Pₘ < _ by price []) (.window hy)]
    with _ he
  have e : ‖c‖ • ‖c‖⁻¹ • c = c := by
    by_cases ec : c = 0
    · simp [ec]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr ec) c
  specialize he ‖c‖
  rw [norm_norm, ← map_smul, ← Postcard.beam_mul, ← smul_assoc, e] at he
  dsimp only [lamp]
  rw [Postcard.cast, M_step]
  exact he

omit h in
/-- Block version of `Soft.cal_nonempty`, following its exp bound. -/
lemma nonempty_cal [UIdx] : Nonempty Cal := by
  have hb : 1 ≤ -Real.log d := by simpa only [pow_zero] using Scene.tiny.log (Nat.zero_le _)
  have hm : 3 ≤ mid := by
    rw [mid, M_step, stepR_eq, Real.rpow_def_of_pos (show 0 < Zoom.eps from d_pos)]
    change 3 ≤ Real.exp (Real.log d * (-chi*Pₘ))
    rw [neg_mul, mul_neg, ← neg_mul]
    refine (Real.add_one_le_exp _).trans' ?_
    have hh : (1:ℝ)*2 ≤ _ := mul_le_mul hb (show 2 ≤ chi*Pₘ by unfold chi; price [])
      zero_lt_two.le (zero_le_one.trans hb)
    linarith only [hh]
  exact ⟨⟨(.pos, ⟨0, 0, 0⟩), by change ((3:ℕ):ℝ) ≤ mid; norm_num; exact hm⟩⟩

include k

theorem focuses : Ev ((lamp l).Focuses z Yard.past) := by
  have : ∀ [UIdx], Nonempty Cal := nonempty_cal
  have a : Ev (∀ s (i : Cal) y, Active s → i.vol ≤ mid/2 → Within s y →
      (lamp l).Sharp z s i y) :=
    ev_forall.mpr fun _ => ev_forall'.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hs => ev_imp.mpr fun hi => ev_imp.mpr fun hy => h.sharp k hs hi hy
  have b : Ev (∀ s i c y, Active s → Within s y →
      let g := castHue c ((lamp l).J s i)
      Writes Yard.past g (nib Yard.past g) y ∧
      jnorm 100 (delta (nib Yard.past g)) y ≤ M ^ (1.4:ℝ) * ‖c‖) :=
    ev_forall.mpr fun _ => ev_forall'.mpr fun i => ev_forall.mpr fun c => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hs => ev_imp.mpr fun hy => h.writes hs hy i c
  have c : Ev (∀ i y, 0 ≤ defZ y →
      ContDiffAt ℝ ∞ (canon i) y ∧ jnorm 100 (canon i) y ≤ M ^ (-0.011:ℝ)) :=
    ev_forall'.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hy => canon_ok hy
  filter_upwards [a, b, c] with _ a b c
  exact ⟨a _ _ _, fun hs _ _ => ⟨_, fun y => b _ _ _ y hs⟩, c⟩

end Route

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
