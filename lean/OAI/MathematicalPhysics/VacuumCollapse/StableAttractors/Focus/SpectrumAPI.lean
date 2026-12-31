module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Verse
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Verse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Ray -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

-- internal

/-!
# Spectral and phase interactions through a node

Supporting the K recurrence. Main theorem: `Track.Funded.pin_bridge`
at end.

Uses circular launch and interference calibration from `Verse`.

* Across a positive pin shift the forcing difference is the calibrated stress
  at the sideband interference, less a macro charge for the peeled singularity.
  Use Panel.Model.cross on exterior and corner panels, calibrating via Conic
  action, and extend through longer axes by aperture silence.
* Meanwhile the phase difference is forced by this same charge plus a regular
  macro field. Integrate it along incoming rays, down to the vertex. This is how
  we read off the pin law for matching.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open Veil ER Set Filter Topology Rows Job.Venue
open Corner hiding Pt
open Control World Aug

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue} {i : j.Id}
variable {s : Track j} {t : Tone} {w d : World j}

-- begin internal

section
open scoped Price

open Focus.Panel
open Focus.Panel (Polar)
open Veil (Branch)
open Pencil (lead)
open Kernel
variable {x : Pt}

/-! ### Emitted profile -/

namespace World

def curtain (j : Job c) (i : j.Id) : ContDiffBump (j.beam i).o :=
  if hw : 0 < j.w then ⟨j.w/2, j.w, half_pos hw, half_lt_self hw⟩ else default

/-- Scalar spectral profile: stress calibration on outgoing rays. -/
def profile (v : j.Venue) (u : Harp j) (i : j.Id) (A : Tip) (x : Pt) : ℝ :=
  curtain j i x * Quartic.intensity (j.base.pull ((j.beam i).a.pos (x 0)))
    (-v.tip u i 1 x) (A 1 x)

variable {u : Harp j} {A : Tip} {x : Pt}

omit [c.Ready]

private lemma intensity_reg (hs : Scene v) (hx : x ∈ (v.hub i 0).unit)
    {p q : Trace} (hp : CAt ⊤ p x) (hq : CAt ⊤ q x) :
    CAt ⊤ (fun y => Quartic.intensity (j.base.pull ((j.beam i).a.pos (y 0))) (p y) (q y)) x := by
  have ha := (hs.sound.heart i).axis_short hx.1.le
  let g := fun y : Pt => j.base.pull ((j.beam i).a.pos (y 0))
  have hu : CAt ⊤ (fun y => invTen (g y)) x := by
    have h : CAt ⊤ (fun y => j.G ((j.beam i).a.pos (y 0))) x :=
      ha.at_pos.1.comp (f := fun y : Pt => (j.beam i).a.pos (y 0)) x
        (ha.pos_reg.comp (f := fun y : Pt => y 0) x (contDiffAt_pi.mp contDiffAt_id 0))
    exact (h.matInv ha.at_pos.2.self_of_nhds.lorentz.det).pack
  have hw : CAt ⊤ (fun y => Raw.deWitt (Quartic.cup (g y)) (star (p y)) (q y)) x := by
    refine Raw.deWitt.polyrel (PolyRel.reg ℂ ⊤ x) 0 0 0
      (fun y => Quartic.cup (g y)) 0 (fun i => ?_)
      (fun y => star (p y)) 0 (fun i => ?_) q 0 (fun i => contDiffAt_pi.mp hq i)
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp hu i)
    · exact Complex.conjCLE.contDiff.contDiffAt.comp x (contDiffAt_pi.mp hp i)
  exact Complex.reCLM.contDiff.contDiffAt.comp x hw

lemma support (hs : Scene v) (hn : profile v u i A x ≠ 0) : dist x (j.beam i).o ≤ j.w := by
  have hc : x ∈ Function.support (curtain j i) := left_ne_zero_of_mul hn
  rw [ContDiffBump.support_eq, curtain, dite_eq_left hs.sound.pos] at hc
  exact (Metric.mem_ball.mp hc).le

/-- Tip gates on the tested diamond. -/
structure Hue (v : j.Venue) (u : Harp j) (i : j.Id) (A : Tip) : Prop where
  tip : COn ⊤ (v.tip u i 1) (v.hub i 0).unit
  burst : COn ⊤ (A 1) (v.hub i 0).unit
  support : ∀ x ∈ (v.hub i 0).unit, v.tip u i 1 x ≠ 0 → x ∈ (v.hub i 0).cap (j.w/2)
  cz : ∀ x ∈ (v.hub i 0).unit,
    Quartic.Czero (j.base.pull ((j.beam i).a.pos (x 0))) (X.tail x) (A 1 x)

namespace Hue
variable (h : Hue v u i A) (hs : Scene v)
include h hs

lemma smooth : COn ⊤ (profile v u i A) {x | Label x} := by
  intro x hx
  by_cases hw : dist x (j.beam i).o ≤ j.w
  · have ht := labels_time (show x ∈ Labels (j.beam i).o j.w from ⟨hx, hw⟩)
    have hy : x ∈ (v.hub i 0).unit :=
      ⟨ht.trans_lt (show j.w < v.T by price only [hs.sound.narrow, hs.sound.pos]), hx⟩
    exact (curtain j i).contDiff.contDiffAt.mul (intensity_reg hs hy (h.tip x hy).neg (h.burst x hy))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
      (lt_mem_nhds (not_le.mp hw))] with y hy
    by_contra hn
    exact hy.not_ge (World.support hs hn)

lemma exact_profile (hx : x ∈ (v.hub i 0).unit) :
    profile v u i A x =
      Quartic.intensity (j.base.pull ((j.beam i).a.pos (x 0))) (-v.tip u i 1 x) (A 1 x) := by
  rw [profile]
  by_cases he : v.tip u i 1 x = 0
  · rw [he, neg_zero, intensity_zero_left, mul_zero]
  rw [(curtain j i).one_of_mem_closedBall _, one_mul]
  rw [curtain, dite_eq_left hs.sound.pos]
  exact (Hub.cap_subset_labels _ _ (h.support x hx he)).2

end Hue
end World

/-! ### Forcing change on a regular panel -/

namespace Panel
omit [c.Ready]

lemma rate_ice (j : Job c) (x : Pt) (φ : ScalF) (g : TenF) :
    rate (j.floor x φ) x g 0 = j.base.ice.linF j.base.pull g x := by
  rw [rate, Pi.zero_apply, show (0 : Ports ℝ).drive = 0 from rfl, sub_zero]
  have e : (0 : Ports ℝ).input g x = (0 : Frozen).input g x := by
    have he : (0 : Frozen).data x = 0 := by
      rw [Frozen.data, show (0 : Frozen).a = 0 from rfl, grad_zero]
      funext i
      cases i <;> rfl
    rw [Frozen.input, he]; rfl
  rw [e]
  rfl

lemma ice_off (j : Job c) {g : TenF} (hg : g =ᶠ[𝓝 x] 0) :
    j.base.ice.linF j.base.pull g x = 0 := by
  rw [← rate_ice _ _ 0, rate_congr (Match.germ hg) rfl, rate_zero]

end Panel

structure BeatRow (N : ℕ) (t : Tone) : Prop where
  even : Even N
  large : 4 ≤ N
  tick : t.tick = ⟨N, true⟩
  mean : t.k = 0

variable {N : ℕ}

lemma BeatRow.lead_lower (h : BeatRow N t) : lead.tick < (⟨N, true⟩ : Tick) := by
  have hn := h.large
  refine lt_of_le_of_ne ⟨show 1 ≤ N by omega, le_top⟩ ?_
  intro he
  have : (false : Bool) = true := congrArg Tick.δ he
  contradiction

lemma BeatRow.side (h : BeatRow N t) :
    ∃ s : Tone, s.tick = ⟨N-1, true⟩ ∧ s.k = 1 := by
  obtain ⟨m, hm⟩ := h.even
  have hn := h.large
  exact ⟨⟨m, m-1, true⟩, Tick.ext (by simp only [Tone.tick_n, Tone.n]; omega) rfl,
    by simp only [Tone.k]; omega⟩

namespace Panel
variable {P Q : Panel} {g : TenF}

structure Transfer (j : Job c) (P Q : Panel) (x : Pt) (N : ℕ) (t : Tone) (g : TenF) : Prop where
  row : BeatRow N t
  swing : Swing N P Q
  pre : AtDeck P j x ⟨N, true⟩
  post : AtDeck Q j x ⟨N, true⟩
  charge : Match x (Q.g t - P.g t) g
  ink : P.d t = Q.d t

namespace Transfer
variable (h : Transfer j P Q x N t g)
include h
omit [c.Ready]

lemma leader : P.a lead = Q.a lead :=
  h.swing.a lead h.row.lead_lower (fun he =>
    Bool.false_ne_true (congrArg Tick.δ he))

lemma jets (a : Tone) (ha : a.tick ≤ t.tick) (he : a.δ = false ∨ a.n + 1 < t.n) :
    Q.jet x a = P.jet x a := by
  have hn : t.n = N := congrArg Tick.n h.row.tick
  have lower (m : ℕ) (hm : N ≤ m+1) : a.tick ≠ (⟨m, true⟩ : Tick) := by
    intro e
    have h1 : a.n = m := congrArg Tick.n e
    have h2 : a.δ = true := congrArg Tick.δ e
    rcases he with he | he
    · simp [he] at h2
    omega
  have hl := lt_of_le_of_ne (ha.trans h.row.tick.le) (lower N (Nat.le_succ _))
  have hs := lower (N-1) (by omega)
  exact (jet_congr (fun _ => .eq (h.swing.g _ hl)) (fun _ => congrFun (h.swing.d _ hl) x)
    (fun _ => .eq (h.swing.φ _ hl)) (fun _ => .eq (h.swing.a _ hl hs))).symm

lemma force_law {φ : ScalF} (he : Match x (Q.φ 0) φ)
    {a : Tone} (ha : a.tick = ⟨N-1, true⟩) (hk : a.k = 1)
    (hl : Polar (j.base.pull x) (grad4 φ x) (P.a lead x))
    (hs : Polar (j.base.pull x) (grad4 φ x) (Q.a a x - P.a a x)) :
    Q.force j t x - P.force j t x =
      accel (j.base.pull x)
        (Quartic.intensity (j.base.pull x) (P.a lead x) (Q.a a x - P.a a x) •
          Raw.symMul (grad4 φ x) (grad4 φ x)) -
      j.base.ice.linF j.base.pull g x := by
  rw [h.leader] at hl ⊢
  have hn : t.n = N := congrArg Tick.n h.row.tick
  have e := (h.post.model _).cross (t := t) (Q := P) (h.post.base he)
    (by rw [h.row.tick]; exact h.post.toActual)
    (by rw [h.row.tick]; exact h.pre.toActual)
    h.row.mean (congrArg Tick.δ h.row.tick) hk (by rw [hn]; exact ha) hl hs h.jets
  rw [h.ink, sub_self, rate_congr h.charge rfl, rate_ice] at e
  rw [force_diff h.post.nz e, neg_sub]
  rfl

lemma off
    (hl : P.a lead x = 0)
    (hs : ∀ a : Tone, a.tick = ⟨N-1, true⟩ → Q.a a x = P.a a x) :
    Q.force j t x - P.force j t x =
      -j.base.ice.linF j.base.pull g x := by
  obtain ⟨a, ha, hk⟩ := h.row.side
  have e : Q.a a x - P.a a x = 0 := sub_eq_zero.mpr (hs a ha)
  rw [h.force_law (.eq rfl) ha hk (by rw [hl]; exact .zero) (by rw [e]; exact .zero),
    e, intensity_zero, zero_smul, (accel_linear _).map_zero, zero_sub]

end Transfer
end Panel

lemma Panel.Transfer.on {P Q : Panel} {g : TenF} {u : Harp j} {A : Tip} {S : Set Pt}
    (h : Transfer j P Q x N t g)
    (hx : LitRay v i x) (hl : Leading v u w)
    (hz : Hue v u i A) (hb : Bursts i S N P Q A) (hs : x ∈ S)
    (he : Match x (Q.φ 0) (j.beam i).phase) (hp : P.a lead x = v.strum u i 1 x) :
    Q.force j t x - P.force j t x =
      accel (j.base.pull x) (packet j.G (j.beam i) (8*j.w) (profile v u i A) x) -
      j.base.ice.linF j.base.pull g x := by
  obtain ⟨a, ha, hk⟩ := h.row.side
  have e : Q.a a x - P.a a x = _ := hb a ha hk hs
  have hy := hx.unit 0
  rw [h.force_law he ha hk]
  · rw [hp, e, hx.stress u (A 1) _ (hl.spin _ _ hy).1 (hz.cz _ hy) (hz.exact_profile hx.scene hy)]
  · rw [hp]; exact (hl.spun hx).toPolar
  · rw [e]; exact hx.sidePolar _ (hz.cz _ hy)

/-! ### Local identity on a whole scene -/

namespace Scene
variable (hs : Scene v)
include hs

omit [c.Ready] in
lemma w_half : j.w < v.half := by
  price only [hs.sound.narrow_half, hs.sound.pos]

omit [c.Ready] in
lemma spot_width : j.w ≤ 2*v.half := by price only [hs.w_half, hs.sound.pos]

omit [c.Ready] in
lemma offWidth (hx : x ∈ v.exterior) : x ∉ closure (j.spot i j.w) :=
  fun h => hx.2 (Job.spot_boxes
    (hs.sound.larger_spot (by price only [hs.sound.half_pos]) hs.w_half h))

lemma wing (hx : x ∈ v.hall i) (hn : x ∉ v.room i) (ha : x ∉ Control.axis j i) :
    x ∉ (j.beam i).tube j.G j.w ∧ j.w < |x 0 - j.tv i| := by
  have hr : rad (v.loc i x) = 0 :=
    (rad_nonneg _).eq_or_lt.resolve_right (fun h => hn ⟨hx, h⟩) |>.symm
  have hy : X.tail (v.loc i x) = 0 := len_eq_zero.mp hr
  have hp : (j.beam i).a.pos (x 0) = x := by
    have e : v.loc i x = X.cons (x 0) 0 := by
      rw [← hy]; conv_rhs => arg 1; rw [← loc_time v i x]
      simp
    have g := hs.lab_loc hx
    rw [e] at g
    simpa [Axis.lab, Axis.pos] using g
  have hw : j.w < |x 0 - j.tv i| := lt_of_not_ge (fun h => ha ⟨_, h, hp⟩)
  refine ⟨?_, hw⟩
  rintro ⟨-, y, l, e⟩
  have ly : |y 0 - j.tv i| ≤ j.w := labels_time l
  have g := ((hs.sound.heart i).radius_fire l.1
    (ly.trans (by price only [hs.sound.narrow, hs.sound.pos]))
    (hs.sound.core_time (hs.hall_core hx))).1
  rw [e, ← loc_eq v] at g
  have : |x 0 - y 0| = 0 := by
    change radius _ = 0 at hr
    price only [hr, g, abs_nonneg (x 0 - y 0)]
  exact hw.not_ge ((sub_eq_zero.mp (abs_eq_zero.mp this)).symm ▸ ly)

lemma spot_hall (hx : x ∈ closure (j.spot i j.w)) : x ∈ v.hall i := by
  have h : v.loc i x ∈ (v.hub i 0).dom := by
    rw [loc_eq]
    exact hs.sound.spot_dom hs.spot_width hx 0
  exact h

lemma spot_room (hx : x ∈ closure (j.spot i j.w)) (ha : x ∉ Control.axis j i) :
    x ∈ v.room i :=
  not_not.mp fun h => (hs.wing (hs.spot_hall hx) h ha).2.not_ge
    (hs.sound.spot_bound hs.spot_width hx).1

omit [c.Ready] in
lemma scene_big : Control.scene v i ⊆ (j.beam i).scene j.G v.T (32*j.w) :=
  union_subset_union (Beam.tube_mono (by price only [hs.sound.pos])) Subset.rfl

lemma scene_chart (hx : x ∈ Control.scene v i) (ha : x ∈ j.arena) :
    x ∈ v.exterior ∨ x ∈ v.hall i := by
  rcases hs.arena_chart ha with h | ⟨k, n, y, hy, rfl⟩
  · exact .inl h
  obtain ⟨rfl, rfl⟩ := hs.sound.isolated k i n y (.inr (hs.hall_core hy)) (hs.scene_big hx)
  simpa [j.echo_zero] using Or.inr hy

omit [c.Ready] in
lemma scene_tubes (hx : x ∈ Control.scene v i)
    (hn : x ∉ (j.beam i).tube j.G (2*j.w)) : x ∉ j.tubes (2*j.w) := by
  rintro ⟨k, n, h⟩
  obtain ⟨rfl, en⟩ := hs.sound.isolated i k (-n) x (hs.scene_big hx)
    (.inl (Beam.tube_mono hs.two.2 h))
  rw [en, j.echo_zero] at h
  exact hn h

lemma no_scene (ha : x ∈ j.arena) (hn : ∀ i n, j.echo n x ∉ Control.scene v i) :
    x ∈ v.exterior ∧ x ∉ j.tubes (2*j.w) := by
  constructor
  · rcases hs.arena_chart ha with h | ⟨i, n, y, hy, rfl⟩
    · exact h
    exact False.elim (hn i (-n) (by rw [j.echo_neg_echo]; exact .inr (hs.hall_core hy)))
  · rintro ⟨i, n, h⟩
    exact hn i (-n) (.inl (Beam.tube_mono (by price only [hs.sound.pos]) h))

omit [c.Ready] in
lemma packet_off {u : Harp j} {A : Tip}
    (hx : x ∉ (j.beam i).tube j.G j.w) :
    packet j.G (j.beam i) (8*j.w) (profile v u i A) x = 0 := by
  unfold packet
  dsimp only
  split
  next hp =>
    have hg := hs.sound.beam_of (w := 8*j.w) (by price only [hs.sound.pos]) i
    have hy := (hg.mem hp.1).1
    have he : profile v u i A ((j.beam i).dec x) = 0 := by
      by_contra hn
      have hl : (j.beam i).dec x ∈ Labels (j.beam i).o j.w := ⟨hy, World.support hs hn⟩
      exact hx (Beam.punct_tube ((hg.punct_iff hp.1 (by price only [hs.sound.pos])).mpr hl))
    rw [he, zero_div, zero_smul]
  next => rfl

lemma hall_echo_interior (hx : x ∈ v.hall i) (n : ℤ) :
    j.echo n x ∈ interior j.arena := by
  have h : Tendsto (j.echo (-n)) (𝓝 (j.echo n x)) (𝓝 x) := by
    simpa [ContinuousAt, j.echo_neg_echo] using (j.echo_reg (-n) (j.echo n x)).continuousAt
  exact mem_interior_iff_mem_nhds.mpr <|
    (h.eventually (hs.hall_open.eventually_mem hx)).mono fun _ hy => by
      simpa only [j.echo_echo_neg] using! (hs.hall_echo hy n)

end Scene

/-! ### Singular estimate and corner traces -/

local notation "rootInv" => (-1/2 : ℝ)

lemma BeatRow.extract {R : Type} [Zero R] (h : BeatRow N t) (u : Rows R) :
    cell N 0 true u = coef t u := by
  rw [← h.mean, ← show t.n = N from congrArg Tick.n h.tick,
    ← show t.δ = true from congrArg Tick.δ h.tick, Rows.cell_self]

/-- Transition to ordinary symbol estimates inside. -/
def HalfSize (h : Hub) (f : W) : Prop :=
  CN ordinary h.punct (fun x => rad x ^ rootInv) f

lemma halfSize_of {G : Gauge} {h : Hub} {f : ℋ W}
    (hf : PH G h .outer 0 f) (hh : h.Good) : Ev (HalfSize h f) := by
  have e := hf.outer_cn_full hh (1/2) (by norm_num)
  rw [show (-(↑(0 : ℕ) : ℝ) : ℝ)/4 - 1/2 = rootInv by norm_num] at e
  exact e

lemma Scene.fit_loc (hs : Scene v) {x : ℋ Pt} (hx : Ev (x ∈ v.room i)) :
    ordinary.Fits ⊤ (v.loc i) x (fun _ => (rad (v.loc i x))⁻¹) (Corner.cost (v.loc i x)) := by
  let r : ℋ ℝ := rad (v.loc i x)
  have hr : Ev (r ∈ Ioc (0 : ℝ) 1) := by
    evt [hx] with hx
    have hg := (loc_punct hx 0).1
    change |v.loc i x 0 - j.tv i| + 4*r < v.T at hg
    exact ⟨hx.2, by price only [hg, hs.sound.small, abs_nonneg (v.loc i x 0 - j.tv i)]⟩
  have hu := (hs.loc_unit (G := ordinary) (hx.mono (fun k => room_hall k))).drift
  have hd : ordinary.Drift ⊤ (v.loc i) x (fun _ => r⁻¹) r := by
    refine ⟨hu.uc, fun w hn hw hm => (hu.bound w hn hw hm).trans (.of_le ?_)⟩
    obtain _ | ⟨a, w⟩ := w
    · exact (hn rfl).elim
    evt [hr] with hr
    simpa [show (1 : Fin 4 → ℝ) = fun _ => 1 from rfl, ← mul_assoc, hr.1.ne', abs_of_pos hr.1]
      using one_le_pow₀ ((one_le_inv₀ hr.1).mpr hr.2) (n := w.length)
  refine hd.fits (fun k => .of_le ?_)
  evt [hr] with hr
  change ‖(if k = 0 then (1 : ℝ) else r⁻¹) * r‖ ≤ |1|
  split
  · simpa [abs_of_pos hr.1] using hr.2
  · simp [hr.1.ne']

abbrev JumpSize (v : j.Venue) (w d : World j) (t : Tone) (i : j.Id) (n : ℤ) :=
  ∀ l, HalfSize (v.hub i 0)
    (coef t ((d.coil i n).sing .outer l) - coef t ((w.coil i n).sing .outer l))

namespace World

/-- The charge at the node, extended by zero outside its chart. -/
def hole (v : j.Venue) (w d : World j) (t : Tone) (i : j.Id) (n : ℤ) : TenF :=
  (v.room i).indicator (d.snag v i n t - w.snag v i n t)

/-- Settings for analyzing the state pair through a pin shift. -/
structure Sway (v : j.Venue) (N : ℕ) (w d : World j) (A : Horn j) (t : Tone) : Prop where
  row : BeatRow N t
  pre : Chart v true w ⟨N, true⟩
  post : Chart v true d ⟨N, true⟩
  shift : Shifted v N w d A
  size (i : j.Id) (n : ℤ) (_ : 0 ≤ n) : JumpSize v w d t i n

variable {A : Horn j} {n : ℤ}

local notation "H" => (hole v w d t i n)

omit [c.Ready] in
lemma hole_room (hx : x ∈ v.room i) :
    H x = d.snag v i n t x - w.snag v i n t x :=
  indicator_of_mem hx _

namespace Sway
variable (h : Sway v N w d A t)
include h

omit [c.Ready] in
lemma scene : Scene v := h.pre.scene

omit [c.Ready] in
lemma leaf : Parallel w d t.tick := h.row.tick.symm ▸ h.shift.same

omit [c.Ready] in
lemma metric (n) : (w.ep n).g t = (d.ep n).g t := by
  rw [ep_g, ep_g, h.leaf.chord]

omit [c.Ready] in
lemma ink (n) : (w.ep n).d t = (d.ep n).d t := by
  rw [ep_d, ep_d, h.leaf.ink]

lemma hole_germ (hx : x ∈ v.room i) :
    H =ᶠ[𝓝 x] (d.cp v i n).g t - (w.cp v i n).g t := by
  rw [cp_g, cp_g, h.metric, add_sub_add_left_eq_sub]
  exact (h.scene.room_open.eventually_mem hx).mono fun _ hy => hole_room hy

omit [c.Ready] in
lemma small (hn : H x ≠ 0) :
    |x 0 - j.tv i| ≤ j.w/2 ∧ rad (v.loc i x) ≤ j.w/2 := by
  by_cases hx : x ∈ v.room i
  · by_cases hd : d.snag v i n t x = 0
    · exact h.pre.localized i n t h.row.tick.le x hx
        (fun he => hn (by rw [hole_room hx, hd, he, sub_self]))
    · exact h.post.localized i n t h.row.tick.le x hx hd
  · exact (hn (indicator_of_notMem hx _)).elim

lemma hole_off (hx : x ∉ closure (j.spot i j.w)) : H =ᶠ[𝓝 x] 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx] with y hy
  by_contra hn
  obtain ⟨ha, hb⟩ := h.small hn
  apply hy
  apply subset_closure
  apply (h.scene.sound.spot_iff h.scene.spot_width).mpr
  rw [← loc_eq v]
  exact ⟨ha.trans_lt (by price only [h.scene.sound.pos]),
    hb.trans_lt (by price only [h.scene.sound.pos])⟩

lemma hole_ext (hx : x ∈ v.exterior) : H =ᶠ[𝓝 x] 0 := h.hole_off (h.scene.offWidth hx)

lemma hole_room_reg (hy : x ∈ v.room i) : CAt ⊤ H x :=
  (((h.post.actual hy).g t h.row.tick.le).sub
    ((h.pre.actual hy).g t h.row.tick.le)).congr_of_eventuallyEq (h.hole_germ hy)

lemma hole_smooth : COn ⊤ H (Control.axis j i)ᶜ := by
  intro x hx
  by_cases hg : x ∈ closure (j.spot i j.w)
  · exact h.hole_room_reg (h.scene.spot_room hg hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (h.hole_off hg)

omit [c.Ready] in
lemma hole_early (hn : n < 0) : H = 0 := by
  have ht : (true && t.δ) = true := congrArg Tick.δ h.row.tick
  rw [hole, (h.pre.toShape.cp_early ht hn).1, (h.post.toShape.cp_early ht hn).1,
    sub_self]
  exact indicator_zero _ _

lemma ext (hx : x ∈ v.exterior) (n) :
    Transfer j (w.ep n) (d.ep n) x N t 0 :=
  ⟨h.row, h.shift.ext n, h.pre.toShape.deck h.scene n hx _, h.post.toShape.deck h.scene n hx _,
    .eq (by rw [h.metric, sub_self]), h.ink n⟩

lemma node (hx : x ∈ v.room i) :
    Transfer j (w.cp v i n) (d.cp v i n) x N t H :=
  ⟨h.row, h.shift.node i n, h.pre.deck hx, h.post.deck hx, .germ (h.hole_germ hx).symm, h.ink n⟩

lemma hollow : Hollow j i H := by
  refine ⟨h.hole_smooth, ?_, ?_⟩
  · intro x hx
    rw [← loc_eq v]
    have he : j.w/2 ≤ j.w := by price only [h.scene.sound.pos]
    exact ⟨(h.small hx).1.trans he, (h.small hx).2.trans he⟩
  · intro x _ hr
    simp_rw [← loc_eq v] at hr ⊢
    by_cases hn : n < 0
    · rw [h.hole_early hn]
      exact Gauge.Sym.zero
    by_cases hx : Ev (x ∈ v.room i)
    · refine Gauge.Sym.pi fun l => ?_
      have a := h.size i n (not_lt.mp hn) l _ (hx.mono (fun k => loc_punct k 0))
      refine ((a.comp (h.scene.fit_loc hx)).clm Complex.reCLM).congr ?_
      evt [hx] with hx
      filter_upwards [h.scene.room_open.eventually_mem hx] with y hy
      rw [World.hole_room hy]; rfl
    refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hx, hr] with hx hr
    exact h.hole_off (fun k => hx ⟨h.scene.spot_hall k, hr⟩)

end Sway

/-! ### Force identity -/

/-- Ingredients for the global force identity. -/
structure Concert (v : j.Venue) (N : ℕ) (w d : World j) (A : Horn j) (t : Tone)
    (f g : TenF) (u : Harp j) : Prop extends Sway v N w d A t where
  lead : Leading v u w
  tint (i : j.Id) (n : ℤ) : Hue v u i (A i n)
  msg : Message v w t f
  msg' : Message v d t g

namespace Concert
variable {u : Harp j} {f g : TenF}
variable (h : Concert v N w d A t f g u)
include h

lemma via_ext (hx : x ∈ v.exterior) (n) :
    pullTen j.base.phi (g - f) (j.echo n x) = (d.ep n).force j t x - (w.ep n).force j t x := by
  rw [pullTen_sub, Pi.sub_apply, h.msg'.ext (h.scene.echo_ext.mpr hx),
    h.msg.ext (h.scene.echo_ext.mpr hx), ep_force _ h.scene.ground, ep_force _ h.scene.ground]

lemma ext_off (hx : x ∈ v.exterior) (hn : x ∉ j.tubes (2*j.w)) (n) :
    pullTen j.base.phi (g - f) (j.echo n x) = 0 := by
  rw [h.via_ext hx, (h.ext hx n).off, ice_off j EventuallyEq.rfl, neg_zero]
  · exact (h.pre.dark.ep_off h.scene hx hn n _).val
  · exact fun a _ => (h.post.dark.ep_off h.scene hx hn n a).val.trans
      (h.pre.dark.ep_off h.scene hx hn n a).val.symm

lemma off (hx : x ∈ j.arena) (hn : ∀ i n, j.echo n x ∉ Control.scene v i) :
    pullTen j.base.phi (g - f) x = 0 := by
  obtain ⟨he, ht⟩ := h.scene.no_scene hx hn
  rw [← j.echo_zero x]
  exact h.ext_off he ht 0

/-- Scene identity through the long axis.
First exterior calculation; then node calculation on room; finally
the wing of the hall by continuity (packet and charge are quiet there). -/
lemma identity (hs : x ∈ Control.scene v i) (h_arena : x ∈ j.arena) (ha : x ∉ Control.axis j i) :
    let rhs (x : Pt) :=
      accel (j.base.pull x) (packet j.G (j.beam i) (8*j.w) (profile v u i (A i n)) x) -
        j.base.ice.linF j.base.pull H x
    pullTen j.base.phi (g - f) (j.echo n x) = rhs x := by
  intro rhs
  rcases h.scene.scene_chart hs h_arena with hx | hg
  · unfold rhs
    by_cases hy : x ∈ (j.beam i).tube j.G (2*j.w)
    · have ht : x ∈ v.band i (2*j.w) := ⟨hx, hy⟩
      rw [h.via_ext hx, (h.ext hx n).on (h.scene.rayExt ht) h.lead (h.tint i n)
          (h.shift.beamExt i n) ht (h.post.toShape.sight h.scene n ht ⟨N, true⟩).phase
          (h.lead.ext i n ht),
        ice_off j (h.hole_ext hx), ice_off j EventuallyEq.rfl]
    · rw [h.ext_off hx (h.scene.scene_tubes hs hy), ice_off j (h.hole_ext hx),
        h.scene.packet_off
          (fun a => hy (Beam.tube_mono (by price only [h.scene.sound.pos]) a)),
        (accel_linear _).map_zero, sub_self]

  have room_eq {x : Pt} (hx : x ∈ v.room i) : pullTen j.base.phi (g - f) (j.echo n x) = rhs x := by
    unfold rhs
    rw [pullTen_sub, Pi.sub_apply]
    refine (congrArg₂ (· - ·) (h.msg'.node i n hx) (h.msg.node i n hx)).trans ?_
    by_cases hy : x ∈ v.beamlet i (2*j.w)
    · exact (h.node hx).on (h.scene.rayNode hy) h.lead (h.tint i n)
        (h.shift.beamNode i n) hy (h.post.view hy).phase (h.lead.node i n hy)
    · have hm : x ∉ (j.beam i).tube j.G j.w :=
        fun a => hy ⟨hx, Beam.tube_mono (by price only [h.scene.sound.pos]) a⟩
      rw [(h.node hx).off, h.scene.packet_off hm,
        (accel_linear _).map_zero, zero_sub]
      · exact (h.pre.silent hx hy h.row.lead_lower.le).val
      · intro a ha
        have hb : a.tick ≤ (⟨N, true⟩ : Tick) := by
          rw [ha]
          exact ⟨Nat.sub_le .., le_top⟩
        exact (h.post.silent hx hy hb).val.trans (h.pre.silent hx hy hb).val.symm
  by_cases hr : x ∈ v.room i
  · exact room_eq hr

  have hc : ContinuousAt (pullTen j.base.phi (g - f) ∘ j.echo n) x := by
    have hi := h.scene.hall_echo_interior hg n
    rw [pullTen_sub]
    exact ((h.msg'.continuous _ hi).sub (h.msg.continuous _ hi)).comp (j.echo_reg n x).continuousAt
  have ho := (h.scene.wing hg hr ha).1
  have hw : x ∉ closure (j.spot i j.w) := fun k => hr (h.scene.spot_room k ha)
  have hv (y) (ho : y ∉ (j.beam i).tube j.G j.w) (hw : y ∉ closure (j.spot i j.w)) :
      rhs y = 0 := by
    unfold rhs
    rw [h.scene.packet_off ho, ice_off j (h.hole_off hw),
      (accel_linear _).map_zero, sub_self]
  rw [hv x ho hw]
  apply tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds
  have hb := h.scene.sound.beam_of (w := j.w) (by price only [h.scene.sound.pos]) i
  refine ((mem_closure_iff_frequently.mp (h.scene.room_dense hg)).and_eventually
      ((hb.tube_closed.isOpen_compl.eventually_mem ho).and
       (isClosed_closure.isOpen_compl.eventually_mem hw))).mono ?_
  rintro y ⟨hy, ho, hw⟩
  exact (room_eq hy).trans (hv y ho hw)

end Concert
end World

/-! ### Emissions -/

namespace World
open MeasureTheory

variable {u : Harp j}

def Tested (v : j.Venue) (u : Harp j) (i : j.Id) (y : Pt → ℝ) (A : Tip) : Prop :=
  ∀ b, |b - j.tv i| < v.T → ∀ z : X 3 → ℝ, COn ⊤ z (shell 3) →
    ∫ d, z d * profile v u i A (X.cons b d) ∂area 3 =
      Quartic.device (j.base.pull ((j.beam i).a.pos b)) (v.tip u i 1 ∘ X.cons b) (y ∘ X.cons b) z

omit [c.Ready] in
lemma profile_zero : profile v u i 0 = 0 := by
  funext x
  simp only [profile, Pi.zero_apply, intensity_zero, mul_zero]

def shine (v : j.Venue) (u : Harp j) (A : Horn j) : Signal j :=
  fun i n => profile v u i (A i n)

end World

lemma World.Sway.emits {w d : World j} {A : Horn j} {u : Harp j} {y : Signal j} {f g : TenF}
    (h : Sway v N w d A t)
    (hl : Leading v u w)
    (hb : ∀ i n, Hue v u i (A i n) ∧ (0 ≤ n → Tested v u i (y i n) (A i n)))
    (hf : Message v w t f) (hg : Message v d t g) :
    Emits v u y (shine v u A) (hole v w d t) f g := by
  have p : Concert v N w d A t f g u := ⟨h, hl, fun i n => (hb i n).1, hf, hg⟩
  exact {
    late := fun i n hn => ⟨by unfold shine; rw [h.shift.early i n hn, profile_zero], h.hole_early hn⟩
    profile := fun i n => (hb i n).1.smooth h.scene
    support := fun _ _ _ _ hn => World.support h.scene hn
    tested := fun i n _ hn => (hb i n).2 hn _
    hollow := fun _ _ => h.hollow
    local_eq := fun _ _ _ => p.identity
    off := fun _ => p.off }

namespace Track.Shift

variable {w d : ℋ (World j)} {A : ℋ (Horn j)} {y : ℋ (Signal j)}
variable (h : s.Shift N w d y A) (hf : s.Funded)
include h hf

omit [c.Ready] in
lemma hue (h1 : j.order = 1) (hr : BeatRow N t) (ho : s.Opening w) (i : j.Id) (n : ℋ ℤ) :
    Ev (Hue s.v s.u i (A i n) ∧ (0 ≤ n → Tested s.v s.u i (y i n) (A i n))) := by
  have e : Trace.OK _ _ (s.v.tip s.u i 1) :=
    (ho.tip i).good Pencil.lead (hf.beatOne h1).symm
  have su := e.support (j.w/2) (hf.width.2.trans (by price only [hf.sound.pos]))
  by_cases hn : Ev (0 ≤ n)
  · have q := h.burst i n hn
    obtain ⟨a, ha, hk⟩ := hr.side
    have ac : Trace.OK _ _ (A i n 1) := hk ▸ q.tip.good a ha
    evt [e.regular.cOn, su, ac.regular.cOn, q.gauge, q.flux] with hc su ac gauge flux
    have k : Hue s.v s.u i (A i n) := ⟨hc, ac, su, gauge⟩
    refine ⟨k, fun _ b ht z hz => ?_⟩
    refine Eq.trans ?_ (flux b ht z hz).symm
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_area 3] with d hd
    have hm : X.cons b d ∈ (s.v.hub i 0).unit := ⟨ht, by simpa [Label]⟩
    rw [k.exact_profile hf.toScene hm]
    rfl
  · evt [e.regular.cOn, su, h.shifted, Ev.not_iff.mpr hn] with hc su hs hn
    rw [hs.early i n (not_le.mp hn)]
    exact ⟨⟨hc, fun _ _ => contDiffAt_const, su,
      fun _ _ => Panel.Polar.zero.lorenz⟩, fun hg => False.elim (hn hg)⟩

lemma size (hr : BeatRow N t) (hd : s.Shell d ⟨N, true⟩) :
    Ev (∀ i n, 0 ≤ n → JumpSize s.v w d t i n) := by
  refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => Ev.imp_iff.mpr fun hn => ?_
  have q := h.jump d (Ev.all (fun _ _ => rfl)) hd i n hn
  unfold JumpSize
  refine Ev.forall_finite.mpr fun l => ?_
  have hz := q.sing l
  simp_rw [hr.extract] at hz
  exact halfSize_of (h := s.v.hub i s.b) hz (hf.hub i)

lemma sway (hr : BeatRow N t) (hw : s.Shell w ⟨N, true⟩) (hd : s.Shell d ⟨N, true⟩) :
    Ev (Sway s.v N w d A t) := by
  evt [hw.chart, hd.chart, h.shifted, h.size hf hr hd] with hw hd hs size
  rw [hf.active] at hw hd
  exact ⟨hr, hw, hd, hs, size⟩

lemma emission (h1 : j.order = 1) (hr : BeatRow N t)
    (hw : s.Shell w ⟨N, true⟩) (ho : s.Opening w) (hd : s.Shell d ⟨N, true⟩)
    {f g : ℋ TenF} (ha : Ev (Message s.v w t f)) (hb : Ev (Message s.v d t g)) :
    Ev (Emits s.v s.u y (shine s.v s.u A) (hole s.v w d t) f g) := by
  have hc : Ev (∀ i n,
      Hue s.v s.u i (A i n) ∧ (0 ≤ n → Tested s.v s.u i (y i n) (A i n))) :=
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr (h.hue hf h1 hr ho i)
  evt [h.sway hf hr hw hd, hf.leading h1 ho, hc, ha, hb] with hs hl hc ha hb
  exact hs.emits hl hc ha hb

end Track.Shift

/-! ### Reading on an incoming ray

We integrate the phase difference on each of two incoming segments,
using lateness and the jump trace to identify endpoint terms.
-/

open MeasureTheory

local notation "ax" => (Beam.a (j.beam i))
local notation "entry" => (v.cutTime i Branch.incoming)
local notation "ray" => (Axis.fire ax j.G x)
local notation "atPort" => (Port.onAxis ax x)
local notation "ρ" a : max => (rad (v.loc i (ray a)))

structure Glide (v : j.Venue) (i : j.Id) (x : Pt) : Prop where
  scene : Scene v
  label : x ∈ Labels (j.beam i).o (2*j.w)

namespace Glide
variable (h : Glide v i x) {a : ℝ}
include h

omit [c.Ready] in
lemma wide : x ∈ Labels (j.beam i).o (4*j.w) := labels_mono h.scene.gain h.label

lemma cut : entry < x 0 := by
  simpa [Branch.sgn] using h.scene.cut_sign (B := .incoming) h.wide

omit [c.Ready] in
lemma beam : (j.beam i).Good j.G j.arena (2*j.w) :=
  h.scene.sound.beam_of h.scene.two.2 i

lemma hi (ha : a ≤ x 0) : a ≤ (j.beam i).hi :=
  ha.trans (h.scene.sound.lt_hi (h.scene.label_near h.wide)).le

lemma arena (ha : a ≤ x 0) : ray a ∈ j.arena := by
  have l := (h.scene.sound.heart i).axis_short (h.scene.label_near h.wide)
  exact h.beam.stay _ h.label _ (h.hi le_rfl)
    (by rw [l.fire_self h.label.1]; exact h.beam.vertex _ (labels_time h.label)) _ ha

lemma tube (ha : a ≤ x 0) : ray a ∈ (j.beam i).tube j.G (2*j.w) :=
  Beam.fire_mem h.label (h.hi ha)

lemma outer (ha : a ≤ entry) : ray a ∈ v.band i (2*j.w) :=
  h.scene.fire_in h.scene.two.2 h.label ha

lemma corner (ha : a ∈ Ico entry (x 0)) :
    ray a ∈ v.beamlet i (2*j.w) ∧
    (v.hub i 0).label .incoming (v.loc i (ray a)) = x := by
  obtain ⟨hp, hl⟩ := h.scene.return_room (h.scene.cut_room h.wide .incoming)
    .incoming (h.scene.cut_label h.wide _ 0)
    (by rw [h.scene.cut_time, uIcc_of_ge h.cut.le]; exact ⟨ha.1, ha.2.le⟩) ha.2.ne
  exact ⟨⟨hp, h.tube ha.2.le⟩, hl⟩

lemma radius (ha : a ∈ Ico entry (x 0)) :
    ρ a ∈ Icc ((x 0 - a)/2) (2 * (x 0 - a)) := by
  have ht := h.scene.sound.core_time
    (h.scene.hall_core (room_hall (h.corner ha).1.1))
  rw [Axis.fire_time] at ht
  rw [loc_eq, ← abs_of_pos (sub_pos.mpr ha.2), abs_sub_comm]
  exact (h.scene.sound.heart i).radius_fire h.label.1 (h.scene.label_near h.wide) ht

lemma conic (ha : a ≤ x 0) : Conic.Good ax j.base.ice j.base.pull x a :=
  h.scene.ray_good h.wide (h.hi ha) (h.arena ha)

lemma fire (ha : a ≤ x 0) : ContinuousAt ray a :=
  ((h.beam.clear _ h.label _ (h.hi ha)).fire_reg (h.conic ha).launch).continuousAt.comp
    (f := fun t => (x, t)) (continuousAt_const.prodMk continuousAt_id)

lemma positive (ha : a ≤ x 0) : 0 < (atPort).l j.G a 0 := by
  rw [port_l _ _ h.label.1, Pi.neg_apply]
  exact neg_pos.mpr (h.conic ha).vel_neg

lemma vector (ha : a ≤ x 0) : ContinuousAt ((atPort).l j.G) a := by
  rw [funext (port_l _ _ h.label.1)]
  exact (h.conic ha).vel_reg.continuousAt.neg.comp
    (f := fun t => (x, t)) (continuousAt_const.prodMk continuousAt_id)

lemma optic_raw {f : ScalF} {g : TenF} (ha : a < x 0) (hc : CAt 1 f (ray a))
    (he : eOp j i f (ray a) = Panel.Sight.drive j i (ray a) (g (ray a))) :
    HasDerivAt (f ∘ ray) (Kernel.rate j.G g atPort a) a :=
  h.scene.ray_phase h.wide (h.hi ha.le) (h.arena ha.le) ha.ne hc he

end Glide

lemma HalfSize.bound {h : Hub} {f : W} (hf : HalfSize h f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ h.punct, ‖f y‖ ≤ C * rad y ^ rootInv := by
  obtain ⟨B, -, hb⟩ := Gauge.Dom.uniform (G := ordinary)
    (x := f) (p := fun y => y ∈ h.punct) (a := fun y => rad y ^ rootInv)
    (fun i hi => (hf i hi).val)
  apply Ev.const_iff.mp
  evt [hb] with hb
  exact ⟨B, hb.1, fun y hy =>
    (hb.2 y hy).trans_eq (by rw [abs_of_pos (Real.rpow_pos_of_pos hy.2 _)])⟩

local notation "II" f : max a : max b : max => (IntervalIntegrable f volume a b)

lemma Glide.rate_integrable (h : Glide v i x) {a b : ℝ} (ha : a ≤ b) (hb : b ≤ x 0) {g : TenF}
    (hg : ∀ k, II (fun t => g (ray t) k) a b) :
    II (Kernel.rate j.G g atPort) a b := by
  have hc (t) (ht : t ∈ uIcc a b) : t ≤ x 0 := by
    rw [uIcc_of_le ha] at ht
    exact ht.2.trans hb
  have hi (k) : ContinuousOn (fun t => (atPort).l j.G t k) (uIcc a b) :=
    continuousOn_pi.mp (fun _ ht => (h.vector (hc _ ht)).continuousWithinAt) k
  have hinv : ContinuousOn (fun t => (2*(atPort).l j.G t 0)⁻¹) (uIcc a b) :=
    (continuousOn_const.mul (hi 0)).inv₀ (fun _ ht =>
      mul_ne_zero (by norm_num) (h.positive (hc _ ht)).ne')
  have hsum {f : Fin 4 → ℝ → ℝ} (hf : ∀ k, II (f k) a b) : II (fun t => ∑ k, f k t) a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun k _ => hf k)
  unfold Kernel.rate
  simp only [port_hit _ _ h.label.1, Mat.bil, div_eq_mul_inv]
  exact (hsum (fun k => hsum (fun l =>
    ((hg s(k, l)).mul_continuousOn (hi k)).mul_continuousOn (hi l)))).neg.mul_continuousOn hinv

namespace Glide

lemma half_integrable (h : Glide v i x) (f : ℝ → ℝ) (hc : ContinuousOn f (Ico entry (x 0)))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Ico entry (x 0), ‖f t‖ ≤ C * ρ t ^ rootInv) :
    II f entry (x 0) := by
  have he : II (fun t => (x 0 - t) ^ rootInv) entry (x 0) := by
    simpa using
      (intervalIntegral.intervalIntegrable_rpow' (a := x 0 - entry) (b := x 0 - x 0)
        (show -1 < rootInv by norm_num)).comp_sub_left (x 0)
  have hg : II (fun t => C * ((x 0 - t) ^ rootInv / 2 ^ rootInv)) entry (x 0) :=
    (he.div_const _).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le h.cut.le] at hg ⊢
  refine Integrable.mono' hg (hc.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  dsimp
  rw [← Real.div_rpow (sub_nonneg.mpr ht.2.le) (by norm_num)]
  exact (hb _ ht).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (div_pos (sub_pos.mpr ht.2) (by norm_num)) (h.radius ht).1 (by norm_num)) hC)

lemma half_trace (h : Glide v i x) {f : ℝ → ℝ} {y C : ℝ}
    (hb : ∀ t ∈ Ico entry (x 0), |f t - y| ≤ C * Real.sqrt (ρ t)) :
    Tendsto f (𝓝[<] (x 0)) (𝓝 y) := by
  have key : Tendsto (fun t => ρ t) (𝓝[<] (x 0)) (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ => 2 * (x 0 - t)) (𝓝[<] (x 0)) (𝓝 0) := by
      have hi : Tendsto id (𝓝[<] (x 0)) (𝓝 (x 0)) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (((tendsto_const_nhds (x := x 0)).sub hi).const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall (fun _ => rad_nonneg _))
      (Eventually.mono (Ico_mem_nhdsLT h.cut) fun _ ht => (h.radius ht).2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero_norm' (by
    filter_upwards [Ico_mem_nhdsLT h.cut] with t ht
    simpa using hb t ht) (by simpa using key.sqrt.const_mul C)

lemma phase_cp (h : Glide v i x) {a : ℝ} (ha : a ∈ Ico entry (x 0))
    (w : World j) (n : ℤ) (ht : t ≠ 0) :
    Panel.φ (w.cp v i n) t (ray a) = ρ a *
      (coef t ((w.coil i n).chi .outer .incoming) (v.loc i (ray a))).re := by
  change (coef t (w.inside v i n).φ (ray a)).re = _
  have hr := (h.corner ha).1.1
  have hg := h.scene.hub (b := 0) ⟨le_rfl, by price only [h.scene.sound.pos]⟩ i
  have hc : (v.hub i 0).label .incoming (v.loc i (ray a)) ∈ (v.hub i 0).cap (1/4) := by
    apply h.scene.sound.iris_cap h.scene.ground
    rw [(h.corner ha).2]; exact h.wide
  rw [inside_phase, ite_eq_right ht, zero_add,
    (hg.mix_ray (loc_punct hr 0) hc (w.coil i n) t).eq_of_nhds]
  simp

end Glide

namespace World

/-- Incoming phase jump after the repair, with the explicit trace removed. -/
def remainder (v : j.Venue) (w u : World j) (t : Tone) (y : Signal j) (i : j.Id) (n : ℤ) : W :=
  fun p =>
    coef t ((u.coil i n).chi .outer .incoming) p - coef t ((w.coil i n).chi .outer .incoming) p -
      (rad p)⁻¹ * y i n ((v.hub i 0).label .incoming p)

variable {w d u : World j} {y : Signal j} {A : Horn j} {n : ℤ}

lemma trace_limit (h : Glide v i x) (ht : t ≠ 0)
    (hs : HalfSize (v.hub i 0) (remainder v w u t y i n)) :
    Tendsto ((Panel.φ (u.cp v i n) t - Panel.φ (w.cp v i n) t) ∘ ray)
      (𝓝[<] (x 0)) (𝓝 (y i n x)) := by
  obtain ⟨C, -, hb⟩ := hs.bound
  apply h.half_trace (C := C)
  intro a ha
  let p := v.loc i (ray a)
  have hr := (h.corner ha).1.1
  have hp : 0 < rad p := hr.2
  have e := (Complex.abs_re_le_norm _).trans (hb _ (loc_punct hr 0))
  rw [remainder, (h.corner ha).2, Complex.sub_re, Complex.sub_re] at e
  rw [Function.comp_apply, Pi.sub_apply, h.phase_cp ha _ _ ht, h.phase_cp ha _ _ ht]
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at e
  rw [← mul_sub, ← mul_inv_cancel_left₀ hp.ne' (y i n x), ← mul_sub, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left e hp.le).trans_eq ?_
  rw [mul_left_comm, Real.sqrt_eq_rpow, show (1 : ℝ)/2 = 1 + rootInv by norm_num,
    Real.rpow_add hp, Real.rpow_one]

/-- States across a repair, with trace bounds on active echoes. -/
structure Cadence (v : j.Venue) (N : ℕ) (w d u : World j) (A : Horn j) (t : Tone)
    (r : Run c ℝ) (y : Signal j) : Prop extends Sway v N w d A t where
  final : Chart v true u ⟨N, true⟩
  start_eik : Eik v w t
  end_eik : Eik v u t
  repair : Repair v d u t r
  small (i : j.Id) (n : ℤ) (_ : 0 ≤ n) :
    HalfSize (v.hub i 0) (remainder v w u t y i n)
  late (i : j.Id) (n : ℤ) (_ : n < 0) : y i n = 0

namespace Cadence
variable {r : Run c ℝ}
variable (h : Cadence v N w d u A t r y) (p : Glide v i x) {a : ℝ}
include h

local notation "inc" => (j.base.linPull r ∘ j.echo n)
local notation "driver" => (inc + hole v w d t i n)
local notation "R" => (Kernel.rate j.G driver atPort)
local notation "F" => ((Panel.φ (u.ep n) t - Panel.φ (w.ep n) t) ∘ ray)
local notation "K" => ((Panel.φ (u.cp v i n) t - Panel.φ (w.cp v i n) t) ∘ ray)

omit [c.Ready] in
lemma nz : t.tick ≠ 0 := fun he =>
  Bool.false_ne_true (congrArg Tick.δ (he.symm.trans h.row.tick))

omit [c.Ready] in
lemma δ : (true && t.δ) = true := congrArg Tick.δ h.row.tick

omit [c.Ready] in
lemma ext_metric (hx : x ∈ j.arena) :
    (u.ep n).g t x - (w.ep n).g t x = inc x := by
  rw [h.metric]
  exact h.repair.metric ((j.echo_arena h.scene.ground.deck n).mpr hx)

lemma outer_g (hx : x ∈ v.exterior) :
    (u.ep n).g t x - (w.ep n).g t x = driver x := by
  rw [Pi.add_apply, (h.hole_ext hx).eq_of_nhds, Pi.zero_apply, add_zero]
  exact h.ext_metric hx.1

lemma inner_g (hx : x ∈ v.room i) :
    (u.cp v i n).g t x - (w.cp v i n).g t x = driver x := by
  rw [cp_g, cp_g, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    hole_room hx, h.repair.sing i n hx,
    ← h.ext_metric (h.scene.hall_arena (room_hall hx))]
  abel

include p

lemma through {P Q : Panel} (ha : a < x 0)
    (hp : Sight P i (ray a) t.tick) (hq : Sight Q i (ray a) t.tick)
    (ep : P.eik t (ray a) = 0) (eq : Q.eik t (ray a) = 0)
    (hl : ∀ b : Tone, b.tick < (⟨N, true⟩ : Tick) → P.g b = Q.g b ∧ P.φ b = Q.φ b)
    (hn : P.g t (ray a) - Q.g t (ray a) = driver (ray a)) :
    HasDerivAt ((P.φ t - Q.φ t) ∘ ray) (R a) a := by
  apply p.optic_raw ha ((hp.φ t le_rfl).sub (hq.φ t le_rfl) |>.of_le (by simp))
  have e := hp.optic_weak hq.toSmooth h.nz h.row.mean
    (fun i hi _ => .eq (hl _ (h.row.tick ▸ hi)).1)
    (fun i hi _ => .eq (hl _ (h.row.tick ▸ hi)).2)
  rw [ep, eq, hn, sub_self] at e
  simpa [sub_eq_zero] using! e.symm

lemma outer (ha : a ≤ entry) : HasDerivAt F (R a) a := by
  have hx := p.outer ha
  apply h.through p (ha.trans_lt p.cut)
    (h.final.toShape.sight h.scene n hx _) (h.pre.toShape.sight h.scene n hx _)
    ((h.final.toShape.eik_band h.scene).mp h.end_eik _ _ _ hx)
    ((h.pre.toShape.eik_band h.scene).mp h.start_eik _ _ _ hx) _ (h.outer_g hx.1)
  intro b hb
  rw [(h.shift.ext n).g _ hb, (h.shift.ext n).φ _ hb, ep_g, ep_g, ep_φ, ep_φ,
    h.repair.touch _ (h.row.tick.symm ▸ hb.ne)]
  exact ⟨rfl, rfl⟩

lemma inner (ha : a ∈ Ico entry (x 0)) : HasDerivAt K (R a) a := by
  have hx := (p.corner ha).1
  have hy := beamlet_mono h.scene.gain hx
  apply h.through p ha.2
    (by rw [h.row.tick]; exact h.final.view hx)
    (by rw [h.row.tick]; exact h.pre.view hx)
    (h.final.eye i n t h.row.tick.le hy)
    (h.pre.eye i n t h.row.tick.le hy) _ (h.inner_g hx.1)
  intro b hb
  rw [(h.shift.node i n).g _ hb, (h.shift.node i n).φ _ hb]
  obtain ⟨hg, -, he, -⟩ := cp_same_tick (v := v) (i := i) (n := n) (t := b)
    (h.repair.touch _ (h.row.tick.symm ▸ hb.ne))
  exact ⟨hg.symm, he.symm⟩

lemma trace : Tendsto K (𝓝[<] (x 0)) (𝓝 (y i n x)) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [(h.final.toShape.cp_early h.δ hn).2.1, (h.pre.toShape.cp_early h.δ hn).2.1, sub_self, h.late i n hn]
    exact tendsto_const_nhds
  exact trace_limit p (mt Tone.tick_eq_zero.mpr h.nz) (h.small i n hn)

lemma inc_cont : ContinuousOn (inc ∘ ray) (Iic (x 0)) := by
  have ce (s : World j) (hs : Shape v true s) :
      ContinuousOn ((s.ep n).g t ∘ ray) (Iic (x 0)) := by
    intro a ha
    have hm := (hs.neat.smetric t.tick _ ((j.echo_arena h.scene.ground.deck n).mpr
      (p.arena ha))).continuousAt
    exact (hm.comp (f := j.echo n ∘ ray)
      ((j.echo_reg n _).continuousAt.comp (f := ray) (p.fire ha))).continuousWithinAt
  exact ((ce _ h.final.toShape).sub (ce _ h.pre.toShape)).congr (fun _ ha =>
    (h.ext_metric (p.arena ha)).symm)

lemma early_int (ha : a ≤ entry) : II R a entry := by
  apply p.rate_integrable ha p.cut.le
  intro k
  apply ContinuousOn.intervalIntegrable_of_Icc ha
  refine continuousOn_pi.mp (show ContinuousOn (driver ∘ ray) _ from ?_) k
  refine ((h.inc_cont (n := n) p).mono (fun _ hb => hb.2.trans p.cut.le)).congr (fun s hs => ?_)
  simp only [Function.comp_apply, Pi.add_apply,
    (h.hole_ext (p.outer hs.2).1).eq_of_nhds, Pi.zero_apply, add_zero]

lemma hole_int (k) : II (fun a => hole v w d t i n (ray a) k) entry (x 0) := by
  by_cases hn : n < 0
  · rw [h.hole_early hn]
    exact intervalIntegrable_const
  obtain ⟨C, hC, hb⟩ := (h.size i n (not_lt.mp hn) k).bound
  refine p.half_integrable _ ?_ (zero_le_one.trans hC) ?_
  · refine continuousOn_pi.mp (show ContinuousOn (hole v w d t i n ∘ ray) _ from ?_) k
    intro a ha
    have hr := (p.corner ha).1.1
    exact ((h.hole_room_reg hr).continuousAt.comp (p.fire ha.2.le)).continuousWithinAt
  · intro a ha
    have hr := (p.corner ha).1.1
    rw [Real.norm_eq_abs, hole_room hr]
    exact (Complex.abs_re_le_norm _).trans (hb _ (loc_punct hr 0))

lemma late_int : II R entry (x 0) := by
  apply p.rate_integrable p.cut.le le_rfl
  intro k
  exact ((continuousOn_pi.mp (h.inc_cont (n := n) p) k).mono (fun _ h => h.2)
    |>.intervalIntegrable_of_Icc p.cut.le).add (h.hole_int (n := n) p k)

lemma blank (ha : a ≤ entry) (hz : a ≤ -(n * j.root.L : ℝ)) : F a = 0 ∧ R a = 0 := by
  have hx := (p.outer ha).1
  have ht : j.echo n (ray a) 0 ≤ 0 := by rw [j.echo_time, Axis.fire_time]; linarith only [hz]
  have quiet (s : World j) (hs : Shape v true s) : (s.ep n).φ t (ray a) = 0 := by
    have e := hs.rhythm.phase t.tick
    simp only [Scroll.Repeat, Tone.tick_δ, h.δ, ↓reduceIte] at e
    exact e _ (p.scene.echo_ext.mpr hx) ht
  constructor
  · rw [Function.comp_apply, Pi.sub_apply, quiet u h.final.toShape, quiet w h.pre.toShape, sub_self]
  · have e : driver (ray a) = 0 := (h.outer_g hx).symm.trans <| sub_eq_zero.mpr
      ((h.final.toShape.ext_early h.δ ht).1.trans (h.pre.toShape.ext_early h.δ ht).1.symm)
    rw [Kernel.rate, port_hit _ _ p.label.1, tensor, e]
    simp [Mat.bil, unpack]

lemma split_read :
    Kernel.reading j.G driver atPort = F entry + (y i n x - K entry) := by
  let a := min entry (-(n * j.root.L : ℝ))
  have ha : a ≤ entry := min_le_left _ _
  have he : ∫ b in a..entry, R b = F entry - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ ht => h.outer p (show _ ∈ Icc a entry from uIcc_of_le ha ▸ ht).2)
      (h.early_int p ha)
  have hi : ∫ b in entry..x 0, R b = y i n x - K entry :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto p.cut
      (fun _ ht => h.inner p ⟨ht.1.le, ht.2⟩) (h.late_int p)
      ((h.inner p ⟨le_rfl, p.cut⟩).continuousAt.mono_left nhdsWithin_le_nhds) (h.trace p)
  have h0 (b) (hb : b ≤ a) := h.blank p (hb.trans ha) (hb.trans (min_le_right _ _))
  rw [(h0 a le_rfl).1, sub_zero] at he
  rw [← he, ← hi, intervalIntegral.integral_add_adjacent_intervals (h.early_int p ha) (h.late_int p),
    intervalIntegral.integral_of_le (ha.trans p.cut.le)]
  change ∫ b in Iic (x 0), R b = _
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Ioc_subset_Iic_self ?_
  rintro b ⟨hb, hn⟩
  exact (h0 b (le_of_not_gt fun e => hn ⟨e, hb⟩)).2

lemma gap_read :
    Kernel.reading j.G driver atPort =
      u.gap v t .incoming i n x - w.gap v t .incoming i n x + y i n x := by
  rw [h.split_read p]
  simp only [gap, epΦ, cpΦ, cutPt, Function.comp_apply, Pi.sub_apply]
  abel

omit p in
lemma tuned {b : Signal j}
    (hb : Tag.Along (w.gap v t .incoming) b) (ht : Tuned b y (hole v w d t) r) :
    Tag.Along (u.gap v t .incoming) 0 := by
  intro i n x hx
  have e := ht i n x hx
  rw [h.gap_read ⟨h.scene, hx⟩, hb i n hx] at e
  change _ = 0
  linarith only [e]

end Cadence
end World

lemma Track.Shift.cadence (hf : s.Funded) (hr : BeatRow N t)
    {w d u : ℋ (World j)} {y : ℋ (Signal j)} {A : ℋ (Horn j)} (h : s.Shift N w d y A)
    (hw : s.Shell w ⟨N, true⟩) (hd : s.Shell d ⟨N, true⟩) (hy : Fine s.K y)
    (he : Ev (Eik s.v w t))
    {r : ℋ (Run c ℝ)} (hu : s.Shell u ⟨N, true⟩) (hp : Ev (Repair s.v d u t r))
    (he' : Ev (Eik s.v u t)) :
    Ev (Cadence s.v N w d u A t r y) := by
  have ht : Ev (Touch ⟨N, true⟩ d u) := hp.mono (fun k => hr.tick ▸ k.touch)
  have hc : Ev (∀ i n, 0 ≤ n → HalfSize (s.v.hub i 0) (remainder s.v w u t y i n)) := by
    refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => Ev.imp_iff.mpr fun hn => ?_
    have hm := (h.jump u ht hu i n hn).chi .incoming
    simp_rw [hr.extract] at hm
    exact halfSize_of (h := s.v.hub i s.b) hm (hf.hub i)
  evt [h.sway hf hr hw hd, hu.chart, he, he', hp, hc, hy.late]
    with hs chart e e' repair half late
  rw [hf.active] at chart
  exact ⟨hs, chart, e, e', repair, half, late⟩

end

-- end internal

public section

variable {w d : ℋ (World j)}

namespace Track
namespace Funded

variable (hf : s.Funded) (h1 : j.order = 1)
include hf h1

/-- Emissions and the pin gap law.

Compare the pre-shift trial w (incoming discrepancy b) and
post-shift state d at positive even tick z.
The lower side-beat gives the change in mean at z, modulo a
linearization charge at the hollow (change of node singular
field). Thus we have exactly the emission test occasioned by the
two macro forces. When we further restore the second state
and solve the phase equation, the incoming gap is actually zero,
provided the controller has tuned the input y.
-/
theorem pin_bridge {N : ℕ} (hp : Even N) (hn : 4 ≤ N)
    (ht : t.tick = ⟨N, true⟩) (hk : t.k = 0)
    (hw : s.Shell w ⟨N, true⟩) (ho : s.Opening w)
    (hd : s.Shell d ⟨N, true⟩)
    {b y : ℋ (Signal j)} (hy : Fine s.K y)
    {A : ℋ (Horn j)} (hs : s.Shift N w d y A)
    {f f' : ℋ TenF} (ha : Ev (Message s.v w t f)) (ha' : Ev (Message s.v d t f'))
    (he : Ev (Eik s.v w t))
    (hb : Ev (Tag.Along (w.gap s.v t .incoming) b)) :
    ∃ (Z : ℋ (Signal j)) (h : ℋ (j.Id → ℤ → TenF)),
      Ev (Emits s.v s.u y Z h f f') ∧
      ∀ (r : ℋ (Run c ℝ)),
        Ev (Tuned b y h r) →
        ∀ u : ℋ (World j), s.Shell u ⟨N, true⟩ → Ev (Repair s.v d u t r) →
        Ev (Eik s.v u t) →
          Ev (Tag.Along (u.gap s.v t .incoming) 0) := /-impl-/ by
  have hr : BeatRow N t := ⟨hp, hn, ht, hk⟩
  refine ⟨_, _, hs.emission hf h1 hr hw ho hd ha ha', ?_⟩
  intro r tune u hu repair eik
  evt [hs.cadence hf hr hw hd hy he hu repair eik, hb, tune] with hc hb tune
  exact hc.tuned hb tune

end Funded
end Track

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
