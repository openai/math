module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Width
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo.Film
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# Lighting at poses

This module is for matching optical waves. We will read angular
divided differences (`tape`) at poses. On the poses of interest, from
the spool and canvas lighting we have suitable frame geometry and aperture
(`lamp_of_day`). With large-angular bounds (`Broad`), we can infer
price for the wave at the query cones from price for `tape`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen Credit

variable [Request] [Design] [Forecast] [Zoom]

open Ribbon

variable {e : Venue} (w : e.Wings)

abbrev reach [Press] := (e.snap w.1 0).scale

abbrev hand (p : Pos) : K := Pass.slot e w p.1 p.2.1 p.2.2

abbrev frame (p : Pos) : KnotFrame :=
  Pass.knot e w p.1 p.2.1 p.2.2

abbrev lamp [Press] (p : Pos) : Set K4 :=
  (e.snap w.1 p.1).lamp (e.y.key w.1) zone (actual (e.wing w) p) (frame w p)

/-- A lighting check at one pose. -/
structure Lamp (p : Pos) : Prop where
  place : (e.wing w p.1).Places w.2 (hand w p) (actual (e.wing w) p) p.2.1 p.2.2
  band : p.2.1 ∈ (e.gear w.1).band (1 / 10) (9 / 10)
  glow : (e.stave w.1 p.1).glow w.2 p.2.1 p.2.2.1 = 1
  valid : (frame w p).Valid (e.gear w.1).b
  center : ExactPrice 0 ((frame w p).send 0)
  open_center :
    ∀ z ∈ disc (Tone.room e.y e.j) (actual (e.wing w) p, (frame w p).send 0),
      (e.glass w.1 p.1).χH z = 1

theorem reach_price [Press] (he : e.OK) :
    ExactPrice (e.y.pen w.1 160000 - e.y.pen w.1 400000) (reach w) :=
  have l := (he.active w).leaflet
  (l.knob _ _).div (l.knob _ _)

theorem small_charge : (e.gear w.1).b ≤ e.y.pen w.1 0 := by
  change e.y.charge ≤ _
  yearprice []

theorem aim_lt (i j : ℕ) : e.y.aim e.j i < e.y.pen w.1 j :=
  e.y.page_lt (lt_of_eq_of_lt
    (congrArg Year.aimPage (Parcel.mem_active.mp w.1.property).2.symm)
    (Year.aim_lt_pen _)) i j

namespace Lamp

variable {w} {p : Pos}

theorem face (h : Lamp w p)
    (hc : SlotAperture.ShadeLE 0.2 ((e.wing w p.1).canvas p.2.2)) :
    (e.stave w.1 p.1).Face w.2 p.2.1 p.2.2 :=
  ⟨Stave.open_of_glow (h.glow.trans_ne one_ne_zero), hc⟩

theorem test (h : Lamp w p) : (frame w p).Test (e.gear w.1).b :=
  h.valid.legible.toTest

variable {ξ : KnotFrame.Y}

theorem send_near (h : Lamp w p) (hs : Price (e.y.pen w.1 700000) ξ) :
    (frame w p).send ξ ∈ disc (Tone.room e.y e.j) ((frame w p).send 0) := by
  have hξ := hs.mono (show -0 ≤ _ by yearprice [])
  have hp := h.valid.lip le_rfl hξ Price.zero _ (by simpa only [sub_zero] using hs)
  apply hp.high
  change _ < _ - KnotFrame.fee e.y.charge
  unfold KnotFrame.fee
  exact lt_of_lt_of_le (aim_lt w 300000 0) (by yearprice [])

theorem send_price (h : Lamp w p) (hs : Price (e.y.pen w.1 700000) ξ) :
    ExactPrice 0 ((frame w p).send ξ) := by
  have t := h.center.add (High.mono (h.send_near hs) (by yearprice []))
  rwa [add_sub_cancel] at t

theorem open_send (h : Lamp w p) (hs : Price (e.y.pen w.1 700000) ξ) :
    ∀ z ∈ disc (Tone.room e.y e.j) (actual (e.wing w) p, (frame w p).send ξ),
      (e.glass w.1 p.1).χH z = 1 := by
  rw [disc_eq (x := (actual (e.wing w) p, (frame w p).send 0))]
  · exact h.open_center
  exact High.pair (mem_disc_self ..) (h.send_near hs)

theorem send_mem [Press] (h : Lamp w p) (hs : Price (e.y.pen w.1 700000) ξ) :
    (frame w p).send ξ ∈ lamp w p := by
  refine ⟨h.send_price hs, ⟨_, fun z h' => h.open_send hs z h'⟩, ?_⟩
  rw [h.valid.amp_send]
  exact h.valid.rho_low.mono ((small_charge w).trans ((e.y.key _).mono (by decide)))

end Lamp

open Stave SlotAperture

section
omit [Request] [Design] [Forecast]

theorem wider_band {r : Gear} (h : r.Valid) {l l' u u' : K} (hl : l' ≤ l) (hu : u ≤ u') :
    r.band l u ⊆ r.band l' u' := by
  unfold Gear.band
  split
  · rintro z ⟨k, hk, left, right⟩
    exact ⟨k, hk, (mul_le_mul_of_nonneg_right hl h.port_pos.le).trans left,
      right.trans (mul_le_mul_of_nonneg_right hu h.port_pos.le)⟩
  exact le_rfl

theorem fine_offset {r n} {s : Stave K} (h : s.Legal r n)
    {z} (hz : z ∈ r.band 0.45 0.55) : |s.offset z| ≤ 0.10 := by
  rw [Stave.offset, h.tiled, h.port]
  split
  · next ht =>
    rw [Gear.band, ite_eq_left ht] at hz
    obtain ⟨k, hk, h₁, h₂⟩ := hz
    have hp := h.valid.port_pos
    have v : |z - r.port / 2 - k| ≤ 0.10 * r.port :=
      abs_le.mpr ⟨by linarith only [h₁, hp], by linarith only [h₂, hp]⟩
    have hv := lt_of_le_of_lt v (show _ < 1 / 2 by linarith only [h.valid.port_le])
    rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp, cfrac_eq' hv (by rwa [sub_sub_cancel])]
  norm_num

end

theorem setup [KnotFrame.Theory] (he : e.OK) {p : Pos}
    (hb : p.2.1 ∈ (e.gear w.1).band 0.45 0.55)
    (hs : 0.92 ≤ (e.wing w p.1).shine p.2.2.1)
    (hc : 0.06 ≤ (e.wing w p.1).canvas p.2.2)
    (ht : (frame w p).Test (e.gear w.1).b)
    (h0 : ExactPrice 0 ((frame w p).send 0))
    (hd : ∀ z ∈ disc (Tone.room e.y e.j) (actual (e.wing w) p, (frame w p).send 0),
      (e.glass w.1 p.1).χH z = 1) :
    Lamp w p := by
  have ha := he.active w
  have hl := ha.legal p.1
  have lit : (e.wing w p.1).Lit p.2.2 :=
    bright_one.mono ((hl.wing w.2).aperture.light (lt_of_lt_of_le (by norm_num) hc)).ge
  refine ⟨⟨lit, ?_, rfl⟩, wider_band ha.valid (by norm_num) (by norm_num) hb,
    glow_eq_one (le_trans (by norm_num) hs) (fine_offset hl hb), ?_, h0, hd⟩
  · simp only [Wing.leaf, hand, Pass.slot, Wing.sign]; split <;> ring
  exact (KnotFrame.Theory.ready ha.quality w.2 (Pi.single 0 1)).valid
    (q := (p.2.1, fun _ => p.1, p.2.2))
    ⟨⟨wider_band ha.valid (by norm_num) (by norm_num) hb, lit⟩, ht⟩

/-! ## Angular divided differences

Fix a wing. At any pose we read off the angular divided differences
of a Hamiltonian wave; dependence on the tone shifts is retained.
This is on the cone, in the nominal frame.
-/

open Cameo

/-- A Hamiltonian depending on spectator and dial settings (tone, tile). -/
abbrev Ripple := K → Dials → Clock (Fin 1) → OH

/-- Reading a wave at a pose leaves only the momentum argument. -/
abbrev wick (Y : Ripple) (θ : Dials) (p : Pos) (m : K4) : KC :=
  Y p.1 θ (fun _ => hand w p) (actual (e.wing w) p, m)

/-- Read at given frame angles. -/
abbrev shoot (Y : Ripple) (ξ : KnotFrame.Y) (θ : Dials) (p : Pos) : KC :=
  wick w Y θ p ((frame w p).send ξ)

section
variable [Press]

/-- One entry of the wave's film (angular divided differences). -/
def tape (Y : Ripple) (d : Framelet) (θ : Dials) (p : Pos) : KC :=
  film e.y (reach w) (frame w p) (wick w Y θ p) d

/-- Large-aperture bounds. -/
abbrev Broad (Y : Ripple) (θ : Dials) (p : Pos) (s : ℝ) :=
  Capsule.Wide (reach w) (frame w p) (lamp w p) s (wick w Y θ p)

abbrev sampleAng (d : Framelet) (i : Fin (d.k + 1)) : KnotFrame.Y :=
  reach w • d.sample (grain e.y) i

theorem sampleAng_tiny (he : e.OK) (d i) :
    Price (e.y.pen w.1 700000) (sampleAng w d i) :=
  knot_tiny (reach_price w he).price d i

theorem tape_eq (Y d θ p) :
    tape w Y d θ p =
      ∑ i, d.scale (grain e.y) i • shoot w Y (sampleAng w d i) θ p :=
  film_eq ..

theorem tape_zero (d θ p) : tape w 0 d θ p = 0 :=
  film_zero ..

theorem tape_add (Y Y' d θ p) :
    tape w (Y + Y') d θ p = tape w Y d θ p + tape w Y' d θ p :=
  film_add _ _ _ (wick w Y θ p) (wick w Y' θ p) _

theorem tape_sub (Y Y' d θ p) :
    tape w (Y - Y') d θ p = tape w Y d θ p - tape w Y' d θ p :=
  film_sub _ _ _ (wick w Y θ p) (wick w Y' θ p) _

theorem tape_smul (u : KC) (Y d θ p) :
    tape w (u • Y) d θ p = u * tape w Y d θ p :=
  film_mul _ _ _ u (wick w Y θ p) _

namespace Lamp
variable {w} {p : Pos} {Y Y' : Ripple} {θ : Dials} {s : ℝ}

theorem knot_mem (h : Lamp w p) (he : e.OK) (d i) :
    knot e.y (reach w) (frame w p) d i ∈ lamp w p :=
  h.send_mem (sampleAng_tiny w he d i)

theorem tape_congr (h : Lamp w p) (he : e.OK)
    (hy : ∀ m : K4, ExactPrice 0 m → wick w Y θ p m = wick w Y' θ p m) (d) :
    tape w Y d θ p = tape w Y' d θ p :=
  film_congr _ _ _ (fun i => hy _ (h.knot_mem he d i).1)

variable [KnotTheory]

theorem tape_price (h : Lamp w p) (he : e.OK) (b : Broad w Y θ p s) (d) :
    Price s (tape w Y d θ p) :=
  film_price b h.valid.toLaws (reach_price w he).ne_zero (h.knot_mem he) d

theorem recover (h : Lamp w p) (he : e.OK) (b : Broad w Y θ p s)
    {r : ℝ} (hr : r ≤ grain e.y)
    (hy : ∀ d, Price (s + r) (tape w Y d θ p))
    {m} (mem : m ∈ lamp w p)
    (null : quadForm (e.nom p.1 (actual (e.wing w) p)) m = 0) :
    Price (s + r - e.y.pen w.1 150000) (wick w Y θ p m) := by
  refine film_recover b h.valid ?_ (reach_price w he) (h.knot_mem he) hr hy mem null ?_ ?_
  · exact (small_charge w).trans ((e.y.key _).mono (by decide))
  · exact mem.2.2.mono ((e.y.key _).mono (by decide))
  exact (show ExactPrice 0 m from mem.1).price.mono (by yearprice [])

end Lamp

end

/-! ## Geometry at bright poses -/

variable {w} {p : Pos} {s : Pass.Spool} {r : Pass.Tray}

/-- Bright-pose thresholds. -/
structure BrightPose (w : e.Wings) (s : Pass.Spool) (p : Pos) : Prop where
  glow : 0.02 ≤ s p.1 p.2.1 p.2.2.1
  canvas : 0.06 ≤ (e.wing w p.1).canvas p.2.2

theorem brightPose_of_day
    (hg : ShadeLE 0.022 (s p.1 p.2.1 p.2.2.1))
    (hc : ShadeLE 0.062 ((e.wing w p.1).canvas p.2.2)) :
    BrightPose w s p :=
  ⟨(hg.gt (Bright.milli (by norm_num))).le, (hc.gt (Bright.milli (by norm_num))).le⟩

namespace BrightPose

theorem aperture (h : BrightPose w s p) (hs : s.Works r e w) :
    Pass.Aperture e w p.1 p.2.1 p.2.2 r.waste :=
  hs.aperture h.glow h.canvas

theorem lamp [KnotFrame.Theory] (h : BrightPose w s p) (he : e.OK) (hs : s.Works r e w) :
    Lamp w p := by
  obtain ⟨hz, ha⟩ := hs.lights (le_trans (by norm_num) h.glow)
  have ap := h.aperture hs
  exact setup w he hz ha h.canvas ap.test ap.exactPrice ap.lamp

end BrightPose

theorem lamp_of_day [KnotFrame.Theory] (he : e.OK) (hs : s.Works r e w)
    (hg : ShadeLE 0.022 (s p.1 p.2.1 p.2.2.1))
    (hc : ShadeLE 0.062 ((e.wing w p.1).canvas p.2.2)) :
    Lamp w p :=
  (brightPose_of_day hg hc).lamp he hs

/-- Query cone, allowing a margin in spacetime and momentum. -/
structure Cone (r : Pass.Tray) (e : Venue) (v : K) (z : K4 × K4) : Prop where
  null : quadForm (e.nom v z.1) z.2 = 0
  exactPrice : ExactPrice 0 z.2
  near : ∃ x P, ((v, x), P) ∈ r.query ∧
    z ∈ disc (Tone.room e.y e.j) (x, Pass.ray e v x P)

namespace Cone
variable {v : K} {z : K4 × K4}

theorem center (hr : r.OK e) {x P} (hq : ((v, x), P) ∈ r.query) :
    Cone r e v (x, Pass.ray e v x P) :=
  ⟨hr.ray_quad hq, hr.ray_exact hq, x, P, hq, mem_disc_self ..⟩

theorem extend (h : Cone r e v z)
    {z'} (hd : z' ∈ disc (Tone.room e.y e.j) z)
    (hn : quadForm (e.nom v z'.1) z'.2 = 0) :
    Cone r e v z' := by
  obtain ⟨x, P, hq, hz⟩ := h.near
  refine ⟨hn, ?_, x, P, hq, disc_subset hz hd⟩
  have v := h.exactPrice.add (High.snd hd |>.mono (by yearprice []))
  rwa [Prod.snd_sub, add_sub_cancel] at v

theorem mem_zone (h : Cone r e v z) : z ∈ zone := h.exactPrice

variable {m : K4}

theorem canvas (h : Cone r e p.1 (actual (e.wing w) p, m))
    (hs : s.Works r e w) (hp : BrightPose w s p) :
    0.9 ≤ (e.wing w p.1).canvas p.2.2 := by
  obtain ⟨_, _, hq, hd⟩ := h.near
  exact (hs.query hq hd rfl hp.glow hp.canvas).1

theorem mem_lamp [Press] (h : Cone r e p.1 (actual (e.wing w) p, m))
    (hs : s.Works r e w) (hp : BrightPose w s p) :
    m ∈ lamp w p := by
  obtain ⟨_, _, hq, hd⟩ := h.near
  obtain ⟨-, hh, ha⟩ := hs.query hq hd rfl hp.glow hp.canvas
  refine ⟨h.mem_zone, hh, ha.mono ?_⟩
  change 2 * e.y.charge ≤ e.y.pen w.1 10000
  yearprice []

end Cone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage
