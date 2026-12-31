module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Neighbors
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Route
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Panel base and diagonal laws on deck ([V] K2)

At any regular event in the calculation we have a panel. Its base
is determined by the geometry of the ground station and a choice of
phase. On a ray this phase is determined too, so there is a common
base pencil to all regular charts. We work in **reference** coordinates
when attending to rays (the echo pulled out).

This file gives the laws for solving the equations around such a base
and implements these for the exterior (regular exterior chart).
Core computations internal (as opposed to external estimates).

Highlights:

* The diagonal laws `Panel.AtDeck.step`, `Panel.Sight.fast` and
  `Panel.Sight.optic`.
* `World.ep`: reference exterior panel at a given echo. Use the
  diagonal laws to correct phase and amplitude at a new tick:
  `World.Shape.solve_phase` and `solve_amp`.
* Residuals have the right time behavior:
  `World.Shape.exterior_echo`, `exterior_early`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

open scoped Accelerate FastAdditive
set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil ER Rows Job.Venue
open Set Filter Topology

variable {c : Source.Config} {j : Job c}

namespace Job

/-- Base pencil. -/
def floor (j : Job c) (x : Pt) (φ : ScalF) : Pencil ℝ :=
  Panel.cold j.base.pull j.ink φ 0 x

/-- When the ray specifies the phase. -/
def scope (j : Job c) (i : j.Id) (x : Pt) :=
  j.floor x (j.beam i).phase

/-- Clearing factor at base, relative to acceleration normalization. -/
def factor (j : Job c) (x : Pt) :=
  Raw.det (j.base.pull x) * (j.base.ice.input j.base.pull x).den

/-- Macro linearization in the mean metric and ports. -/
def action (j : Job c) (x : Pt) (g : TenF) (d : Ink) :=
  Panel.rate (j.floor x 0) x g d

end Job

variable {x : Pt}

namespace Ground
variable [c.Ready] (hg : Ground j) (hx : x ∈ j.arena)
include hg hx

lemma temporal : Temporal (j.G x) := hg.deck.temporal hx.1

lemma floor (φ : ScalF) : Panel.Model (j.floor x φ) :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, invTen_isInv_temporal (temporal hg hx),
    mul_normalizer (temporal hg hx), hg.deck.wave hx.1⟩, rfl⟩

lemma factor : j.factor x ≠ 0 :=
  mul_ne_zero (temporal hg hx).lorentz.det (Inp.den_ne_zero (temporal hg hx))

end Ground

variable {v : j.Venue} {i : j.Id}

lemma scope_trans (j : Job c) (i : j.Id) (x : Pt) (a) :
    Panel.trans (j.scope i x) x a = aOp j i a x := rfl

namespace Scene
variable (hs : Scene v)
include hs

lemma null {w} (hw : w ≤ 32 * j.w) (hx : x ∈ (j.beam i).punct j.G w) :
    Raw.quad (invTen (j.base.pull x)) (grad4 (j.beam i).phase x) = 0 := by
  simp only [Raw.quad, Raw.bil, invTen_unpack]
  exact ((hs.sound.beam_of hw i).eikonal hx).self_of_nhds.2.1

lemma two : (2*j.w) ∈ Ioc 0 (32 * j.w) :=
  ⟨by linarith only [hs.sound.pos], by linarith only [hs.sound.pos]⟩

lemma four : (4*j.w) ∈ Ioc 0 (32 * j.w) :=
  ⟨by linarith only [hs.sound.pos], by linarith only [hs.sound.pos]⟩

lemma gain : 2*j.w ≤ 4*j.w := by linarith only [hs.sound.pos]

lemma echo_ext {n} : j.echo n x ∈ v.exterior ↔ x ∈ v.exterior := v.echo_exterior hs.ground.deck _

lemma into_band {w} (hx : x ∈ v.exterior ∩ j.tubes w) :
    ∃ i n y, y ∈ v.band i w ∧ j.echo n y = x := by
  obtain ⟨i, n, h⟩ := hx.2
  exact ⟨i, n, _, ⟨hs.echo_ext.mpr hx.1, h⟩, j.echo_echo_neg ..⟩

lemma from_band {w} (hx : x ∈ v.band i w) (n : ℤ) :
    j.echo n x ∈ v.exterior ∩ j.tubes w :=
  ⟨hs.echo_ext.mpr hx.1, (j.echo_tubes _).mpr (Job.tube_tubes hx.2)⟩

end Scene

lemma band_mono {w d} (h : w ≤ d) : v.band i w ⊆ v.band i d :=
  fun _ hx => ⟨hx.1, Beam.tube_mono h hx.2⟩

/-! ### Diagonal laws in geometric normalization -/

namespace Panel

/-- Regular panel at a point. -/
structure AtDeck (P : Panel) (j : Job c) (x : Pt) (z : Tick) : Prop extends Actual P x z where
  model (φ : ScalF) : Model (j.floor x φ)
  nz : j.factor x ≠ 0
  metric : Match x (P.g 0) j.base.pull
  ink : P.d 0 x = j.ink x

/-- When on a ray. -/
structure Sight (P : Panel) (i : j.Id) (x : Pt) (z : Tick) : Prop extends AtDeck P j x z where
  phase : Match x (P.φ 0) (j.beam i).phase
  null : Raw.quad (invTen (j.base.pull x)) (grad4 (j.beam i).phase x) = 0

/-- Lower-order agreement (in pencil jets) at x. Only for positive steps. -/
structure Below (P Q : Panel) (x : Pt) (z : Tick) : Prop where
  pos : z ≠ 0
  lower (i : Tone) (_ : i.tick < z) : P.jet x i = Q.jet x i

/-- Mean force read from a panel. -/
def force (P : Panel) (j : Job c) (t : Tone) : TenF :=
  fun x => (j.factor x)⁻¹ • -(fun l => (P.wave t x l).re)

local notation "ι" => Complex.ofRealHom

variable {P Q : Panel} {z : Tick} {t : Tone}

lemma Below.symm (h : Below P Q x z) : Below Q P x z :=
  ⟨h.pos, fun _ hi => (h.lower _ hi).symm⟩

namespace AtDeck
variable (hp : AtDeck P j x z)
include hp

lemma base {φ : ScalF} (he : Match x (P.φ 0) φ) :
    P.base x = j.floor x φ :=
  cold_congr _ hp.metric hp.ink he

lemma wave_zero : P.wave 0 x = 0 := by
  rw [wave_base, hp.base (.refl _ _), (hp.model _).stand.wave]
  exact funext fun _ => map_zero _

lemma factor (t : Tone) :
    j.factor x • P.force j t x = -(fun l => (P.wave t x l).re) :=
  smul_inv_smul₀ hp.nz _

lemma force_zero (ht : t.tick ≤ z) (hm : t.k = 0) (h : P.force j t x = 0) :
    P.wave t x = 0 := by
  have he := (hp.factor t).symm
  rw [h, smul_zero, neg_eq_zero] at he
  rw [hp.wave_real ht hm, he]
  exact funext fun _ => map_zero _

lemma joint (hq : Smooth Q x z) (hl : Below P Q x z) {φ : ScalF}
    (he : Match x (P.φ 0) φ) :
    Joint P Q (j.floor x φ) x z :=
  ⟨hp.model _, hp.toSmooth, hq, hl.pos, hp.base he, hl.lower⟩

lemma simple (hq : Smooth Q x z) (hl : Below P Q x z) :
    Joint P Q (j.floor x (P.φ 0)) x z :=
  hp.joint hq hl (.refl _ _)

end AtDeck

lemma force_diff (hn : j.factor x ≠ 0) {a : Ten ℝ}
    (he : P.wave t x - Q.wave t x = ι ∘ (j.factor x • a)) :
    P.force j t x - Q.force j t x = -a := by
  have h : (fun l => (P.wave t x l).re) - (fun l => (Q.wave t x l).re) = j.factor x • a :=
    funext fun l => congrArg Complex.re (congrFun he l)
  rw [force, force, ← smul_sub, ← neg_sub', h, smul_neg, inv_smul_smul₀ hn]

/-- Change in mean force: negative macro linearization. -/
lemma AtDeck.step (hp : AtDeck P j x t.tick) (hq : Smooth Q x t.tick)
    (hl : Below P Q x t.tick) (hm : t.k = 0) :
    P.force j t x - Q.force j t x =
      -j.action x (P.g t - Q.g t) (P.d t - Q.d t) :=
  force_diff hp.nz ((hp.simple hq hl).mean hm)

lemma force_eq (he : P.wave t x = Q.wave t x) : P.force j t x = Q.force j t x := by
  simp [force, he]

namespace Sight
section
variable (hp : Sight P i x z)
include hp

lemma scope : P.base x = j.scope i x := hp.base hp.phase

lemma eik_zero : P.eik 0 x = 0 := by
  rw [eik_base, hp.base hp.phase, Pencil.eik_eq (hp.model _).stand.inv]
  exact (congrArg ι (mul_eq_zero_of_right _ hp.null)).trans (map_zero _)

lemma joint (hq : Smooth Q x z) (hl : Below P Q x z) :
    Joint P Q (j.scope i x) x z :=
  hp.toAtDeck.joint hq hl hp.phase

end

/-- Change in nonzero-harmonic residual: transport times `i k`. -/
lemma fast (hp : Sight P i x t.tick) (hq : Smooth Q x t.tick)
    (hl : Below P Q x t.tick) (hm : t.k ≠ 0) :
    P.wave t x - Q.wave t x = (Complex.I * t.k) • aOp j i (P.a t - Q.a t) x :=
  (hp.joint hq hl).fast hm

def drive (j : Job c) (i : j.Id) (x : Pt) (g : Ten ℝ) :=
  Raw.det (j.base.pull x) *
    Raw.quad g (Raw.mv (invTen (j.base.pull x)) (grad4 (j.beam i).phase x))

lemma drive_zero (j : Job c) (i : j.Id) (x : Pt) : drive j i x 0 = 0 := by
  simp [drive, Raw.quad, Raw.bil, unpack]

/-- Eikonal change: transport plus metric contribution. -/
lemma optic (hp : Sight P i x t.tick) (hq : Smooth Q x t.tick)
    (hl : Below P Q x t.tick) (hm : t.k = 0) :
    P.eik t x - Q.eik t x = ι (eOp j i (P.φ t - Q.φ t) x - drive j i x (P.g t x - Q.g t x)) := by
  rw [eOp, drive, ← mul_sub]
  exact (hp.joint hq hl).eik hm hp.null

/-- Trick to weaken lower agreement: replace Q's amplitudes and ink
by P's without affecting the eikonal residual. -/
def splice (P Q : Panel) : Panel := { Q with a := P.a, d := P.d }

lemma optic_weak (hp : Sight P i x t.tick) (hq : Smooth Q x t.tick)
    (hz : t.tick ≠ 0) (hm : t.k = 0)
    (hg : ∀ i : Tone, i.tick < t.tick → i.k = 0 → Match x (P.g i) (Q.g i))
    (he : ∀ i : Tone, i.tick < t.tick → i.k = 0 → Match x (P.φ i) (Q.φ i)) :
    P.eik t x - Q.eik t x = ι (eOp j i (P.φ t - Q.φ t) x - drive j i x (P.g t x - Q.g t x)) := by
  rw [same_eik (P := Q) (Q := splice P Q) rfl rfl x t]
  refine hp.optic (Q := splice P Q) ⟨hq.g, hp.d, hq.φ, hp.a⟩ ⟨hz, fun l hl => ?_⟩ hm
  exact jet_congr (hg l hl) (fun _ => rfl) (he l hl) (fun _ => .refl _ _)

end Sight

/-! ### Quiet laws -/

lemma Smooth.mute (h : Smooth P x z) : Smooth P.mute x z :=
  ⟨h.g, h.d, h.φ, fun _ _ => contDiffAt_const⟩

lemma Below.mute (hz : z ≠ 0) (ha : ∀ i : Tone, i.tick < z → Match x (P.a i) 0) :
    Below P P.mute x z :=
  ⟨hz, fun i hi => mute_jet (fun _ => ha i hi)⟩

lemma AtDeck.quiet (hp : AtDeck P j x t.tick)
    (h : Static P x t.tick) (hm : t.k = 0)
    (ha : ∀ i : Tone, i.tick < t.tick → Match x (P.a i) 0) :
    P.wave t x = 0 := by
  by_cases ht : t = 0
  · subst t; exact hp.wave_zero
  have hq := hp.simple hp.toSmooth.mute (Below.mute (mt Tone.tick_eq_zero.mp ht) ha)
  rw [hq.mean_same hm (.refl _ _) rfl]
  exact h.wave le_rfl ht

lemma Sight.quiet (hp : Sight P i x t.tick) (hm : t.k ≠ 0)
    (ha : ∀ i : Tone, i.tick < t.tick → Match x (P.a i) 0)
    (h : aOp j i (P.a t) x = 0) :
    P.wave t x = 0 := by
  have hz : t.tick ≠ 0 := fun e => hm (congrArg Tone.k (Tone.tick_eq_zero.mp e))
  have he := hp.fast hp.toSmooth.mute (.mute hz ha) hm
  rw [silent_wave (P := P.mute) hm (fun _ _ _ => .refl _ _), sub_zero,
    show P.mute.a t = 0 from rfl, sub_zero, h, smul_zero] at he
  exact he

lemma Sight.static (hp : Sight P i x t.tick) (h : Static P x t.tick) :
    P.eik t x = 0 := by
  by_cases ht : t = 0
  · subst t; exact hp.eik_zero
  exact h.eik le_rfl ht

lemma mute_local
    (hg : ∀ i : Tone, i.tick ≤ t.tick → i.k = 0 → Match x (P.g i) (Q.g i))
    (he : ∀ i : Tone, i.tick ≤ t.tick → i.k = 0 → P.d i x = Q.d i x) :
    P.mute.wave t x = Q.mute.wave t x := by
  rw [mute_same (P := P) (Q := { P with φ := Q.φ }) rfl rfl]
  exact wave_congr fun i hi =>
    jet_congr (hg i hi) (he i hi) (fun _ => .refl _ _) (fun _ => .refl _ _)

/-- If both amplitudes are silent, to match forces it suffices to
match mean metric jets and ink; **no phase matching needed**. -/
lemma silent_local
    (ha : ∀ i : Tone, i.tick ≤ t.tick → i.k ≠ 0 → Match x (P.a i) 0)
    (hb : ∀ i : Tone, i.tick ≤ t.tick → i.k ≠ 0 → Match x (Q.a i) 0)
    (hg : ∀ i : Tone, i.tick ≤ t.tick → i.k = 0 → Match x (P.g i) (Q.g i))
    (he : ∀ i : Tone, i.tick ≤ t.tick → i.k = 0 → P.d i x = Q.d i x) :
    P.wave t x = Q.wave t x := by
  rw [mute_wave ha, mute_wave hb, mute_local hg he]

end Panel

/-! ### Changing the echo -/

lemma echo_per {E : Type} {f : Pt → E} (hf : Cyl.Periodic f j.root.L) (n : ℤ) (x : Pt) :
    f (j.echo n x) = f x := by
  unfold Job.echo
  rw [show X.cons (n * j.root.L) (0 : X 3) = n • X.cons j.root.L 0 by
        funext i; cases i using Fin.cases <;> simp [X.cons]]
  exact hf.zsmul n x

namespace Ground
variable [c.Ready] (hg : Ground j)
include hg

lemma ink_per : Cyl.Periodic j.ink j.root.L :=
  fun x => congrArg (Ports.mk · 0) (hg.deck.ice_periodic x)

lemma echo_g (n) (x) : j.base.pull (j.echo n x) = j.base.pull x :=
  echo_per (j := j) hg.deck.pull_periodic n x

lemma echo_ink (n) (x) : j.ink (j.echo n x) = j.ink x :=
  echo_per (j := j) hg.ink_per n x

lemma echo_floor (n) (x) (φ : ScalF) :
    j.floor (j.echo n x) φ = j.floor x (φ ∘ j.echo n) := by
  calc
    _ = Panel.cold (j.base.pull ∘ j.echo n) (j.ink ∘ j.echo n) (φ ∘ j.echo n) 0 x := by
      funext s
      simp only [Job.floor, Panel.cold, Function.comp_def, Job.echo,
        Panel.grad_shift, Panel.hes_shift]
    _ = _ := by simp only [Function.comp_def, hg.echo_g, hg.echo_ink, Job.floor]

lemma echo_factor (n) (x) : j.factor (j.echo n x) = j.factor x :=
  (congrArg Panel.scale (hg.echo_floor n x 0) :)

lemma echo_action (n) (x) (g : TenF) (d : Ink) :
    j.action (j.echo n x) g d = j.action x (g ∘ j.echo n) (d ∘ j.echo n) := by
  unfold Job.action Panel.rate
  rw [hg.echo_floor]
  simp only [Ports.input, Function.comp_def, Job.echo, Panel.grad_shift, Panel.hes_shift]
  rfl

end Ground

/-! ### Exterior chart -/

namespace World
open Focus.Panel

/-- Exterior panel in reference coordinates. -/
def ep (w : World j) (n : ℤ) : Panel :=
  w.extPanel.shift (X.cons (n * j.root.L) 0)

lemma ep_φ (w : World j) (n : ℤ) (t : Tone) :
    (w.ep n).φ t = (w t.tick).phase ∘ j.echo n := rfl

lemma ep_a (w : World j) (n : ℤ) (t : Tone) :
    (w.ep n).a t = w.scroll.A t ∘ j.echo n := rfl

lemma ep_g (w : World j) (n : ℤ) (t : Tone) :
    (w.ep n).g t = (w t.tick).chord.metric ∘ j.echo n := rfl

lemma ep_d (w : World j) (n : ℤ) (t : Tone) :
    (w.ep n).d t = (w t.tick).ink ∘ j.echo n := rfl

lemma ep_zero (w : World j) : w.ep 0 = w.extPanel := by
  unfold ep Panel.shift
  simp_rw [show ∀ x : Pt, x + X.cons ((0 : ℤ) * j.root.L) 0 = x from j.echo_zero]

lemma ep_wave (w : World j) (n : ℤ) (t : Tone) (x : Pt) :
    (w.ep n).wave t x = w.extPanel.wave t (j.echo n x) := Panel.wave_shift ..

lemma ep_eik (w : World j) (n : ℤ) (t : Tone) (x : Pt) :
    (w.ep n).eik t x = w.extPanel.eik t (j.echo n x) := Panel.eik_shift ..

lemma ep_force [c.Ready] (w : World j) (hg : Ground j) (n : ℤ) (t : Tone) (x : Pt) :
    (w.ep n).force j t x = w.extPanel.force j t (j.echo n x) := by
  rw [force, force, ep_wave, hg.echo_factor]

variable {pin : Bool} {z : Tick} {t : Tone} {w d : World j}

lemma ep_below (hz : z ≠ 0) (he : ∀ z' < z, Parallel w d z') (n) (x) :
    Below (w.ep n) (d.ep n) x z := by
  refine ⟨hz, fun i hi => ?_⟩
  rw [ep, ep, jet_shift, jet_shift]
  exact (he _ hi).jet _

lemma ext_below (hz : z ≠ 0) (he : ∀ z' < z, Parallel w d z') (x) :
    Below w.extPanel d.extPanel x z :=
  ⟨hz, fun _ hi => (he _ hi).jet x⟩

namespace Shape

variable [c.Ready] (hw : Shape v pin w) (hs : Scene v)
include hw

omit [c.Ready] in
lemma chord : (w 0).chord = j.chord := hw.neat.base

include hs

lemma ep_base_g (n) : (w.ep n).g 0 = j.base.pull := by
  rw [ep_g, Tone.tick_zero, hw.chord]
  exact funext (hs.ground.echo_g n)

lemma ep_base_d (n) : (w.ep n).d 0 = j.ink := by
  rw [ep_d, Tone.tick_zero, hw.ink]
  exact funext (hs.ground.echo_ink n)

omit [c.Ready] in
lemma ep_phase (n) (hx : x ∈ v.band i (4*j.w)) :
    (w.ep n).φ 0 x = (j.beam i).phase x := by
  have h := hw.fundamental i (-n) (j.echo n x) (hs.echo_ext.mpr hx.1)
  rw [j.echo_neg_echo] at h
  exact h hx.2

lemma deck (n) (hx : x ∈ v.exterior) (z) : AtDeck (w.ep n) j x z := by
  refine ⟨⟨(hw.actual (hs.echo_ext.mpr hx) z).toSmooth.shift, ?_⟩,
    hs.ground.floor hx.1, hs.ground.factor hx.1,
    .eq (hw.ep_base_g hs n), congrFun (hw.ep_base_d hs n) _⟩
  intro t _ _
  rw [ep_a, ep_a, hw.opp]
  exact .refl _ _

lemma ext_deck (hx : x ∈ v.exterior) (z) : AtDeck w.extPanel j x z := by
  rw [← ep_zero]; exact hw.deck hs _ hx z

lemma sight₄ (n) (hx : x ∈ v.band i (4*j.w)) (z) : Sight (w.ep n) i x z := by
  have hp := hs.sound.exterior_punct hs.four.2 hx.2 hx.1
  have hd := hw.deck hs n hx.1 z
  refine ⟨hd, ?_, hs.null hs.four.2 hp⟩
  exact Match.boundary (hd.φ 0 (Tick.zero_le _))
    ((hs.sound.beam_of hs.four.2 i).phase_reg hp)
    (hs.sound.exterior_tube_dense hs.ground.deck hs.four hx)
    (fun _ hy => hw.ep_phase hs n hy)

lemma sight (n) (hx : x ∈ v.band i (2*j.w)) (z) : Sight (w.ep n) i x z :=
  hw.sight₄ hs n (band_mono hs.gain hx) z

omit [c.Ready]

lemma eik_band :
    Eik v w t ↔ ∀ i n, ∀ x ∈ v.band i (2*j.w), (w.ep n).eik t x = 0 := by
  rw [hw.eik]
  constructor
  · intro h i n x hx; rw [ep_eik]; exact h _ (hs.from_band hx n)
  · intro h p hp
    obtain ⟨i, n, x, hx, rfl⟩ := hs.into_band hp
    rw [← ep_eik]; exact h _ _ _ hx

lemma wave_band (h : Wave v w t) (n) (hx : x ∈ v.exterior) : (w.ep n).wave t x = 0 := by
  rw [ep_wave]; exact (hw.wave t).mp h _ (hs.echo_ext.mpr hx)

omit hs

lemma fast_eik (hk : t.k ≠ 0) : Eik v w t :=
  (hw.eik _).mpr fun _ _ => Panel.fast_eik hk

lemma wave_flip (h : Wave v w t) : Wave v w t.opp := by
  refine (hw.wave _).mpr fun x hx => ?_
  rw [(hw.actual hx t.tick).wave_opp le_rfl, (hw.wave _).mp h x hx, star_zero]

end Shape

lemma Dark.off (h : Dark v (j.w/2) w) (hs : Scene v)
    (hx : x ∈ v.exterior) (hn : x ∉ j.tubes (2*j.w)) (t : Tone) :
    w.extPanel.a t =ᶠ[𝓝 x] 0 :=
  h _ hx (fun hy => hn (Job.tubes_mono (by linarith only [hs.sound.pos]) (rays_tubes _ hy))) t

lemma Dark.ep_off (h : Dark v (j.w/2) w) (hs : Scene v)
    (hx : x ∈ v.exterior) (hn : x ∉ j.tubes (2*j.w)) (n) (t) :
    Match x ((w.ep n).a t) 0 :=
  .germ <| (h.off hs (hs.echo_ext.mpr hx)
    (mt (j.echo_tubes n).mp hn) t).comp_tendsto (j.echo_reg n x).continuousAt

lemma Shape.fast_wave (hw : Shape v pin w) (hs : Scene v)
    (hk : t.k ≠ 0) (hd : Dark v (j.w/2) w)
    (h : ∀ i n, ∀ x ∈ v.band i (2*j.w), (w.ep n).wave t x = 0) :
    Wave v w t := by
  refine (hw.wave _).mpr fun p hp => ?_
  by_cases hx : p ∈ j.tubes (2*j.w)
  · obtain ⟨i, n, x, hy, rfl⟩ := hs.into_band ⟨hp, hx⟩
    rw [← ep_wave]; exact h _ _ _ hy
  · exact silent_wave hk (fun i _ _ => .germ (hd.off hs hp hx i))

section Quiet

variable (hq : ∀ z ≤ t.tick, z ≠ 0 →
  (w z).chord = 0 ∧ (w z).ink = 0 ∧ (w z).phase = 0)
include hq

private lemma static (n) : Static (w.ep n) x t.tick := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i hi _ hn <;>
    obtain ⟨h₁, h₂, h₃⟩ := hq _ hi (mt Tone.tick_eq_zero.mp hn)
  · rw [ep_g, h₁]; exact .refl _ _
  · rw [ep_d, h₂]; rfl
  · rw [ep_φ, h₃]; exact .refl _ _

namespace Shape

variable [c.Ready] (hw : Shape v pin w) (hs : Scene v)
include hw hs

lemma still_eik : Eik v w t :=
  (hw.eik_band hs).mpr fun _ n _ hx => (hw.sight hs n hx _).static (static hq n)

/-- Quiet start: no positive slow orders and no lower amplitudes.
For a nonzero harmonic, enough that this amplitude solves homogeneous
transport. For a mean harmonic, no further condition. -/
lemma still_wave (ha : ∀ i : Tone, i.tick < t.tick → w.scroll.A i = 0)
    (hd : Dark v (j.w/2) w)
    (h : t.k ≠ 0 → v.AmpRoute (w.scroll.A t) 0) :
    Wave v w t := by
  have he (n x) (l : Tone) (hl : l.tick < t.tick) : Match x ((w.ep n).a l) 0 := by
    rw [ep_a, ha l hl]; exact .refl _ _
  by_cases hk : t.k = 0
  · refine (hw.wave _).mpr fun _ hx => ?_
    rw [← ep_zero]
    exact (hw.deck hs 0 hx _).quiet (static hq 0) hk (he _ _)
  · exact hw.fast_wave hs hk hd fun i n _ hx =>
      (hw.sight hs n hx _).quiet hk (he n _) (h hk i n hx)

end Shape
end Quiet

/-! ### Changing the top tick -/

namespace Shape
variable (hw : Shape v pin w)
include hw

lemma gap_f (t : Tone) (hx : x ∈ v.exterior) :
    w.gapF t x = -(w.extPanel.eik t x).re := by
  rw [gapF, hw.eik_c hx]

lemma gap_a (t : Tone) (hx : x ∈ v.exterior) :
    w.gapA t x = (-(Complex.I * t.k)⁻¹) • w.extPanel.wave t x :=
  congrArg (_ • ·) (funext (hw.wave_c hx t))

lemma gap_amp (hk : t.k ≠ 0) (hx : x ∈ v.exterior) :
    (Complex.I * t.k) • w.gapA t x = -w.extPanel.wave t x := by
  rw [gap_a hw _ hx, neg_smul, smul_neg, smul_inv_smul₀]
  exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)

lemma gap_phase (t : Tone) (hx : x ∈ v.exterior) :
    Complex.ofRealHom (w.gapF t x) = -w.extPanel.eik t x := by
  rw [gap_f hw _ hx, map_neg, ← (hw.actual hx _).eik_real le_rfl]

variable [c.Ready] (hd : Shape v pin d) (hs : Scene v)
include hd hs

/-- For a nonzero harmonic: an amplitude change solving transport
with source `gapA` yields the exterior wave equation. -/
lemma solve_amp (hk : t.k ≠ 0)
    (he : ∀ z < t.tick, Parallel w d z)
    (hdark : Dark v (j.w/2) d)
    (h : v.AmpRoute (d.scroll.A t - w.scroll.A t) (w.gapA t)) :
    Wave v d t := by
  have hz : t.tick ≠ 0 := fun e => hk (congrArg Tone.k (Tone.tick_eq_zero.mp e))
  refine hd.fast_wave hs hk hdark fun i n x hx => ?_
  have u := (hd.sight hs n hx _).fast (hw.sight hs n hx _).toSmooth
    (ep_below hz he n x).symm hk
  have r : aOp j i ((d.ep n).a t - (w.ep n).a t) x = w.gapA t (j.echo n x) := h i n hx
  rw [r, hw.gap_amp hk (hs.echo_ext.mpr hx.1), ← ep_wave] at u
  exact (sub_eq_iff_eq_add.mp u).trans (neg_add_cancel _)

lemma add_amp (h : Wave v w t) (hk : t.k ≠ 0)
    (he : ∀ z < t.tick, Parallel w d z)
    (hdark : Dark v (j.w/2) d)
    (ha : v.AmpRoute (d.scroll.A t - w.scroll.A t) 0) :
    Wave v d t := by
  refine hw.solve_amp hd hs hk he hdark fun i n x hx => (ha i n hx).trans ?_
  have hy := hs.echo_ext (n := n) |>.mpr hx.1
  rw [Function.comp_apply, Function.comp_apply, hw.gap_a _ hy, (hw.wave _).mp h _ hy, smul_zero]
  rfl

/-- Keeping the chord: a phase change solving transport with source
`gapF` yields the eikonal equation on the optical band. -/
lemma solve_phase (hz : t.tick ≠ 0) (hk : t.k = 0)
    (he : ∀ z < t.tick, Parallel w d z)
    (hg : (w t.tick).chord = (d t.tick).chord)
    (h : v.PhaseRoute ((d t.tick).phase - (w t.tick).phase) (w.gapF t)) :
    Eik v d t := by
  refine (hd.eik_band hs).mpr fun i n x hx => ?_
  have u := (hd.sight hs n hx _).optic (hw.sight hs n hx _).toSmooth
    (ep_below hz he n x).symm hk
  have r : eOp j i ((d.ep n).φ t - (w.ep n).φ t) x = w.gapF t (j.echo n x) := h i n hx
  rw [ep_g, ep_g, hg, sub_self, Sight.drive_zero, sub_zero, r,
    hw.gap_phase _ (hs.echo_ext.mpr hx.1), ← ep_eik] at u
  exact (sub_eq_iff_eq_add.mp u).trans (neg_add_cancel _)

end Shape
end World

lemma Scene.amp_zero [c.Ready] (hs : Scene v) :
    v.AmpRoute 0 0 := fun i _ x hx =>
  (hs.ground.floor hx.1.1 (j.beam i).phase).trans_zero x

/-! ### Corner background -/

open Corner hiding Pt

namespace World

lemma bg_bulk (w : World j) (i) (n) (t) (l) (x) :
    coef t (w.coil i n (.bg (.bulk l))) x =
      if t.k = 0 then ((w.ep n).g t ((j.beam i).a.lab x) l : ℂ) else 0 :=
  coil_bulk w i n l t x

lemma bg_port (w : World j) (i) (n) (t) (l) (x) :
    coef t (w.coil i n (.bg (.port l))) x =
      if t.k = 0 then ((w.ep n).d t ((j.beam i).a.lab x) l : ℂ) else 0 :=
  coil_port w i n l t x

lemma Shape.bg_base [c.Ready] {pin : Bool} {w : World j}
    (hw : Shape v pin w) (hs : Scene v)
    (b) (i) (n) (l) (x) :
    coef 0 (w.coil i n (.bg l)) x = (v.hub i b).bg ((j.beam i).a.lab x) l := by
  cases l with
  | bulk => rw [bg_bulk, ite_eq_left Tone.k_zero, hw.ep_base_g hs]; rfl
  | port k => rw [bg_port, ite_eq_left Tone.k_zero, hw.ep_base_d hs]; cases k <;> rfl

end World

/-! ### Exterior rhythm through the seam -/

namespace Scene
variable (hs : Scene v) (ht : v.Seams)
include hs ht

lemma early {n : ℤ} (hn : n < 0) (hy : x ∈ (j.beam i).core v.T) :
    j.echo n x 0 < 0 := by
  have h := hs.sound.on_side ht (hs.sound.core_time hy)
  have hz : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  rw [j.echo_time]
  linarith only [h.2, mul_le_mul_of_nonneg_right hz (h.1.trans h.2).le]

lemma late {n : ℤ} (hn : 0 ≤ n) (hy : x ∈ (j.beam i).core v.T) :
    0 < j.echo n x 0 := by
  have h := hs.sound.on_side ht (hs.sound.core_time hy)
  rw [j.echo_time]
  exact add_pos_of_pos_of_nonneg h.1 (mul_nonneg (by positivity) (h.1.trans h.2).le)

/-- Density of interior even after cutting the exterior at the
seam (time zero). -/
lemma past_thick (hx : x ∈ v.exterior) (hy : x 0 ≤ 0) :
    x ∈ closure (interior (v.exterior ∩ {x | x 0 ≤ 0})) := by
  rcases hy.lt_or_eq with hy' | hy'
  · refine thick_nhds (hs.sound.exterior_dense hs.ground.deck hx) ?_
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hy')]
      using fun _ h g => ⟨g, le_of_lt h⟩
  -- At the seam no cores; use thickness of wedge slab instead.
  have hc : x ∉ v.cores := by
    rintro ⟨i, n, h⟩
    rcases lt_or_ge (-n) 0 with hn | hn
    · have g := hs.early ht hn h; rw [j.echo_neg_echo, hy'] at g; exact lt_irrefl _ g
    · have g := hs.late ht hn h; rw [j.echo_neg_echo] at g; exact hy.not_gt g
  obtain ⟨δ, h⟩ := hs.ground.deck.nest.sturdy
  have hd := (h.hCones .wedge).lip_slab h.pos
    (ordConnected_Iic (a := 0)) (show -1 ∈ Iic (0 : ℝ) by simp) self_mem_Iic (by simp)
  refine thick_nhds (s := {y ∈ j.D.wedge | y 0 ∈ Iic 0})
    (hd.closure_interior.symm ▸ subset_closure ⟨hx.1.1, hy⟩) ?_
  filter_upwards [(hs.sound.cores_closed hs.ground.deck).isOpen_compl.mem_nhds hc,
    j.D.isOpen_punct.mem_nhds hx.1.2] with y hn hp hy
  refine ⟨⟨⟨hy.1, hp⟩, fun hb => hn ?_⟩, hy.2⟩
  exact interior_subset <| hs.sound.boxes_cores hs.ground.deck
    (by linarith only [hs.sound.half_pos]) (subset_closure hb)

end Scene

namespace World.Shape
open Focus.Panel
variable {pin : Bool} {w : World j} (hw : Shape v pin w) (hs : Scene v) {t : Tone}
include hw

lemma ep_periodic (ht : (pin && t.δ) = false) (n) :
    (w.ep n).g t = w.extPanel.g t ∧ (w.ep n).d t = w.extPanel.d t := by
  have hg := hw.rhythm.chord t.tick
  have hd := hw.beat t.tick
  simp only [Rhythm, Tone.tick_δ, ht, Bool.false_eq_true, ↓reduceIte] at hg hd
  exact ⟨funext (echo_per (j := j) hg.metric n), funext (echo_per (j := j) hd n)⟩

lemma ext_early (ht : (pin && t.δ) = true) (hy : x 0 ≤ 0) :
    w.extPanel.g t x = 0 ∧ w.extPanel.d t x = 0 := by
  have hg := hw.rhythm.chord t.tick
  have hd := hw.beat t.tick
  simp only [Rhythm, Tone.tick_δ, ht, ↓reduceIte] at hg hd
  exact ⟨hg.metric _ hy, hd _ hy⟩

include hs
variable (hx : x ∈ v.exterior)
include hx

lemma exterior_echo (ht : (pin && t.δ) = false) (n) :
    w.extPanel.wave t (j.echo n x) = w.extPanel.wave t x ∧
    w.extPanel.eik t (j.echo n x) = w.extPanel.eik t x := by
  rw [← ep_wave, ← ep_eik]
  have hh := hs.sound.exterior_dense hs.ground.deck hx
  have h₁ : Smooth (w.ep n) x t.tick :=
    (hw.actual (hs.echo_ext.mpr hx) t.tick).toSmooth.shift
  have h₂ := hw.actual hx t.tick
  suffices h : ∀ i : Tone, i.tick ≤ t.tick → (w.ep n).jet x i = w.extPanel.jet x i from
    ⟨wave_congr h, eik_congr h⟩
  intro i hi
  have hz : (pin && i.δ) = false := bot_unique ((inf_le_inf_left pin hi.2).trans ht.le)
  obtain ⟨hg, hd⟩ := hw.ep_periodic hz n
  have hp := hw.rhythm.phase i.tick
  have ha := hw.rhythm.amp i
  simp only [Scroll.Repeat, Tone.tick_δ, hz, Bool.false_eq_true, ↓reduceIte] at hp ha
  exact jet_congr (fun _ => .eq hg) (fun _ => congrFun hd x)
    (fun _ => .boundary (h₁.φ i hi) (h₂.φ i hi) hh (fun _ hy => hp _ hy n))
    (fun _ => .boundary (h₁.a i hi) (h₂.a i hi) hh (fun _ hy => ha _ hy n))

lemma exterior_early (ht : (pin && t.δ) = true) (seams : v.Seams) (hy : x 0 ≤ 0) :
    w.extPanel.wave t x = 0 ∧ w.extPanel.eik t x = 0 := by
  obtain ⟨rfl, ht₁⟩ := Bool.and_eq_true_iff.mp ht
  have h := hw.actual hx t.tick
  have hh := hs.past_thick seams hx hy
  have hd : t ∉ {y : Tone | y.δ = false} := by simp [ht₁]
  suffices hj : ∀ i : Tone, i.tick ≤ t.tick → i.δ ≠ false → w.extPanel.jet x i = 0 from
    ⟨var_allowed.wave hj hd, var_allowed.eik hj hd⟩
  intro i hi hz
  have hm := Bool.eq_true_of_not_eq_false hz
  have hl : (true && i.δ) = true := by rw [hm]; rfl
  have hp := hw.rhythm.phase i.tick
  have ha := hw.rhythm.amp i
  simp only [Scroll.Repeat, Tone.tick_δ, hl, ↓reduceIte] at hp ha
  exact jet_var_zero hm x
    (.boundary (h.g i hi) contDiffAt_const hh (fun _ hu => (hw.ext_early hl hu.2).1))
    (hw.ext_early hl hy).2
    (.boundary (h.φ i hi) contDiffAt_const hh (fun _ hu => hp _ hu.1 hu.2))
    (.boundary (h.a i hi) contDiffAt_const hh (fun _ hu => ha _ hu.1 hu.2))

end World.Shape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
