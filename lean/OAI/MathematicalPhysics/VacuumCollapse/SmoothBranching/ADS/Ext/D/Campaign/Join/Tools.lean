module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Candle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel.Rotation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Optical join tools

We gather here calculations for optics in the chamber construction,
outside the context of a particular era. Four parts.

1. **Stamp**: input for aiming at the cheap width.
2. **Etch**: jets and probe calculations at the aperture.
3. **Play**: transport of a fit through the exit peel.
4. **Deck transformations**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
# 1. The optical blending discrepancy at the cheap width

This file concerns the input to `Prism`. The cheap width is the
one at which we can pose its problem: we don't have to do timelike
aiming with the full chamber width costs.

We surrogately combine two Hamiltonians at this width. We also
combine two plates, in fact one plate and one simple graph. Two-step
algorithm:

1. form the discrepancy between the target of the combination and
   the reading of the combination, **less the combination of the
   individual discrepancies**;
2. fix a spatial cutoff for the transition; add that cutoff times
   the new discrepancy to the reading of the combined Hamiltonian.

This presents a very small reading adjustment for `Prism`, supported
in a region where there are adequate coordinates and bumps. The
subtraction matters because the incoming plate might itself have a
large reading discrepancy globally (or just off the targeted rays).
-/

section

open ZoomCalc Plate Prize

variable [Zoom]

/-! ## More interpolation calculus -/

namespace Tint

variable {w w' : ℝ} {u v : K4 → K}

theorem const {a : K} (ha : Price 0 a) : Tint w (fun _ => a) :=
  ⟨⟨LiftsOn.const _, fun _ => Hol.const _⟩, fun _ => ha⟩

theorem sub (h : Tint w u) (k : Tint w v) : Tint w (fun x => u x - v x) :=
  ⟨⟨h.lifts.sub k.lifts, fun x => (h.hol x).sub (k.hol x)⟩,
    fun x => (h.price x).sub (k.price x)⟩

theorem disc [ArcTheory] (h : Tint w u) (x) : Set.MapsTo u (disc w x) (disc 0 (u x)) :=
  (h.hol x).mapsTo_disc (fun _ _ => h.price _)

theorem glue [ArcTheory] [ElemTheory] (h : Tint w u) :
    Tint w (fun x => K.smoothTransition (u x)) :=
  ⟨⟨h.lifts.smoothTransition,
    fun x => (hol_smoothTransition _).comp (h.hol x) (h.disc x)⟩,
   fun _ => Price.smoothTransition _⟩

theorem joint {F : Family K} (h : Tint w u) (j : Joint w F) :
    Joint w (fun v z => u z.1 * F v z) where
  nonneg := j.nonneg
  conic v z hz r hr := by dsimp only; rw [j.conic v hz hr, mul_left_comm]; rfl
  paid v z hz := zero_add (-w) ▸ (h.price z.1).mul (j.paid v z hz)
  lifts := (h.lifts.comp LiftsOn.id.snd.fst (Set.mapsTo_univ ..)).mul j.lifts
  hol x hx :=
    ((h.hol x.2.1).comp Hol.id.snd.fst (fun _ hy => hy.snd.fst)).mul (j.hol _ hx)

theorem blend {F G : Family K} (h : Tint w u) (j : Joint w F) (k : Joint w G) :
    Joint w (fun v z => dye (u z.1) (F v z) (G v z)) :=
  j.add (h.joint (k.sub j))

end Tint

def ramp (a b : ℝ) (x : K) : K :=
  K.smoothTransition ((x - K.real a) * K.real (b-a)⁻¹)

section
variable {a b : ℝ} {x : K}

theorem ramp_zero (h : a < b) (hx : x ≤ K.real a) : ramp a b x = 0 :=
  K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by
    rw [← map_zero K.real]; exact K.real_strictMono.monotone (by positivity)))

theorem ramp_one (h : a < b) (hx : K.real b ≤ x) : ramp a b x = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [map_inv₀, ← div_eq_mul_inv, map_sub, le_div_iff₀ (sub_pos.mpr (K.real_strictMono h)),
    one_mul]
  exact sub_le_sub hx le_rfl

theorem Tint.ramp [ArcTheory] [ElemTheory] {w} {u} (h : Tint w u) (a b) :
    Tint w (fun x => ramp a b (u x)) :=
  ((h.sub (.const (Price.real _))).mul (.const (Price.real _))).glue

end

/-! ## Regions cut out by a marker -/

def upper (a : ℝ) (x : K) : Prop :=
  ∀ b, b < a → K.real b ≤ x

private theorem upper.move {a} {x y : K} (h : upper a x) (e : High 0 (y-x)) : upper a y := by
  intro b hb
  obtain ⟨c, hb', hc⟩ := exists_between hb
  have d := e.abs_lt (ExactPrice.real (sub_ne_zero.mpr hb'.ne')).low
  rw [map_sub, abs_of_pos (sub_pos.mpr (K.real_strictMono hb')), abs_lt] at d
  linarith only [h c hc, d.1]

/-! ## The surrogate -/

variable [Request] [Design] [Forecast]

/-- Data for the cheap optical join. -/
structure Stamp where
  y : Year
  k : K → BedFn K
  /-- Hamiltonian of the unactivated input. -/
  warm : K → FullFn K
  /-- Hamiltonian of the activated input. -/
  hot : K → FullFn K
  /-- The incoming plate for the activated side. -/
  old : Suite K
  /-- The blend toward the activated side. -/
  wet : K4 → K
  /-- Marker of the region where we make a nontrivial adjustment. -/
  mark : K4 → K
  /-- Where we require some smallness of the incoming mixed generator. -/
  zone : Set K4
  group : Credit.Lattice
  map : K4 → K4

namespace Stamp

variable (s : Stamp)

abbrev w := s.y.x * c 165
abbrev room := Prism.w s.y
abbrev cash := s.y.f * s.y.menu.v 234

def warmRead (v) := Prize.read (s.k v) (s.warm v)
def hotRead (v) := Prize.read (s.k v) (s.hot v)

def P : K → FullFn K :=
  fun v z => dye (s.wet z.1) (s.warm v z) (s.hot v z)

def E (v) := Prize.read (s.k v) (s.P v)

def sheet : Suite K :=
  fun v => ⟨fun z => s.wet z.1 * (s.old v).S z,
    fun z => dye (s.wet z.1) (s.warmRead v z) ((s.old v).H z)⟩

/-- Discrepancy with subtraction. -/
def diff : Family K :=
  fun v z => ((s.sheet v).target z - s.E v z) -
    s.wet z.1 * ((s.old v).target z - s.hotRead v z)

def weight (X) := ramp (1/2) 1 (s.mark X)

/-- Adjusted reading we ask for. -/
def target : Family K :=
  fun v z => s.E v z + s.weight z.1 * s.diff v z

def area (r : ℝ) : Set K4 :=
  {X | upper ((2-r)/4) (s.mark X)}

def stage : Prism.Stage := ⟨s.y, s.group, s.k, s.P, s.target, s.area, s.map⟩

structure Sound : Prop where
  warm : Reel s.w (Prism.pay s.y) s.k s.warm
  hot : Reel s.w (Prism.pay s.y) s.k s.hot
  near (v x) : x ∈ fullBand → Price (Prism.start s.y) (s.hot v x - s.warm v x)
  works : Works s.w s.old
  tiny {z} : z ∈ band → z.1 ∈ s.zone → ∀ v, Price s.cash ((s.old v).S z)
  wide {X} : X ∈ s.zone → disc s.w X ⊆ s.zone
  wet : Tint s.w s.wet
  mark : Tint s.w s.mark
  outside {X} : X ∉ s.zone → s.wet X = 1 ∧ s.mark X = 0

theorem weight_one {X} (h : s.mark X = 1) : s.weight X = 1 :=
  ramp_one (by norm_num) (by rw [h, map_one])

theorem support {X} (h : s.weight X ≠ 0) : X ∈ s.area 0 := by
  have lt : K.real (1/2) < s.mark X :=
    lt_of_not_ge (fun e => h (ramp_zero (by norm_num) e))
  exact fun _ e => (K.real_strictMono (lt_of_lt_of_eq e (by norm_num))).le.trans lt.le

theorem booked {r X} (hr : r ≤ 1) (h : X ∈ s.area r) : s.mark X ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le
    (by rw [← map_zero K.real]; exact K.real_strictMono (by norm_num))
    (h (1/8) (by linarith only [hr])))

theorem area_mono : Monotone s.area :=
  fun _ _ h _ hx _ e => hx _ (e.trans_le (by gcongr))

theorem off {v z} (e : z.1 ∉ s.area 0) : s.target v z = s.E v z := by
  rw [target, not_ne_iff.mp (mt s.support e), zero_mul, add_zero]

theorem rates : 0 ≤ s.w ∧ s.w ≤ 10*s.w ∧ 10*s.w ≤ s.room ∧
    2*(10*s.w) < s.cash ∧ Prism.start s.y ≤ s.cash - 3*(10*s.w) ∧
    100*s.room ≤ Prism.pay s.y := by
  xpay s.y.pos []

theorem ten : s.w ≤ 10*s.w := s.rates.2.1
theorem margin : s.w ≤ s.room := s.ten.trans s.rates.2.2.1

namespace Sound
variable {s} (h : s.Sound)
include h

theorem weight [ArcTheory] [ElemTheory] : Tint s.w s.weight := h.mark.ramp _ _

theorem area_disc [ArcTheory] {r X} (hx : X ∈ s.area r) :
    disc s.room X ⊆ s.area r :=
  fun _ e => upper.move hx (mem_disc.mp (h.mark.disc _ (disc_anti s.margin e)))

theorem into_zone {r X} (hr : r ≤ 1) (hx : X ∈ s.area r) : X ∈ s.zone := by
  by_contra e
  exact s.booked hr hx (h.outside e).2

theorem reel : Reel s.w (Prism.pay s.y) s.k s.P :=
  h.warm.blend h.hot h.wet

theorem sheet_tiny {z} (hz : z ∈ band) (hx : z.1 ∈ s.zone) (v) :
    Price s.cash ((s.sheet v).S z) :=
  zero_add s.cash ▸ (h.wet.price z.1).mul (h.tiny hz hx v)

theorem shift (v) : Paid s.cash ((s.sheet v).S - (s.old v).S) := by
  intro z hz
  by_cases e : z.1 ∈ s.zone
  · exact (h.sheet_tiny hz e v).sub (h.tiny hz e v)
  change Price _ (s.wet z.1 * _ - _)
  rw [(h.outside e).1, one_mul, sub_self]
  exact Price.zero

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory] [Theory]

theorem sheet : Works (10*s.w) s.sheet := by
  have a := h.works.mono s.ten
  have b := h.wet.mono s.ten
  exact ⟨b.joint a.mix, b.blend h.warm.joint a.graph,
    a.shiftSafe (b.joint a.mix) h.shift s.rates.2.2.2.1⟩

theorem joint [ArcTheory] [ElemTheory] : Joint (10*s.w) s.target := by
  have e : Joint (10*s.w) s.E := h.reel.joint
  have d : Joint (10*s.w) s.diff :=
    (h.sheet.target.sub e).sub ((h.wet.mono s.ten).joint
      ((h.works.target.mono s.ten).sub h.hot.joint))
  exact e.add ((h.weight.mono s.ten).joint d)

end Sound

theorem diff_eq (v z) :
    s.diff v z = ((s.sheet v).target z - (s.sheet v).H z) -
      s.wet z.1 * ((s.old v).target z - (s.old v).H z) +
      (dye (s.wet z.1) (s.warmRead v z) (s.hotRead v z) - s.E v z) := by
  simp only [diff, sheet, dye, smul_eq_mul]
  ring

-- Typical application of `local_price` with one plate trivial.

omit [Request] [Design] [Forecast] in
private theorem error [Theory] {w e : ℝ} {p : Plate K} {z}
    (hp : Valid w p) (he : 2*w < e) (hz : z ∈ band)
    (h : ∀ x ∈ disc w z, Price e (p.S x)) :
    Price (e - 3*w) (p.target z - p.H z) := by
  have r := (Valid.zero hp.mix.nonneg).read
  have hs := band_subset_slit hz
  obtain ⟨hb, ht⟩ := r.still hs (Filter.Eventually.of_forall fun _ => rfl)
  have a := r.local_price hp hz he
  rw [Prod.ext ((r.ofDst_fst z).trans (congrArg _ hb)) (r.ofDst_snd hs), ht, hb] at a
  change (∀ x ∈ disc w z, Price e (p.S x - 0)) →
    Price _ (p.target z - 0 - (p.H z - 0)) at a
  simp only [sub_zero] at a
  exact a h

namespace Sound

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]
  {s} (h : s.Sound)
include h

/-- Last term in the discrepancy: expensive whenever the two inputs agree expensively.
No ray restriction on this estimate. -/
theorem interpolate {v z q} (hz : z ∈ band)
    (hd : ∀ p, ExactPrice 0 p → Price q (s.hot v (z.1, p) - s.warm v (z.1, p))) :
    Price q (dye (s.wet z.1) (s.warmRead v z) (s.hotRead v z) - s.E v z) := by
  have bw := h.wet.price z.1
  have ha : Price q (s.hotRead v z - s.warmRead v z) :=
    (h.hot.lens v).compare (h.warm.lens v) hz hd
  have hb : Price q (s.E v z - s.warmRead v z) :=
    (h.reel.lens v).compare (h.warm.lens v) hz fun p hp =>
      dye_near bw (by rw [sub_self]; exact Price.zero) (hd p hp)
  exact dye_near bw hb.sub_symm (ha.sub_trans hb.sub_symm)

variable [Theory]

theorem price_diff {v z} (hz : z ∈ band) (hx : z.1 ∈ s.zone) :
    Price (Prism.start s.y) (s.diff v z) := by
  obtain ⟨he, hpay, -⟩ := s.rates.2.2.2
  have hw := s.rates.1.trans s.ten
  have wide {y : Pt K} (hy : y ∈ disc (10*s.w) z) :=
    h.wide hx (disc_anti s.ten hy.fst)
  rw [diff_eq]
  refine Price.add ?_ (h.interpolate hz fun p hp => h.near v _ hp)
  refine Price.sub ((error (h.sheet.valid v) he hz ?_).mono hpay) ?_
  · exact fun y hy => h.sheet_tiny (disc_subset_band hz hw hy) (wide hy) v
  · have g := error ((h.works.mono s.ten).valid v) he hz fun y hy =>
      h.tiny (disc_subset_band hz hw hy) (wide hy) v
    simpa only [zero_add] using (h.wet.price _).mul (g.mono hpay)

theorem residual [ArcTheory] [ElemTheory] (v) :
    Paid (Prism.start s.y) (s.target v - s.E v) := by
  intro z hz
  rw [Pi.sub_apply, target, add_sub_cancel_left]
  by_cases e : s.weight z.1 = 0
  · rw [e, zero_mul]
    exact Price.zero
  · have hx := h.into_zone zero_le_one (s.support e)
    simpa only [zero_add] using (h.weight.price z.1).mul (h.price_diff (v := v) hz hx)

end Sound

/-! ## Reading the adjustment

A case rule to compare the adjustment with the surrogately combined plate.
* Left end: sheet still, blend is warm.
* Right end: sheet agrees with old plate.
* Plateau in the marker: full subtraction.
* When off the focus, both plates may be still and both input
  Hamiltonians may agree to high price.
-/

inductive Case (v : K) (z : Pt K) (p : ℝ) : Prop
  | left : s.wet z.1 = 0 → (s.sheet v).target z = (s.sheet v).H z → Case v z p
  | right : s.wet z.1 = 1 → (s.sheet v).target z = (s.old v).target z → Case v z p
  | one : s.mark z.1 = 1 → Case v z p
  | quiet : (s.sheet v).target z = (s.sheet v).H z →
      (s.old v).target z = (s.old v).H z →
      (∀ ξ, ExactPrice 0 ξ → Price p (s.hot v (z.1, ξ) - s.warm v (z.1, ξ))) →
      Case v z p

theorem target_gap (v z) :
    (s.sheet v).target z - s.target v z = (1-s.weight z.1) * s.diff v z +
      s.wet z.1 * ((s.old v).target z - s.hotRead v z) := by
  rw [target, sub_mul, one_mul, sub_add_eq_add_sub, diff, sub_add_cancel, sub_add_eq_sub_sub]

theorem Sound.transfer [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]
    [ArcTheory] [ElemTheory] {s : Stamp} (h : s.Sound) {v z p} (hz : z ∈ band)
    (hold : Price p ((s.old v).target z - s.hotRead v z))
    (hs : s.Case v z p) :
    Price p ((s.sheet v).target z - s.target v z) := by
  rw [target_gap]
  apply Price.add _ (zero_add p ▸ (h.wet.price z.1).mul hold)
  by_cases e : s.mark z.1 = 1
  · rw [s.weight_one e, sub_self, zero_mul]
    exact Price.zero
  rw [← zero_add p]
  apply (Price.one.sub (h.weight.price _)).mul
  rw [s.diff_eq]
  cases hs with
  | one he => exact (e he).elim
  | left hw ht =>
    rw [hw, ht, sub_self, zero_mul, sub_self, dye_zero, zero_add]
    exact (h.warm.lens v).compare (h.reel.lens v) hz fun ξ _ => by
      simp only [P, hw, dye_zero, sub_self]
      exact Price.zero
  | right hw ht =>
    have hh : (s.sheet v).H z = (s.old v).H z := by simp [Stamp.sheet, hw]
    rw [hw, ht, hh, one_mul, sub_self, dye_one, zero_add]
    exact (h.hot.lens v).compare (h.reel.lens v) hz fun ξ _ => by
      simp only [P, hw, dye_one, sub_self]
      exact Price.zero
  | quiet hs ho hd =>
    rw [hs, ho, sub_self, sub_self, mul_zero, sub_self, zero_add]
    exact h.interpolate hz hd

/-! ## Stage ready with covariance data -/

open scoped Matrix

structure Site : Prop where
  group : s.group.Good s.room
  map : UniformZ s.room s.map
  jacobian (X) : Price (-s.room) (Prism.jac s.map X)
  det {X} : s.mark X ≠ 0 → (Prism.jac s.map X).det ≠ 0
  inverse {X} : s.mark X ≠ 0 → Price (-s.room) (Prism.jac s.map X)⁻¹
  deck {v v' t θ} : s.group.Jump v v' t θ → ∀ X, s.map (Prism.X t θ X) = s.map X + Pi.single 0 t

structure Rhythmic : Prop where
  mark (t θ X) : s.mark (Prism.X t θ X) = s.mark X
  k : Prism.Deck s.group s.k
  P {v v' t θ} : s.group.Jump v v' t θ → ∀ X p, ExactPrice 0 p →
    s.P v' (Prism.X t θ X, Prism.M θ *ᵥ p) = s.P v (X, p)
  target {v v' t θ} : s.group.Jump v v' t θ →
    Like t θ (s.target v) (s.target v')

variable [ArcTheory] [ElemTheory] {s}

theorem Sound.bump (h : s.Sound) (rh : s.Rhythmic) {r r' : ℝ} (hr : r < r') :
    ∃ η, s.stage.Bump r r' η := by
  obtain ⟨b, hb, hc⟩ := exists_between (show (2-r')/4 < (2-r)/4 by gcongr)
  have ht := h.mark.ramp ((2-r')/4) b
  refine ⟨_, (ht.mono s.margin).toUniformZ, ?_, ?_, ?_, ?_⟩
  · exact fun _ => (ht.price _).mono (neg_nonpos.mpr (s.rates.1.trans s.margin))
  · intro X e
    refine ramp_zero hb (le_of_not_gt fun he => e ?_)
    exact fun _ ha => ((K.real_strictMono ha).trans he).le
  · exact fun e => ramp_one hb (e b hc)
  · intro _ _ t θ _ X
    exact congrArg _ (rh.mark _ _ _)

theorem Sound.ready [Theory] [ShellTheory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory]
    (h : s.Sound) (a : s.Site) (rh : s.Rhythmic) :
    s.stage.Ready where
  group := a.group
  film := (h.reel.mono s.margin le_rfl s.rates.2.2.2.2.2).toFilm
  dilate v c x p hc hp := h.reel.dil v (x, p) hp c hc
  joint := h.joint.mono s.rates.2.2.1
  residual := h.residual
  off _ hx := s.off hx
  deck_g := rh.k
  deck_P := rh.P
  deck_target := rh.target
  area_mono := s.area_mono.monotoneOn _
  area_disc _ hx := h.area_disc hx
  bump _ hr _ := h.bump rh hr
  map := a.map
  jacobian := a.jacobian
  det hx := a.det (s.booked le_rfl hx)
  jacobian_inv hx := a.inverse (s.booked le_rfl hx)
  deck_map := a.deck

end Stamp

end

/-!
# 2. Designing the optical target on the chamber side

Here we combine Hamiltonians accommodating the chamber probes.
The outcome is a jet (`Bat` target). In particular we have no
need to cut with a graph from a canonical change on the slowly
varying fee schedule of those probes. We can cut squared
Hamiltonians directly, which take the analytic probes of the
varying schedule; later, only after reading graphs and only on
restricted ray sets, we account for the canonical change.

Included here: probe calculations, symmetries, inclination for
the resulting jet, comparing at all spectator settings, corrections
by quadratic symbols.
-/

section

open ZoomCalc T.Glide G E E.Ark Plate
open scoped ComplexConjugate Matrix

variable [Zoom]

abbrev Sketch := Sky → FullFn K

variable [Request] [Design] [Forecast]

namespace Etch

variable (i : Issue)

abbrev grant := Prism.pay i.y.year
abbrev cheap := Prism.width i.y.year

abbrev spot (u) := i.ann.pocketChart u
abbrev active (d) := Wx.active i.y d

def jet (F : Sketch) : Bat.Goal i :=
  fun a u => note i.y i.ann u (atPoint (F a) (spot i u))

abbrev pages : Set (Sky × K4 × K4) :=
  {q | Plain i.y q.2.2}

/-- Active probe through the track. -/
def Test (d : Wx.Roof i.y) (a : K → Sky) (u : K → K4) : Prop :=
  Set.MapsTo u delta (Bat.track i) ∧ ∃ s ∈ active i d, Wx.Probe i.ann s a u

structure Ink (d : Wx.Roof i.y) (F : Sketch) : Prop where
  beat {r} : Beat .entered i.y.time i.h.mz r → ∀ a X p, Plain i.y p →
    F (r+a) (X, p) = F a (X, p)
  shift {r : Sky} : r 2 = 0 → ∀ a X p, Plain i.y p →
    F (r+a) (X, p) = F a (r.turn.pos X, r.turn.m *ᵥ p)
  lifts : LiftsOn (Function.uncurry F) (pages i)
  arc {a u} : Test i d a u → ∀ p, Arc p →
    (∀ t ∈ delta, Slant i.y i.ann (u t) (p t)) →
    Arc (fun t => F (a t) (spot i (u t), p t))

/-- Tone at each spectator, stated in real terms. -/
def Vivid (F : Sketch) : Prop :=
  ∀ a, ∀ u ∈ Bat.track i, ∀ p, Plain i.y p →
    Price (grant i) (F a (spot i u, p) - quadForm (i.ann.gCart (spot i u)) p)

/-- A few geometric conditions for etching. -/
structure Glass (d : Wx.Roof i.y) : Prop where
  setting {u} : u ∈ Bat.track i → Setting i.ann u
  lifts : LiftsOn (spot i) (Bat.track i)
  mer_lifts : LiftsOn (fun u => Geo.mer i.ann u false) (Bat.track i)
  arc {a u} : Test i d a u → Arc (spot i ∘ u) ∧
    Set.MapsTo (spot i ∘ u) delta (disc (cheap i) (spot i (u 0)))
  mer_arc {a u} : Test i d a u → Arc (fun t => Geo.mer i.ann (u t) false)
  const {u} : u ∈ Bat.track i → ∀ a, Test i d (fun _ => a) (fun _ => u)
  mer {u u'} (r : Sky) : u ∈ Bat.track i → u' ∈ Bat.track i →
    r.turn.pos (spot i u) = spot i u' →
    r.turn.mᵀ * Geo.mer i.ann u' false = Geo.mer i.ann u false

theorem rates : step i.y ≤ grant i ∧
    grant i ≤ Prism.fee i.y.year - 6 * pitchCost i.y := by
  xpay i.y.pos []

variable {i} {d : Wx.Roof i.y} {F F' : Sketch}

theorem Vivid.tone (h : Vivid i F) {u} (hu : u ∈ Bat.track i) (a) :
    Tone i.y i.ann u (atPoint (F a) (spot i u)) (grant i) := by
  intro p hp
  rw [atPoint, ← KC.ofK_sub]
  exact (h a u hu p hp).ofK

section Jets
variable (g : Glass i d)
include g

theorem tilt [ArcTheory] (h : Ink i d F) (k : Vivid i F)
    {u} (hu : u ∈ Bat.track i) (a) :
    Tilt i.y i.ann u (atPoint (F a) (spot i u)) :=
  (k.tone hu a).tilt (g.setting hu) (rates i).1 (fun _ _ => by simp [atPoint])
    (fun p hp hs => (h.arc (g.const hu a) p hp hs).ofK)

variable [RootTheorem]

theorem jet_congr {u a a'} (hu : u ∈ Bat.track i)
    (he : ∀ p, Plain i.y p → F a (spot i u, p) = F' a' (spot i u, p)) :
    jet i F a u = jet i F' a' u :=
  note_congr (g.setting hu) fun p hp => congrArg _ (he p hp)

theorem jet_beat (h : Ink i d F) {r u}
    (hu : u ∈ Bat.track i) (hr : Beat .entered i.y.time i.h.mz r) (a) :
    jet i F (r+a) u = jet i F a u :=
  jet_congr g hu (h.beat hr a _)

theorem jet_shift (h : Ink i d F) {r : Sky} {u u'}
    (hu : u ∈ Bat.track i) (hu' : u' ∈ Bat.track i)
    (hr : r 2 = 0) (he : r.turn.pos (spot i u) = spot i u') (a) :
    jet i F (r+a) u = jet i F a u' :=
  note_change (g.setting hu) (g.setting hu') (g.mer r hu hu' he)
    fun p hp _ => by rw [atPoint, h.shift hr a _ p hp, he]; rfl

theorem jet_real (F : Sketch) {u} (hu : u ∈ Bat.track i) (a s) :
    conj (jet i F a u s) = jet i F a u s := by
  have e : (jet i F a u s).im = 0 :=
    RealOn.im_note (fun _ _ => by simp [atPoint]) (g.setting hu) s
  ext <;> simp [e]

theorem jet_price (h : Vivid i F) (h' : Vivid i F') {u a b}
    (hu : u ∈ Bat.track i)
    (he : ∀ p, Plain i.y p → Price b (F a (spot i u, p) - F' a (spot i u, p))) :
    Price (b - Ark.cut i.y) (jet i F a u - jet i F' a u) :=
  ((h.tone hu a).pair (h'.tone hu a) (g.setting hu) (rates i).1 fun p hp =>
    by rw [atPoint, atPoint, ← KC.ofK_sub]; exact (he p hp).ofK).1

theorem jet_lifts (h : Ink i d F) :
    LiftsOn (Function.uncurry (jet i F)) (Set.univ ×ˢ Bat.track i) := by
  apply note_liftsOn (fun _ h => g.setting h.2)
  · exact g.mer_lifts.comp LiftsOn.id.snd (fun _ h => h.2)
  · intro p hp he
    exact (h.lifts.comp (.pair LiftsOn.id.fst
      (.pair (g.lifts.comp LiftsOn.id.snd (fun _ h => h.2)) hp))
      (fun x hx => he x hx)).ofK

theorem jet_arc [ArcTheory] (h : Ink i d F) {a u} (hu : Test i d a u) :
    Arc (fun t => jet i F (a t) (u t)) :=
  note_arc (fun _ ht => g.setting (hu.1 ht)) (g.mer_arc hu)
    fun p hp he => (h.arc hu p hp he).ofK

end Jets

/-! ## Overpainting -/

theorem Ink.add (h : Ink i d F) (h' : Ink i d F') :
    Ink i d (F + F') where
  beat hr a X p hp := congrArg₂ (· + ·) (h.beat hr a X p hp) (h'.beat hr a X p hp)
  shift hr a X p hp := congrArg₂ (· + ·) (h.shift hr a X p hp) (h'.shift hr a X p hp)
  lifts := h.lifts.add h'.lifts
  arc hu p hp hs := (h.arc hu p hp hs).add (h'.arc hu p hp hs)

theorem Vivid.add (h : Vivid i F)
    (h' : ∀ a X p, Plain i.y p → Price (grant i) (F' a (X, p))) :
    Vivid i (F + F') := by
  intro a u hu p hp
  rw [Pi.add_apply, Pi.add_apply, add_sub_right_comm]
  exact (h a u hu p hp).add (h' a _ p hp)

def blend (c : K4 → K) (F F' : Sketch) : Sketch :=
  fun a z => dye (c z.1) (F a z) (F' a z)

theorem Vivid.blend {c : K4 → K} (h : Vivid i F) (h' : Vivid i F')
    (hc : ∀ X, Price 0 (c X)) :
    Vivid i (blend c F F') :=
  fun a u hu p hp => dye_near (hc _) (h a u hu p hp) (h' a u hu p hp)

theorem Ink.blend {c : K4 → K} (g : Glass i d) (h : Ink i d F) (h' : Ink i d F')
    (hc : Tint (cheap i) c) (he : ∀ (r : Sky) X, c (r.turn.pos X) = c X) :
    Ink i d (blend c F F') where
  beat hr a X p hp := congrArg₂ (dye _) (h.beat hr a X p hp) (h'.beat hr a X p hp)
  shift hr a X p hp := by
    rw [Etch.blend, Etch.blend, h.shift hr a X p hp, h'.shift hr a X p hp, he]
  lifts := h.lifts.add ((hc.lifts.comp LiftsOn.id.snd.fst (Set.mapsTo_univ ..)).mul
    (h'.lifts.sub h.lifts))
  arc hu p hp hs := (h.arc hu p hp hs).add (((hc.hol _) (g.arc hu).1 (g.arc hu).2).mul
    ((h'.arc hu p hp hs).sub (h.arc hu p hp hs)))

/-! ## Corrections by quadratic symbols -/

abbrev Coeff := K → K4 → Rotate.RM

def blot (L : Coeff) : Sketch :=
  fun a z => Prism.symbol (L (a 2)) (a.turn.pos z.1, a.turn.m *ᵥ z.2)

omit [Request] [Design] [Forecast] in
theorem blot_rest (L : Coeff) (v) :
    blot L (.rest v) = Prism.symbol (L v) := by
  funext z
  simp [blot]

/-- Further geometry specifically for correction symbols: the active
probe seen in the shifted coordinates still stays within the cheap
width, and the varying rotation has the necessary regularity. -/
structure Shine (i : Issue) (d : Wx.Roof i.y) : Prop where
  price (a : Sky) : Price 0 a.turn.m
  lifts : Lifts (fun a : Sky => a.turn.m)
  window {a u} : Test i d a u →
    let q := fun t => (a t 2, (a t).turn.pos (spot i (u t)))
    Arc q ∧ Set.MapsTo q delta (disc (cheap i) (q 0)) ∧ Arc (fun t => (a t).turn.m)

omit [Request] [Design] [Forecast] in
theorem symbol_turn (φ : Rotate.Iso) {f g : K4 → Rotate.RM} {X}
    (h : g (φ.pos X) = φ.m * f X * φ.mᵀ) (p) :
    Prism.symbol g (φ.pos X, φ.m *ᵥ p) = Prism.symbol f (X, p) := by
  rw [Prism.symbol, Prism.symbol, h, Matrix.mulVec_mulVec, Matrix.mul_assoc (φ.m * _),
    φ.orth, Matrix.mul_one, ← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, φ.orth, Matrix.one_mulVec, dotProduct_comm]

omit [Request] [Design] [Forecast] in
private theorem dots {A R : Type} [Reps A R] {S : Set A} {f g : A → K4}
    (hf : LiftsOn f S) (hg : LiftsOn g S) :
    LiftsOn (fun x => f x ⬝ᵥ g x) S :=
  LiftsOn.sum fun j _ => (hf.apply j).mul (hg.apply j)

theorem Shine.ink {L} (g : Shine i d)
    (h : UniformZ (cheap i) (Function.uncurry L))
    (hb : ∀ r, Beat .entered i.y.time i.h.mz r → ∀ v X,
      L (r 2+v) (r.turn.pos X) = r.turn.m * L v X * r.turn.mᵀ) :
    Ink i d (blot L) where
  beat {r} hr a X p _ := by
    rw [blot, Pi.add_apply, add_comm r a, Sky.turn_add, Rotate.Iso.pos_trans,
      Rotate.Iso.m_trans, ← Matrix.mulVec_mulVec]
    exact symbol_turn _ (hb r hr _ _) _
  shift hr a X p _ := by
    rw [blot, blot, Pi.add_apply, Sky.turn_add, Rotate.Iso.pos_trans,
      Rotate.Iso.m_trans, ← Matrix.mulVec_mulVec, hr, zero_add]
  lifts := by
    have m := g.lifts.comp (LiftsOn.id (U := pages i)).fst (Set.mapsTo_univ ..)
    have a : LiftsOn (fun q => q.1.turn.a) (pages i) := by
      apply LiftsOn.pi
      intro j
      fin_cases j
      · exact LiftsOn.id.fst.apply 0
      all_goals exact LiftsOn.const 0
    have b := h.lifts.comp ((LiftsOn.id.fst.apply 2).pair ((m.mulVec LiftsOn.id.snd.fst).add a))
      (Set.mapsTo_univ ..)
    have p := m.mulVec LiftsOn.id.snd.snd
    exact dots p (b.mulVec p)
  arc hu _ hp _ := by
    obtain ⟨a, b, c⟩ := g.window hu
    have l := h.hol _ a b
    have p := c.mulVecZ hp
    exact p.dotZ (l.mulVecZ p)

theorem Shine.price_blot (g : Shine i d) {L : Coeff} {q} (hf : ∀ v X, Price q (L v X))
    (a X p) (hp : Plain i.y p) :
    Price (q - 6 * pitchCost i.y) (blot L a (X, p)) := by
  have hv := (g.price a).mulVec hp.1
  rw [show q - 6 * pitchCost i.y =
    (0 + -3 * pitchCost i.y) + (q + (0 + -3 * pitchCost i.y)) by ring]
  exact hv.dotZ ((hf _ _).mulVec hv)

omit [Request] [Design] [Forecast] in
theorem lens_symbol {k w r H f} (g : Lens w r k H)
    (h : UniformZ w f) (hp : ∀ X, Price r (f X)) :
    Lens w r k (H + Prism.symbol f) := by
  apply g.add
  · exact fun z _ => Hol.id.snd.dotZ
      (((h.hol z.1).comp Hol.id.fst (fun _ hy => hy.fst)).mulVecZ Hol.id.snd)
  · exact dots LiftsOn.id.snd ((h.lifts.comp LiftsOn.id.fst
      (Set.mapsTo_univ ..)).mulVec LiftsOn.id.snd)
  · intro z hz
    have hv := (show ExactPrice 0 z.2 from hz).price
    rw [← add_zero r, ← zero_add (r+0)]
    exact hv.dotZ ((hp _).mulVec hv)
  · intro z _ c _
    rw [Prism.symbol, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, pow_two, ← mul_assoc]
    rfl

/-! ## From prices at a slice to all spectators -/

theorem Shine.plain (g : Shine i d) {p} (hp : Plain i.y p) (a : Sky) :
    Plain i.y (a.turn.m *ᵥ p) := by
  refine ⟨zero_add (-3 * pitchCost i.y) ▸ (g.price a).mulVec hp.1, ?_⟩
  rintro ⟨q, hq, h⟩
  apply hp.2
  refine ⟨q, hq, ?_⟩
  simpa only [Matrix.mulVec_mulVec, a.turn.orth, Matrix.one_mulVec, zero_add]
    using (g.price a).transposeZ.mulVec h

theorem Shine.unmat (g : Shine i d) {M q} (h : Price q M) (a : Sky) :
    Price q (a.turn.unmat M) := by
  have e : Price 0 a.turn.mc :=
    price_matrix_iff.mpr fun j k => (price_matrix_iff.mp (g.price a) j k).ofK
  simpa only [zero_add, add_zero, Rotate.Iso.unmat] using (e.transposeZ.matMul h).matMul e

omit [Request] [Design] [Forecast] in
theorem deputize (a : Sky) : ∃ (r : Sky) (v : K), r 2 = 0 ∧ a = r + Sky.rest v :=
  ⟨a - Sky.rest (a 2), a 2, sub_self _, (sub_add_cancel _ _).symm⟩

/-- Price test at a slice for both earnings conditions on a target.
`F` represents the Hamiltonian giving the actual jet `J`,
`F'` the Hamiltonian giving the goal. -/
theorem dim [RootTheorem] (g : Glass i d) (g' : Shine i d)
    (h : Ink i d F) (h' : Ink i d F')
    (k : Vivid i F) (k' : Vivid i F') {b : Bat i} {U : Set K4} {vac : Sky → MF} {J : Bat.Goal i} {q r : ℝ}
    (actual : ∀ a, ∀ u ∈ Bat.track i, J a u = jet i F a u)
    (goal : ∀ a, ∀ u ∈ Bat.track i, b.j a u = jet i F' a u)
    (shift : ∀ c : Sky, c 2 = 0 → ∀ a, vac (c+a) = c.turn.pull (vac a))
    (inv : ∀ c : Sky, Set.MapsTo c.turn.pos U U)
    (track : ∀ u ∈ i.ann.pocketBand, spot i u ∈ U → u ∈ Bat.track i)
    (gap : q ≤ r - Ark.cut i.y)
    (he : ∀ v, ∀ X ∈ U, Price q (vac (.rest v) X) ∧
      ∀ p, Plain i.y p → Price r (F (.rest v) (X, p) - F' (.rest v) (X, p))) :
    b.Dim vac J U q where
  vac a _ hX := by
    obtain ⟨c, v, hc, rfl⟩ := deputize a
    rw [shift c hc]
    exact g'.unmat (he v _ (inv c hX)).1 c
  optic a _ hu hX := by
    have ht := track _ hu hX
    rw [actual a _ ht, goal a _ ht]
    refine (jet_price g k k' ht ?_).mono gap
    intro p hp
    obtain ⟨c, v, hc, rfl⟩ := deputize a
    rw [h.shift hc _ _ p hp, h'.shift hc _ _ p hp]
    exact (he v _ (inv c hX)).2 _ (g'.plain hp c)

end Etch

/-! ## Splicing the corresponding input metrics -/

def tintBed (c : K4 → K) (h g : Sky → MF) : Sky → MF :=
  fun a X => dye (c X) (h a X) (g a X)

theorem tintBed_fit {i z f h g c}
    (a : Bat.Fit i z f h) (b : Bat.Fit i z f g)
    (d : Tint (Etch.cheap i) c) (e : ∀ (r : Sky) X, c (r.turn.pos X) = c X) :
    Bat.Fit i z f (tintBed c h g) where
  joint := by
    refine ⟨a.joint.lifts.add
      ((d.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)).smul
        (b.joint.lifts.sub a.joint.lifts)), fun x => ?_⟩
    exact (a.joint.hol x).add
      (((d.hol x.2).comp Hol.id.snd (fun _ hy => disc_anti (by xpay i.y.pos []) hy.snd)).smul
        ((b.joint.hol x).sub (a.joint.hol x)))
  price s := price_pi_iff.mpr fun X =>
    dye_near (d.price X) (price_pi_iff.mp (a.price s) X) (price_pi_iff.mp (b.price s) X)
  real s X j k := by simp [tintBed, dye, Algebra.smul_def (A := KC), a.real, b.real]
  symm s X := (a.symm s X).add (((b.symm s X).sub (a.symm s X)).smul _)
  beat hr s := by funext X; simp only [tintBed, a.beat hr, b.beat hr]
  shift hr s := by
    funext X
    rw [tintBed, a.shift hr, b.shift hr]
    simp only [tintBed, dye, Rotate.Iso.pull, Rotate.Iso.unmat, e, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]

omit [Request] [Design] [Forecast] in
theorem tintBed_test {b u h g c}
    (a : Wx.Test b u h) (a' : Wx.Test b u g) (d : Wx.Test b u (fun _ => c)) :
    Wx.Test b u (tintBed c h g) :=
  fun _ hs _ _ hp =>
    (a hs hp).add ((d hs hp).smul ((a' hs hp).sub (a hs hp)))

end

/-!
# 3. Playing the exit peel

The optical peel at the exit of the GE aperture. Here are ingredients
for completing the join from the information in `Candle`.
We only need high accuracy on a scan cone, not uniformly on
momentum space.

We use effectively a cutoff on the peel generator. It is easier to
apply `PeelTheory` uncut and cut off only the **reduced** generator,
since this keeps the bracket calculations localized there. We can work
schematically:

1. fit the plate target at the endpoint of the graph homotopy,
2. carry, going backwards, with a cutoff:
   only ask for error transport inside a region where the cutoff has
   germ one; in other regions use separate, mostly exact comparisons.
-/

section

open ZoomCalc Plate Prize

variable [Zoom]

/-! ## Cutting a generator -/

def cut (c : K4 → K) (G : Family K) (s : K) (z : Pt K) := c z.1 * G s z

theorem Tint.cut_stream {w m c} {G : Family K}
    (h : Tint w c) (k : Stream w m G) :
    Stream w m (cut c G) where
  conic s hs z hz a ha := by
    rw [cut, k.conic s hs hz ha, mul_left_comm]; rfl
  hol x hx := ((h.hol x.2.1).comp (.fst (.snd .id)) (fun _ hy => hy.snd.fst)).mul (k.hol x hx)
  lifts := (h.lifts.comp (.fst (.snd .id)) (Set.mapsTo_univ ..)).mul k.lifts
  paid s hs z hz := zero_add m ▸ (h.price z.1).mul (k.paid s hs z hz)

theorem cut_error {c : K4 → K} {z : Pt K}
    (h : ∀ᶠ y in nhdsZ z, c y.1 = 1) (E G : Family K) (s : K) :
    error E (cut c G) s z = error E G s z := by
  have e : cut c G s =ᶠ[nhdsZ z] G s := h.mono fun y hy => by rw [cut, hy, one_mul]
  unfold error drift
  rw [difZ_congr e]

variable [Request] [Design] [Forecast]

/-- Setting for the exit peel. -/
structure Play where
  i : G.Issue
  z : Slip
  b : Bat i
  k : BedFn K
  L : FullFn K
  t : Candle

namespace Play

variable (p : Play)

abbrev w := Candle.width p.i

abbrev fin := Candle.finish p.i

abbrev cash := p.i.y.f * p.i.y.page.v 216

abbrev pay := p.i.y.f * p.i.y.page.v 231.5

abbrev wage := p.i.y.f * p.i.y.page.v 231

def base : Family K := fun _ => N p.k

def energy : Family K := Plate.energy p.base p.t.H

def gen : Family K := generator p.base p.t.H p.t.G

def run (c : K4 → K) (P : Plate K) : Plate K := P.carry (cut c p.gen) 1 0

structure Good : Prop extends p.t.Emitted p.b p.z p.k p.L where
  healthy (X) : Healthy (p.k X)
  body : UniformZ p.w p.k

structure Finance : Prop where
  w_pos : 0 < p.w
  fin_pos : 0 < p.fin
  cash : 100 * p.w ≤ p.cash
  gap : 100 * p.w ≤ p.fin
  pay : 100 * p.fin ≤ p.pay
  wage : p.wage ≤ p.pay - 10*p.fin
  slack : 2*p.fin < p.wage

theorem finance : p.Finance := by
  suffices 0 < p.w ∧ 0 < p.fin ∧ 100*p.w ≤ p.cash ∧ 100*p.w ≤ p.fin ∧
      100*p.fin ≤ p.pay ∧ p.wage ≤ p.pay - 10*p.fin ∧ 2*p.fin < p.wage by
    rcases this with ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, b, c, d, e, f, g⟩
  xpay p.i.y.pos []

namespace Good
variable {p} (h : p.Good)
include h

theorem lens {s} (hs : Price 0 s) : Lens p.w p.cash p.k (p.t.H s) where
  width_pos := p.finance.w_pos
  pay := p.finance.cash
  healthy := h.healthy
  body := h.body
  hol x hx := (h.H_hol (s, x) ⟨hs, hx⟩).comp ((Hol.const s).pair .id) fun _ hy => by
    rw [disc_prod]; exact ⟨mem_disc_self, hy⟩
  lifts := h.H_lifts.comp ((LiftsOn.const s).pair .id) (fun _ hy => ⟨hs, hy⟩)
  price := h.H_price s hs
  dil := h.H_dil s hs

theorem lens_P : Lens p.w p.cash p.k p.t.P where
  width_pos := p.finance.w_pos
  pay := p.finance.cash
  healthy := h.healthy
  body := h.body
  hol := h.P_hol
  lifts := h.P_lifts
  price := h.P_price
  dil := h.P_dil

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory]

theorem peels : Peels p.w p.pay p.base p.t.H p.t.G := by
  have j := (h.lens Price.zero).reel.toFilm.joint_N
  exact {
    shell := fun _ hs => (h.lens hs).toFrame.shell
    hol_N := fun x hx => j.hol x hx.2
    lifts_N := j.lifts.mono (fun _ hx => hx.2)
    hol_H := h.H_hol
    lifts_H := h.H_lifts
    hol_J := h.G_hol
    lifts_J := h.G_lifts
    price := h.G_price
    euler_H := fun s hs => (h.H_dil s hs).central
    euler_J := fun s hs _ hx => by simpa using (h.G_dil s hs).euler hx }

section
variable [PeelTheory]

theorem reduced : Reduced p.w p.pay p.base p.t.H p.t.G := Plate.reduced h.peels

theorem stream_energy : Stream (100*p.w) 0 p.energy :=
  h.reduced.stream_energy

theorem stream_gen : Stream (100*p.w) p.pay p.gen :=
  h.reduced.stream_generator

theorem carried [CarryTheory] {c P} (hc : Tint p.fin c) (hP : Valid p.fin P) :
    Carried p.fin p.pay P (cut c p.gen) 1 :=
  Plate.carried p.finance.fin_pos p.finance.pay hP
    (hc.cut_stream (h.stream_gen.mono p.finance.gap le_rfl)) Price.one

variable [ShellTheory]

theorem error_cut {c : K4 → K} {s z}
    (hs : Price 0 s) (hz : z ∈ sphere) (hb : z ∈ band)
    (hc : ∀ᶠ y in nhdsZ z, c y.1 = 1)
    (hx : z.1 ∈ Candle.court p.i) (hp : 0.00001 ≤ |Hall.pPhi z.1 z.2|) :
    Price (10*p.z.year.P 2) (error p.energy (cut c p.gen) s z) := by
  rw [cut_error hc]
  apply (h.reduced.error_iff hs hb).mpr
  apply h.error s hs z.1 hx z.2 hz hp
  rw [neg_add_eq_sub]
  exact ((h.lens hs).high_read hb).sub_symm

theorem quiet_gen {s z} (hs : Price 0 s) (hz : z ∈ band)
    (hx : Fuzzy (1e-16 * p.i.d.Ldiam) (p.i.h.level z.1))
    (hq : ¬ p.i.d.Admit p.i.ann 610 z.1 ∨ Fuzzy (10 * p.i.d.W) (p.i.h.level z.1)) :
    p.gen s z = 0 := by
  rw [gen, h.reduced.on_band hs hz]
  exact h.toEmitted.quiet _ hs _ ((h.lens hs).band_read hz) hx hq

end

variable [ShellTheory]

theorem end_price {z} (hz : z ∈ band) (hx : z.1 ∈ Candle.court p.i) :
    Price (10*p.z.year.P 2) (p.energy 1 z - Prize.read p.k p.t.P z) := by
  apply h.lens_P.toFrame.compare (h.lens Price.one).toFrame hz
    (by rw [sub_self]; exact High.zero)
  obtain ⟨a, _, hd⟩ := h.tax _ (h.lens_P.band_read hz) hx
  rwa [h.lens_P.zero hz, mul_zero, sub_zero] at hd

omit [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory] in
theorem frame : Frame p.w p.cash p.k p.L where
  width_pos := p.finance.w_pos
  pay := p.finance.cash
  healthy := h.healthy
  body := h.body
  hol x hx := ((h.lens Price.zero).hol x hx).congr fun y hy => by
    apply h.start
    have e := (show ExactPrice 0 x.2 from hx).add
      ((mem_disc.mp hy.snd).mono p.finance.w_pos.le)
    rw [add_comm, sub_add_cancel] at e
    exact e
  lifts := (h.lens Price.zero).lifts.congr h.start
  price x hx := by rw [← h.start hx]; exact (h.lens Price.zero).price x hx

theorem start_read {z} (hz : z ∈ band) :
    Prize.read p.k p.L z = p.energy 0 z := by
  have f := (h.lens Price.zero).toFrame
  refine eq_of_price fun _ => f.compare h.frame hz (by rw [sub_self]; exact High.zero) ?_
  rw [← h.start (f.band_read hz), f.zero hz]
  exact Price.zero

variable [PeelTheory] [CarryTheory]

/-- Rule for using an endpoint fit over a scan. `P` is the plate before
the carry and `e` the desired price (one can vary the price by employing
this rule reward-by-reward). The `band` hypothesis on top of
sphere membership is deliberately redundant. -/
theorem run_price {c P e z} (hc : Tint p.fin c) (hP : Valid p.fin P)
    (he : e ≤ 10*p.z.year.P 2)
    (hz : z ∈ sphere)
    (region : ∀ y ∈ sphere ∩ disc p.fin z, y ∈ band ∧ y.1 ∈ Candle.court p.i ∧
      0.00001 ≤ |Hall.pPhi y.1 y.2| ∧ (∀ᶠ x in nhdsZ y, c x.1 = 1))
    (fit : ∀ y ∈ sphere ∩ disc p.fin z, Price e (P.target y - p.energy 1 y)) :
    Price e ((p.run c P).target z - Prize.read p.k p.L z) := by
  have hz' : z ∈ sphere ∩ disc p.fin z := ⟨hz, mem_disc_self⟩
  rw [h.start_read (region z hz').1]
  have pay : p.fin ≤ p.pay - 10*p.fin := by
    linarith only [p.finance.pay, p.finance.fin_pos]
  refine (h.carried hc hP).fits_sphere Price.zero hz p.finance.fin_pos.le pay
    h.stream_energy ?_ fit z hz'
  intro _ hs y hy
  obtain ⟨hb, hx, hp, e'⟩ := region y hy
  exact (h.error_cut hs hy.1 hb e' hx hp).mono he

end Good
end Play

end

/-!
# 4. Deck transformations

Peel generators, targets and blends respect rotations and time shifts.
-/

open ZoomCalc Plate Prize Peel
open scoped Matrix

variable [Zoom]

/-! ## Axial masks -/

def Level (η : K4 → K) : Prop :=
  ∀ t θ X, η (Prism.X t θ X) = η X

theorem Level.rigid {η} (h : Level η) (t θ z) : η (rigid t θ z).1 = η z.1 := by
  rw [rigid_fst]
  exact h _ _ _

section
variable {η : K4 → K} {t θ : K} {f f' g g' : Fn K}

theorem Level.mask (h : Level η) (a : Like t θ f f') :
    Like t θ (fun z => η z.1 * f z) (fun z => η z.1 * f' z) := by
  intro z hz
  simp only [h.rigid, a z hz]

theorem Level.blend (h : Level η) (a : Like t θ f f') (b : Like t θ g g') :
    Like t θ (fun z => dye (η z.1) (f z) (g z)) (fun z => dye (η z.1) (f' z) (g' z)) := by
  intro z hz
  simp only [h.rigid, a z hz, b z hz]

theorem Level.blend4 {F F' G G' : FullFn K} (h : Level η)
    (a : Like4 t θ F F') (b : Like4 t θ G G') :
    Like4 t θ (fun z => dye (η z.1) (F z) (G z)) (fun z => dye (η z.1) (F' z) (G' z)) := by
  intro z hz
  have e : η (rigid4 t θ z).1 = η z.1 := h _ _ _
  simp only [e, a z hz, b z hz]

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]
  {w r w' r' : ℝ} {k k' : BedFn K} {H H' : FullFn K}

theorem Lens.like (h : Lens w r k H) (h' : Lens w' r' k' H')
    (hb : Pushes t θ k k') (a : Like4 t θ H H') :
    Like t θ (Prize.read k H) (Prize.read k' H') :=
  like_of_band h.conic h'.conic (fun _ => a.read_band hb)

-- Local variant on slit, no global symmetry needed.

theorem Lens.rigid (h : Lens w r k H) (h' : Lens w' r' k' H')
    {z} (hz : z ∈ slit)
    (hb : k' (Prism.X t θ z.1) = Prism.M θ * k z.1 * (Prism.M θ)ᵀ)
    (a : ∀ p, ExactPrice 0 p → H' (rigid4 t θ (z.1, p)) = H (z.1, p)) :
    Prize.read k' H' (Plate.rigid t θ z) = Prize.read k H z := by
  have e := read_rigid (t := t) (θ := θ) (g := k) (g' := k') (z := snapUnit z) hb a
    (snapUnit_mem_band hz)
  rw [← zoom_snapUnit hz, Plate.rigid_zoom, h.conic (snapUnit_mem_slit hz) (len_pos hz),
    h'.conic (rigid_mem_slit _ _ (snapUnit_mem_slit hz)) (len_pos hz), e]

end

/-! ## Cheap join covariance -/

namespace Stamp

variable [Request] [Design] [Forecast] (s : Stamp)

structure Repeated : Prop where
  wet : Level s.wet
  mark : Level s.mark
  k : Prism.Deck s.group s.k
  warm {v v' t θ} : s.group.Jump v v' t θ → Like4 t θ (s.warm v) (s.warm v')
  hot {v v' t θ} : s.group.Jump v v' t θ → Like4 t θ (s.hot v) (s.hot v')
  old {v v' t θ} : s.group.Jump v v' t θ → Alike t θ (s.old v) (s.old v')

variable {s} [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]

theorem Sound.alike (h : s.Sound) (r : s.Repeated) {v v' t θ} (j : s.group.Jump v v' t θ) :
    Alike t θ (s.sheet v) (s.sheet v') :=
  have o := r.old j
  ⟨r.wet.mask o.mix,
    r.wet.blend ((h.warm.lens v).like (h.warm.lens v') (r.k j) (r.warm j)) o.graph⟩

theorem Sound.rhythmic [Theory] (h : s.Sound) (r : s.Repeated) : s.Rhythmic where
  mark := r.mark
  k := r.k
  P j x p hp := r.wet.blend4 (r.warm j) (r.hot j) (x, p) hp
  target {v v' t θ} j := by
    have eE : Like t θ (s.E v) (s.E v') :=
      (h.reel.lens v).like (h.reel.lens v') (r.k j) (r.wet.blend4 (r.warm j) (r.hot j))
    have eHot : Like t θ (s.hotRead v) (s.hotRead v') :=
      (h.hot.lens v).like (h.hot.lens v') (r.k j) (r.hot j)
    have eOld := (h.works.valid v).read.equiv (h.works.valid v') (r.old j)
    have eSh := (h.sheet.valid v).read.equiv (h.sheet.valid v') (h.alike r j)
    intro z hz
    simp only [target, Stamp.weight, diff, eE z hz, eHot z hz, eOld z hz, eSh z hz, r.wet.rigid,
      r.mark.rigid]

end Stamp

/-! ## Exit peel covariance -/

namespace Play

variable [Request] [Design] [Forecast] (p : Play)

def Repeats (a : Sky) : Prop :=
  Beat .merged p.i.y.time p.i.h.mz a ∧ Pushes (a 0) (a 1) p.k p.k

variable {p} {a : Sky}

namespace Good
variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]
  (h : p.Good) (r : p.Repeats a)
include h r

theorem like_energy {s} (hs : Price 0 s) : Like (a 0) (a 1) (p.energy s) (p.energy s) :=
  (h.lens hs).like (h.lens hs) r.2 (h.H_periods s hs a r.1)

variable [PeelTheory]

theorem like_gen {s} (hs : Price 0 s) : Like (a 0) (a 1) (p.gen s) (p.gen s) := by
  have c : Conic (p.gen s) := h.stream_gen.conic s hs
  apply like_of_band c c
  intro z hz
  have e : p.energy s (rigid (a 0) (a 1) z) = p.energy s z :=
    h.like_energy r hs z (band_subset_slit hz)
  have g {y} (hy : y ∈ band) : p.gen s y = p.t.G s (hang y (-p.energy s y)) :=
    h.reduced.on_band hs hy
  rw [g hz, g (rigid_mem_band _ _ hz), e, hang_rigid]
  exact h.G_periods s hs a r.1 (Plate.shell (p.energy s) z) ((h.lens hs).band_read hz)

theorem alike_run [CarryTheory] {c P} (hc : Tint p.fin c) (lc : Level c)
    (hP : Valid p.fin P) (lP : Alike (a 0) (a 1) P P) :
    Alike (a 0) (a 1) (p.run c P) (p.run c P) := by
  have stream := hc.cut_stream (h.stream_gen.mono p.finance.gap le_rfl)
  exact ⟨carry_equiv p.finance.fin_pos p.finance.pay Price.one Price.zero hP hP stream stream
    lP.mix (fun _ hs => lc.mask (h.like_gen r hs)), lP.graph⟩

end Good
end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join
