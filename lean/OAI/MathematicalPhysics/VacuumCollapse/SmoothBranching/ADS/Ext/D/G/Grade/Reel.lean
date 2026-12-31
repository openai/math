module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Using the chord albums and reaching Cartesian coordinates

Here is how to use the G palettes across the whole chamber,
with their different scopes and roofs. Compare `Scene` for mask
geometry and `Album` for one band.

We take an album for each band; the stance of a correction is
given by a common roof number for all bands. At one Band and Seat,
occupation is full illumination with an appropriate crest bound.

We also set up the translation deck of the arena (to preserve axial
symmetries as well as descend through the pocket covering).

Finally we give an export mechanism for arena outputs. Given a
quantity in pocket coordinates that's well behaved in the window,
transforms compatibly with that deck, and has appropriate interior
support, put it on Cartesian space by choosing a pocket representative
on the scan and zeroing elsewhere. This makes it globally available
there for active Wx tests and for lifting to representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open scoped XPay
open ZoomCalc Geo T.Glide Play Set

variable [Request] [Design] [Forecast] [Zoom]

/-- Family of albums used together. -/
structure Reel (y : Slip) where
  p : Band y.page → Picture
  a : (i : Band y.page) → (p i).Album

def number (u : Beat) : ℝ := 1 + 0.2 * u

omit [Request] [Design] [Forecast] [Zoom] in
theorem number_mono : StrictMono number := by
  intro u v h; unfold number; gcongr

omit [Request] [Design] [Forecast] [Zoom] in
theorem number_bounds (u : Beat) : number u ∈ Icc (1 : ℝ) 1.2 := by
  unfold number
  constructor <;> linarith only [u.property.1, u.property.2]

abbrev Deck := Sky → Sky → Pt → Prop

namespace Reel

variable {y : Slip} (R : Reel y)

def down (r : ℝ) : Wx.Roof y :=
  fun i => (R.a i).Under r

@[reducible]
def studio (b : Ann K) (deck : Deck) : Studio y where
  b := b
  deck := deck
  diam i := (R.p i).diam
  down u := R.down (number u)

variable [Camera]

def SeatAt (r : ℝ) (i : Band y.page) (k : Seat) (x : Pt) : Prop :=
  let c := (R.a i).coil k
  ∃ z, c.wing.chart.pos z = x ∧ c.wing.chart.light z = 1 ∧
    c.wing.canvas z = 1 ∧ c.wing.shine z.1 = 1 ∧
    c.crest z.1 ∈ Icc 0.01 (K.real r)

def occupied (b : Ann K) : Studio.Occupancy y :=
  fun u i k q => R.SeatAt (number u) i k (b.pocketChart q)

structure Aligned (b : Ann K) : Prop where
  valid (i) : (R.p i).toPattern.Valid
  album (i) : (R.a i).Valid
  fee (i) : (R.p i).fee = ink y i
  ann (i) : (R.p i).b = b
  dial (i) : (R.p i).d = y.nextDial

end Reel

section
omit [Request] [Design] [Forecast]

open Geo.Canopy
variable {p : Pattern} {g : Comb} {Y x : K} {u : Beat}

private theorem under (hp : p.Valid) (h : Roof p g) (Y) (u) :
    ∃ k ∈ Icc (K.real 0.9 * p.diam) (K.real 1.2 * p.diam),
      ∀ x, Under p g (number u) Y x ↔ Fuzzy x k := by
  let k := K.real (number u) * p.diam - nick p g Y
  have b : k ∈ Icc (K.real 0.9 * p.diam) (K.real 1.2 * p.diam) := by
    have a := mul_le_mul_of_nonneg_right (K.real_strictMono.monotone (number_bounds u).1) hp.diam_pos.le
    have d := mul_le_mul_of_nonneg_right (K.real_strictMono.monotone (number_bounds u).2) hp.diam_pos.le
    unfold k
    norm_num [map_ofNat] at a d ⊢
    constructor <;> linarith only [a, d, hp.diam_pos, (h.nick_range Y).1, (h.nick_range Y).2]
  refine ⟨k, b, fun x => ?_⟩
  have kp := lt_of_lt_of_le (mul_pos (kpos (by norm_num)) hp.diam_pos) b.1
  rw [Under, ← Lap.le_sub_iff]
  change Lap p.diam x k ↔ Lap k x k
  constructor <;> intro e <;> refine e.change ?_ (by norm_num : (0:ℝ)<2)
  all_goals
    obtain ⟨bl, br⟩ := b
    rw [abs_of_pos kp, abs_of_pos hp.diam_pos]
    norm_num [map_ofNat] at bl br ⊢
    linarith only [bl, br, hp.diam_pos]

private theorem steady (hp : p.Valid) (h : Roof p g) {z s}
    (hx : Under p g (number u) Y x)
    (hy : High p.fee (z-Y)) (hs : High (2*p.fee) (s-x)) :
    Under p g (number u) z s := by
  have high : High (2*p.fee) (s-x+10*p.ℓ*|z-Y|) := by
    refine hs.add ?_
    simpa [two_mul] using ((Price.ofNat 10).mul hp.length.price).mul_high hy.abs
  refine h.nudge hx ?_
  intro r hr
  have b := (show Size _ p.diam from ⟨hp.diam_pos, hp.diam⟩).scale hr
  have d := (le_abs_self _).trans (high.abs_lt b.exactp.low).le
  rw [abs_of_pos b.pos] at d
  rw [abs_of_pos hp.diam_pos]
  linarith only [d]

end
namespace Reel.Aligned

open Studio Geo.Canopy

variable [Camera] {y : Slip} {R : Reel y} {b : Ann K} {d : Deck}
variable (h : R.Aligned b)
include h

theorem good (ranges : Ranges y)
    (wy : ∀ z, disc (broad y) z ⊆ (R.studio b d).sky z)
    (deck : ∀ {a c v}, d a c v → v 2 = 0 ∧ ∃ z, Turn z ∧ v 3 = b.a * z) :
    (R.studio b d).Good where
  toRanges := ranges
  wy := wy
  deck_note := deck
  pos i := (h.valid i).diam_pos
  price i := by rw [← h.fee i]; exact (h.valid i).diam
  small {u i Y _} f := by
    obtain ⟨_, k, c⟩ := under (h.valid i) (h.album i).roof Y u
    exact (c _).2 (f.trans_right k.1)
  big {u i Y _} f := by
    obtain ⟨_, k, c⟩ := under (h.valid i) (h.album i).roof Y u
    exact ((c _).1 f).trans_right k.2
  enlarge {_ _ i _ _} uv := (h.album i).roof.mono (number_mono.monotone uv)
  lower {u i Y _ _} f f' := by
    obtain ⟨_, _, c⟩ := under (h.valid i) (h.album i).roof Y u
    exact (c _).2 (f'.trans ((c _).1 f))
  stable {_ i _ _ _ _} f := by rw [← h.fee i]; exact steady (h.valid i) (h.album i).roof f

omit h [Request] [Design] [Forecast] [Camera] in
theorem paid {x : K} (hr : x ∈ Icc (0 : K) 1) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_of_nonneg hr.1, abs_one]; exact hr.2)

def filter {i : Band y.page} {f} (t : Tints (R.p i).toPattern f) (k : Seat)
    (h : R.Aligned b) : FilterGlass (R.studio b d) (ink y i) where
  val := f k
  lifts := (t.uniform k).lifts
  hol := by rw [← h.fee i]; exact (t.uniform k).hol
  pay z := paid (t.range k z)
  turn z {_} hv := by simpa only [h.ann i] using t.turn k z hv

theorem occupied {u i k p z}
    (c : (R.a i).Covers k p z) (crest : ((R.a i).coil k).crest z.1 ∈
      Icc 0.01 (K.real (number u))) : R.occupied b u i k p :=
  ⟨z, by rw [← h.ann i]; exact c.pos, c.light, c.canvas, c.shine, crest⟩

theorem coverage (g : (R.studio b d).Good)
    (vis : ∀ a ∈ Icc (550:ℝ) 960, ∀ r ∈ Icc (550:ℝ) 960, r < a →
      ∃ m : FilterGlass (R.studio b d) y.nextDialPrices.Δ,
        (∀ p, (R.studio b d).ap a p → m.val (p 3) = 1) ∧
        (∀ p, m.val (p 3) ≠ 0 → (R.studio b d).ap r p)) :
    (R.studio b d).Coverage (R.occupied b) where
  aperture := vis
  shutter i {u v} uv := by
    have t := (h.album i).screen (number_mono uv)
    refine ⟨⟨_, t.lifts, ?_, fun (z, x) => paid (t.range z x), ?_, fun _ => t.one,
        fun _ hn => by_contra fun hf => hn (t.zero hf)⟩⟩
    · rw [← h.fee i]; exact t.hol
    · intro z x _ w; simpa only [Function.uncurry, h.ann i] using t.turn z x w
  sectors i {u v} uv := by
    have n := (h.album i).high (sub_pos.mpr (number_mono uv))
    have m := (h.album i).low
    refine ⟨fun k => h.filter n.tints k, fun k => h.filter m.tints k, ?_⟩
    intro p hp ha
    have e : (R.p i).d.Ap (R.p i).b 860 (p 3) := by
      rw [h.dial i, h.ann i, ← map_ofNat K.real 860]
      exact g.ap_mono ha ((by norm_num : (860:ℝ) ≤ 920).trans (alpha_low v))
    refine ⟨n.tints.sum e, m.tints.sum e, ?_, ?_⟩
    · intro k nk small down
      have q := (Fuzzy.coeff_lt small (h.valid i).diam_pos
        (by norm_num : (0.05:ℝ) < 0.08)).le
      obtain ⟨z, c, l, r⟩ := n.cover nk _ (number_bounds u) p .rfl
        (by convert q using 2; norm_num [map_ofNat]) down
      exact h.occupied c ⟨le_trans (by norm_num) l, by simpa using r⟩
    · intro k nk small
      have s := (h.valid i).diam_pos
      have q := (Fuzzy.lt_coeff small s (by norm_num : (0.5:ℝ) < 0.7)).le
      have l : -0.02 * (R.p i).diam ≤ p 2 :=
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) s.le).trans (g.ray hp).pos.le
      obtain ⟨z, c, ⟨kl, kr⟩, _⟩ := m.cover nk p .rfl
        ⟨l, by convert q using 2; norm_num [map_ofNat]⟩
      refine h.occupied c ⟨kl, kr.trans ?_⟩
      exact le_trans (by norm_num) (K.real_strictMono.monotone (number_bounds v).1)

end Reel.Aligned

/-! ## Prices -/

variable (y : Slip)

theorem ranges : Ranges y := by
  have c42 : (0:ℝ) < c 42 := by xpay []
  have t : Size y.nextDialPrices.W (top y) := by
    have e : Size y.nextDialPrices.W y.nextDial.W := ⟨mon_pos _, .mon _⟩
    simpa [map_ofNat] using
      ((e.scale (div_pos c42 (by norm_num : (0:ℝ) < 2))).scale (by norm_num : (0:ℝ) < 2))
  have l : Size (2*y.nextDialPrices.δ) y.nextDial.Ldiam := by
    have e : ExactPrice y.nextDialPrices.δ y.nextDial.δ := .mon _
    have s : Size _ (y.nextDial.δ * y.nextDial.δ) := ⟨mul_pos (mon_pos _) (mon_pos _), e.mul e⟩
    have r := s.scale (by norm_num : (0:ℝ) < 1e-14)
    unfold Dial.Ldiam Dial.Odiam
    rw [sq, two_mul]
    norm_num [map_ofNat] at r ⊢
    exact r
  refine ⟨?_, t.pos, l.pos, t.exactp, l.exactp, .mon _, mon_pos _, ?_, ?_, ?_, ?_⟩
  · xpay y.pos []
  · change _ = Depth.W y.x
    rw [ink, Band.scale_zero]
    apply le_antisymm <;> xpay y.pos []
  · rw [ink', Band.scope_last]; rfl
  · change y.f * D.Dial.room y.page < _
    rw [ink, Band.scale_zero]
    xpay y.pos []
  · rw [ink', Band.scope_zero]
    xpay y.pos []

variable {y} {r : ℝ}

section
omit [Request] [Design] [Forecast]

private theorem posLow {x : K} (h : Pos r x) : Low r x := by
  simpa using (ExactPrice.real (by norm_num : (1:ℝ) ≠ 0)).low.div h.inv (inv_ne_zero h.pos.ne')

theorem band_of_high {b : Ann K} (h : b.Regular r) {p : Pt} (hp : High r (p 2)) :
    p ∈ b.pocketBand := by
  have hi : High 0 (p 2/b.a) := by simpa using hp.div (posLow h.a)
  have e : Low 0 (K.real (1/2) * b.wide) := by
    simpa using (ExactPrice.real (by norm_num : (1:ℝ)/2 ≠ 0)).low.mul (posLow h.wide)
  have a := hi.abs_lt e
  rw [abs_of_pos (mul_pos (kpos (by norm_num)) h.wide.pos)] at a
  norm_num [map_ofNat] at a
  change |b.pdag + p 2/b.a - b.p₀| < b.wide
  rw [add_sub_right_comm, add_comm]
  apply (abs_add_le _ _).trans_lt
  linarith only [a, h.pdag, h.quiet_small, h.near_small, h.wide.pos]

private theorem rates {b : Ann K} (h : b.Regular r) :
    Low 0 b.red ∧ Low (2*r) b.pocketUnit := by
  constructor
  · rw [h.red]
    simpa [map_ofNat] using
      (ExactPrice.real (by norm_num : (3:ℝ) ≠ 0)).low.sqrt (kpos (by norm_num)).le
  · simpa [Spine.pocketUnit, two_mul] using (posLow h.len).div h.a.val h.a.pos.ne'

end

namespace Studio
variable {s : Studio y}

theorem wing (h : s.b.Regular r) (small : 4*r ≤ y.nextDialPrices.W)
    (z : Sky) : disc (broad y) z ⊆ s.sky z := by
  have R := ranges y
  have wid : Wx.activeTime y + y.nextDialPrices.δ ≤ broad y :=
    (add_le_add (R.fogT 0) le_rfl).trans (R.broad_fog 0)
  obtain ⟨lr, lu⟩ := rates h
  intro z' d
  change High _ (z'-z) at d
  refine ⟨(((d.apply 0).div lr).div lu).mono ?_,
    (((d.apply 1).mul_price (Price.ofNat 3)).div lu).mono ?_,
    (d.apply 2).mono ?_⟩
  all_goals linarith only [small, wid, R.wδ, h.width]

theorem height (small : 4*r ≤ y.nextDialPrices.W)
    {p} (hp : p ∈ s.zone) : High r (p 2) := by
  have R := ranges y
  refine hp.1.2.high (R.level hp.1).pos.le (R.tall.price.high ?_)
  linarith only [small, R.ink0, R.ink_pos 0]

theorem prep (h : s.b.Regular r) (small : 4*r ≤ y.nextDialPrices.W)
    (per : ∀ {a b v}, s.deck a b v → ∀ p ∈ s.zone, s.b.gPocket (p+v) = s.b.gPocket p) :
    s.Prep r where
  geometry := h
  ball p hp q hq := band_of_high h (by
    have hi := height small hp
    have e : High r (q 2-p 2) := High.apply (show High r (q-p) from hq) 2
    simpa using e.add hi)
  small := small
  cost := by
    refine (show r ≤ y.nextDialPrices.W by linarith only [small, h.width]).trans ?_
    change Depth.W y.x ≤ _
    rw [fee, ink', Band.scope_zero, show (1e8:ℝ) = 100000000 by norm_num]
    xpay y.pos []
  per := per
  close hp _ := Window.mink_of_high h hp

end Studio

/-! ## Pocket frame shifts -/

open Rotate
open scoped Matrix

section
omit [Request] [Design] [Forecast]

/-- A pocket translation compatible with the given Cartesian motion. -/
structure Spin (b : Ann K) (φ : Iso) (v : Pt) : Prop where
  depth : v 2 = 0
  turn : ∃ z, Turn z ∧ v 3 = b.a * z
  pos {p} : p ∈ b.pocketBand → b.pocketChart (p+v) = φ.pos (b.pocketChart p)
  jac {p} : p ∈ b.pocketBand →
    T.Glide.jac b.pocketChart (p+v) = φ.m * T.Glide.jac b.pocketChart p
  axis {p} : p ∈ b.pocketBand → ∀ neg, mer b (p+v) neg = φ.m * mer b p neg
  pocket {p} : p ∈ b.pocketBand → b.gPocket (p+v) = b.gPocket p

namespace Spin

variable {b : Ann K} {φ : Iso} {p q v : Pt}

private theorem band_iff (d : v 2 = 0) : p+v ∈ b.pocketBand ↔ p ∈ b.pocketBand := by
  simp [Ann.pocketBand, d]

theorem band (s : Spin b φ v) : p+v ∈ b.pocketBand ↔ p ∈ b.pocketBand :=
  band_iff s.depth

private theorem jacobian (h : b.Regular r)
    (e : Mer.N b q = φ.m * Mer.N b p) :
    T.Glide.jac b.pocketChart q = φ.m * T.Glide.jac b.pocketChart p := by
  unfold Mer.N at e
  rw [Matrix.mul_smul] at e
  exact smul_right_injective _ (inv_ne_zero h.pocketUnit_pos.ne') e

theorem rotate [PocketTheory] [StaffTheory] (h : b.Regular r) (t z : K) :
    Spin b (Iso.az (t*b.pocketUnit*b.red) (z*b.pocketUnit/3)) ![t, z, 0, 0] := by
  have line := StaffTheory.line h
  have rot (t z : K) : (Iso.az t z).m = AxK.rotM z := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨rfl, ⟨0, ?_, by rw [mul_zero]; rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [Turn, zero_div]; exact .zero
  · intro p hp
    have e : b.pocket (p + ![t, z, 0, 0]) =
        slide (t*b.pocketUnit*b.red) (z*b.pocketUnit/3) (b.pocket p) := by
      ext i; fin_cases i <;> simp [Ann.pocket, slide] <;> ring
    have m : b.pocket p ∈ b.band := hp
    change b.chart (b.pocket _) = _
    rw [e, h.chart_slide m, Iso.pos_az]
    ext i; fin_cases i <;> rfl
  · intro p hp
    apply jacobian h
    rw [rot]
    exact (line.bars hp).slide t z
  · intro p hp neg
    rw [rot]
    exact (line.staff hp neg).slide t z
  · intro p hp
    exact h.pocket_slide hp t z

theorem exists_rotate [PocketTheory] [StaffTheory] (h : b.Regular r) (t z : K) :
    ∃ v, Spin b (Iso.az t z) v := by
  have rd := (rates h).1.ne_zero
  have pu := h.pocketUnit_pos.ne'
  have s := rotate h (t/b.red/b.pocketUnit) (z*3/b.pocketUnit)
  rw [div_mul_cancel₀ _ pu, div_mul_cancel₀ _ rd, div_mul_cancel₀ _ pu,
    mul_div_cancel_right₀ _ (by norm_num)] at s
  exact ⟨_, s⟩

/-- Two representations of a Cartesian point. -/
theorem fiber [StaffTheory] (h : b.Regular r) (hp : p ∈ b.pocketBand)
    (hq : q ∈ b.pocketBand) (e : b.pocketChart q = b.pocketChart p) :
    Spin b Iso.ident (q-p) := by
  have line := StaffTheory.line h
  have k := (h.chart_eq (q := b.pocket q) (r := b.pocket p) hq hp).mp e
  have d : q 2 = p 2 :=
    (Door.level_chart h hq).symm.trans (by rw [e, Door.level_chart h hp])
  have depth : (q-p) 2 = 0 := sub_eq_zero.mpr d
  have bd {x} := (band_iff (p:=x) (b:=b) depth).mpr
  have pos {x : Pt} (hx : x ∈ b.pocketBand) : b.pocketChart (x+(q-p)) = b.pocketChart x := by
    apply (h.chart_eq (q := b.pocket _) (r := b.pocket _) (bd hx) hx).mpr
    convert k using 1
    ext i; fin_cases i <;> simp [Ann.pocket, d] <;> ring
  refine ⟨depth, ⟨_, k.2.2.2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change q 3 - p 3 = b.a * (q 3/b.a - p 3/b.a)
    rw [← sub_div, mul_div_cancel₀ _ h.a.pos.ne']
  · intro x hx; rw [pos hx, Iso.pos_ident]
  · intro x hx
    apply jacobian h
    rw [Iso.m_ident, one_mul]
    exact (line.bars (bd hx)).deck hx (pos hx)
  · intro x hx neg
    rw [Iso.m_ident, one_mul]
    exact (line.staff (bd hx) neg).deck hx (pos hx)
  · intro x hx
    rw [← (line.bars (bd hx)).basis, (line.bars (bd hx)).deck hx (pos hx),
      pos hx, (line.bars hx).basis]

end Spin

/-- Pocket deck for Cartesian dances: the lifts by **all**
compatible pocket translations. -/
def deck (b : Ann K) (D : Sky → Sky → Iso → Prop) : Deck :=
  fun a a' v => ∃ φ, D a a' φ ∧ Spin b φ v

end

def Reel.still (R : Reel y) (b : Ann K) (D : Sky → Sky → Iso → Prop) :=
  R.studio b (deck b D)

/-! ## Application -/

abbrev Dance := Sky → Sky → Iso → Prop

structure Beats (D : Dance) : Prop where
  same (a) : D a a Iso.ident
  az {a c φ} : D a c φ → ∃ t z, φ = Iso.az t z

namespace Studio

structure Ready (s : Studio y) (D : Dance) (r : ℝ) : Prop extends s.Good, Beats D where
  prep : s.Prep r
  cheap : 1000000*r ≤ y.nextDialPrices.W
  step : s.deck = Grade.deck s.b D
  room : s.spanAt 0 1.3 < top y
  lit : ∃ occ, s.Coverage occ

end Studio

open Studio
variable {D : Dance}

/-- Simplified setup for all the arena and metric geometry, given
aligned albums with room, an aperture kit, and the translation deck. -/
theorem Reel.Aligned.ready [Camera] {b : Ann K} {R : Reel y} (h : R.Aligned b)
    (hr : b.Regular r) (e : 1000000*r ≤ y.nextDialPrices.W) (beats : Beats D)
    (room : (R.still b D).spanAt 0 1.3 < top y)
    (vis : ∀ a ∈ Icc (550:ℝ) 960, ∀ n ∈ Icc (550:ℝ) 960, n < a →
      ∃ m : FilterGlass (R.still b D) y.nextDialPrices.Δ,
        (∀ p, (R.still b D).ap a p → m.val (p 3) = 1) ∧
        (∀ p, m.val (p 3) ≠ 0 → (R.still b D).ap n p)) :
    (R.still b D).Ready D r ∧ (R.still b D).Coverage (R.occupied b) := by
  let s := R.still b D

  have small : 4*r ≤ y.nextDialPrices.W := by linarith only [hr.width, e]
  have good : s.Good := h.good (ranges y) (wing hr small) (by
    rintro a b' v ⟨φ, -, sp⟩
    exact ⟨sp.depth, sp.turn⟩)
  have prep : s.Prep r := Studio.prep hr small (by
    rintro a b' v ⟨φ, -, sp⟩ p hp
    exact sp.pocket (band_of_high hr (height small hp)))
  have cv := h.coverage good vis
  exact ⟨⟨good, beats, prep, e, rfl, room, _, cv⟩, cv⟩

def scan (y : Slip) (b : Ann K) : Set Pt :=
  {x | b.level x ∈ floorZone y ∧ y.nextDial.Admit b (K.real 550) x}

namespace Studio.Ready

variable {s : Studio y} (h : s.Ready D r) {p q : Pt} {x : Pt}
include h

theorem regular : s.b.Regular r := h.prep.geometry

theorem band (hp : p ∈ s.zone) : p ∈ s.b.pocketBand := h.prep.band hp

theorem scan_iff (hp : p ∈ s.b.pocketBand) :
    s.b.pocketChart p ∈ scan y s.b ↔ p ∈ s.zone := by
  unfold scan
  rw [mem_ofPred_eq, Door.level_chart h.regular hp, Dial.admit_pocket h.regular hp]
  rfl

theorem sees (hp : p ∈ s.zone) : s.b.pocketChart p ∈ scan y s.b :=
  (h.scan_iff (h.band hp)).mpr hp

theorem level (hp : p ∈ s.zone) : s.b.level (s.b.pocketChart p) = p 2 :=
  Door.level_chart h.regular (h.band hp)

theorem represent (hx : x ∈ scan y s.b) : ∃ p ∈ s.zone, s.b.pocketChart p = x := by
  obtain ⟨p, hp, rfl⟩ := Door.exists_pocket h.regular (hx.2.tube h.regular)
  exact ⟨_, (h.scan_iff hp).mp hx, rfl⟩

variable {a c : Sky} {v : Pt}

theorem slide {φ} (d : D a c φ) (sp : Spin s.b φ v) : s.deck a c v := by
  rw [h.step]
  exact ⟨_, d, sp⟩

theorem spin (t : s.deck a c v) : ∃ φ, D a c φ ∧ Spin s.b φ v := by
  rwa [h.step] at t

theorem slide_exists [PocketTheory] [StaffTheory] {φ} (d : D a c φ) :
    ∃ v, s.deck a c v ∧ Spin s.b φ v := by
  obtain ⟨t, z, rfl⟩ := h.az d
  obtain ⟨v, sp⟩ := Spin.exists_rotate h.regular t z
  exact ⟨_, h.slide d sp, sp⟩

theorem turn_iff [PocketTheory] [StaffTheory] {φ} (d : D a c φ) :
    φ.pos x ∈ scan y s.b ↔ x ∈ scan y s.b := by
  obtain ⟨v, t, sp⟩ := h.slide_exists d
  constructor
  · intro hx
    obtain ⟨p, hp, e⟩ := h.represent hx
    have hq : p-v ∈ s.zone := (h.deck_zone t).mp (by simpa using hp)
    have m := sp.pos (h.band hq)
    rw [sub_add_cancel, e] at m
    have m' := congrArg φ.symm.pos m
    simp only [Iso.pos_symm_pos] at m'
    exact m'.symm ▸ h.sees hq
  · intro hx
    obtain ⟨p, hp, rfl⟩ := h.represent hx
    rw [← sp.pos (h.band hp)]
    exact h.sees ((h.deck_zone t).mpr hp)

omit h in
theorem depth_field {p : Pt} (hp : p 2 ∈ Wx.field y) :
    y.nextDialPrices.W ≤ Studio.depth y p := by
  have R := ranges y
  have z : Size y.nextDialPrices.W (2.5 * y.nextDial.Hdiam) := by
    have k := R.tallSize.scale (by norm_num : (0:ℝ)<1.25)
    convert k using 1
    norm_num [top, map_ofNat]; ring
  apply (Wx.le_kappa y).mpr
  exact ⟨R.wδ.le, by simpa using hp.price (abs_nonneg _) z.exactp.price⟩

variable {α : K → Sky} {P : K → Pt} {u : Beat} {i : Band y.page}

theorem probe_band (w : Wx.Probe s.b (s.scope u i) α P) {t} (ht : t ∈ delta) :
    P t ∈ s.b.pocketBand := by
  have eq := h.kappa_eq (p:=P 0) (u:=u) w.zone.2 (w.move ht)
  have small : r < y.nextDialPrices.W := by linarith only [h.cheap, h.ink0, h.ink_pos 0]
  exact band_of_high h.regular ((Wx.price_kappa _ _).high
    (small.trans_le ((depth_field w.zone.1).trans eq.ge)))

/- Sky × cart. -/

variable {X B : Type} [Arcs X] [Reps X B] {f g : Sky → Pt → X}

omit h in
private theorem skies (w : Wx.Probe s.b (s.scope u i) α P) :
    MapsTo α delta (s.sky (α 0)) :=
  fun _ ht => ⟨w.fair.time ht, w.fair.axis ht not_false, w.fair.pass ht⟩

/-- Send window-regular fields out to the requested poses. -/
theorem test_out [Zero X] (hf : (h.window u).free.Reg f)
    (agree : ∀ a, ∀ p ∈ s.b.pocketBand, g a (s.b.pocketChart p) = s.out f a p) :
    Wx.Test s.b (Wx.active y (s.down u)) g := by
  rintro _ ⟨i, rfl⟩ α P w
  have m := h.pose hf (α 0) (i:=i) (p:=P 0) (.inl w.zone.2)
  have z := m (w.fair.arc.pair w.arc) (fun _ ht => ⟨skies w ht, w.move ht⟩)
  exact z.congr fun _ ht => (agree _ _ (h.probe_band w ht)).symm

/-- To check window regularity before deck constraints. -/
theorem free_of_active
    (lift : LiftsOn (Function.uncurry f) (univ ×ˢ s.zone))
    (pose : ∀ ⦃i α P⦄, Wx.Probe s.b (s.scope u i) α P → MapsTo P delta s.zone →
      Arc (fun t => f (α t) (P t))) : (h.window u).free.Reg f := by
  refine ⟨lift, ?_, fun _ _ _ k => False.elim k⟩
  rintro _ ⟨p, hp, a, i, hi, rfl⟩ g hg hg'
  exact pose (h.probe hp hi hg.fst hg.snd (b:=a)
    (fun _ ht => (hg' ht).1) (fun _ ht => (hg' ht).2))
    (fun _ ht => h.patch_subset hp hi (hg' ht).2)

/-- Extension has lifts. -/
theorem lifts_out [Zero X] {v} (hf : (h.window u).free.Reg f) (loc : s.Local (s.edit u v) f) :
    Lifts (Function.uncurry (s.out f)) :=
  h.lit.elim fun _ c => h.lifts c h.room hf loc

end Studio.Ready

/-! ## Demand portability from the arena -/

namespace Studio
variable {s : Studio y}

open Classical in
/-- Cartesian form of an output from the arena. Outside the scan we
set it to zero. Uses choice of a pocket point, to be immaterial. -/
def cart (s : Studio y) {A : Type} [Zero A] (f : Sky → Pt → A) (a : Sky) (x : Pt) : A :=
  if hx : ∃ p ∈ s.zone, s.b.pocketChart p = x then f a hx.choose else 0

/-- Transformation law. We make no algebraic assumptions on `act`. -/
def Carries {A : Type} (act : Iso → A → A) (D : Dance) (f : Sky → Pt → A) : Prop :=
  ∀ ⦃a c φ⦄, D a c φ → ∀ x, f c (φ.pos x) = act φ (f a x)

namespace Ready
variable (h : s.Ready D r) {u v : Beat} {A B : Type} [Zero A]

include h

theorem outside {f : Sky → Pt → A} {x} (hx : x ∉ scan y s.b) (a) :
    s.cart f a x = 0 :=
  dite_eq_right (by rintro ⟨p, hp, rfl⟩; exact hx (h.sees hp))

theorem here {f : Sky → Pt → A}
    (deck : ∀ a, ∀ p ∈ s.zone, ∀ q ∈ s.zone,
      s.b.pocketChart p = s.b.pocketChart q → f a p = f a q)
    {p} (hp : p ∈ s.zone) (a) : s.cart f a (s.b.pocketChart p) = f a p := by
  have e := h.represent (h.sees hp)
  rw [cart, dite_eq_left e]
  exact deck a _ e.choose_spec.1 _ hp e.choose_spec.2

theorem narrow {x} (hx : x ∈ floorZone y) :
    |x| ≤ s.b.a*s.b.quiet/2 := by
  have hi : High (r+r) x := hx.2.high (h.toGood.level hx).pos.le <|
    h.tall.price.high (by linarith only [h.cheap, h.ink0, h.ink_pos 0])
  have lo : Low (r+r) (K.real (1/2)*(s.b.a*s.b.quiet)) := by
    simpa using (ExactPrice.real (by norm_num : (1:ℝ)/2 ≠ 0)).low.mul
      ((posLow h.regular.a).mul (posLow h.regular.quiet))
  have e := hi.abs_lt lo
  rw [abs_of_pos (mul_pos (kpos (by norm_num))
    (mul_pos h.regular.a.pos h.regular.quiet.pos))] at e
  norm_num [map_ofNat] at e
  linarith only [e]

theorem near_cart {x} (hx : x ∈ scan y s.b) : s.b.Near (s.b.pitch x) :=
  h.regular.quiet_near (Door.quiet h.regular (h.narrow hx.1))

theorem near {p} (hp : p ∈ s.zone) : s.b.Near (s.b.atDepth (p 2)) :=
  h.regular.quiet_near (Door.quiet h.regular (by
    rw [s.b.x_atDepth h.regular.a.pos.ne']
    exact h.narrow hp.1))

variable [Reps A B] {f : Sky → Pt → A}

private theorem cart_lifts [Locate]
    (lift : Lifts (Function.uncurry (s.out f)))
    (eq : ∀ a, ∀ p ∈ s.b.pocketBand, s.cart f a (s.b.pocketChart p) = s.out f a p) :
    Lifts (Function.uncurry (s.cart f)) := by
  have dist : Lifts (fun z : Sky × Pt => |s.b.pitch z.2 - s.b.p₀|) :=
    ((h.regular.pitch_lifts.comp (.snd .id) (fun _ _ => trivial)).sub (.const _)).abs
  refine LiftsOn.glue₂ (DetectOn.lt dist (.const s.b.wide))
    (DetectOn.lt (.const s.b.near) dist) ?_ ?_ ?_
  · intro z _
    exact or_iff_not_imp_right.mpr fun n =>
      (not_lt.mp n).trans_lt (by linarith only [h.regular.near_small, h.regular.near.pos])
  · have l : Lifts s.b.unpocket := by
      refine LiftsOn.pi ?_
      intro i
      unfold Ann.unpocket Ann.x
      simp only [div_eq_mul_inv]
      fin_cases i
      · exact .mul (.mul (.apply .id _) (.const _)) (.const _)
      · exact .mul (.mul (.apply .id _) (.const _)) (.const _)
      · exact .mul (.const _) (.sub (.apply .id _) (.const _))
      · exact .mul (.apply .id _) (.const _)
    have k : Lifts (fun z : Sky × Pt => s.out f z.1 (s.b.unpocket z.2)) :=
      LiftsOn.comp lift (.pair (.fst .id)
        (LiftsOn.comp l (.snd .id) (fun _ _ => trivial))) (fun _ _ => trivial)
    obtain ⟨m, hm⟩ := k
    obtain ⟨g, hg⟩ := Locate.reader h.regular.toRegular
    refine ⟨fun z => m (z.1, g z.2), ?_⟩
    rintro ⟨a, x⟩ hx z hz
    obtain ⟨q, hq, rfl, hz'⟩ := hg x hx.2 hz.snd
    have q' : s.b.pocket (s.b.unpocket q) ∈ s.b.band := by
      rwa [h.regular.pocket_unpocket]
    have eq' := eq a (s.b.unpocket q) q'
    rw [Ann.pocketChart, Function.comp_apply, h.regular.pocket_unpocket] at eq'
    change Reads (s.cart f a (s.b.chart q)) _
    rw [eq']
    exact hm (show (a, q) ∈ univ from trivial) (hz.fst.pair hz')
  · exact (LiftsOn.const 0).congr fun _ hz =>
      (h.outside (fun hx => hz.2.asymm (h.near_cart hx)) _).symm

end Ready

variable {A B : Type} [Arcs A] [Reps A B] [Zero A]

/-- Support and regularity of the cartesian port. -/
structure Port (s : Studio y) (D : Dance) (u : Beat) (act : Iso → A → A)
    (f : Sky → Pt → A) : Prop where
  scan {a x} : s.cart f a x ≠ 0 → x ∈ scan y s.b
  eq (a) (p) : p ∈ s.zone → s.cart f a (s.b.pocketChart p) = f a p
  lifts : Lifts (Function.uncurry (s.cart f))
  active : Wx.Test s.b (Wx.active y (s.down u)) (s.cart f)
  carries : Carries act D (s.cart f)

theorem Ready.port [Locate] [StaffTheory] [PocketTheory]
    (h : s.Ready D r) {u v : Beat} {f : Sky → Pt → A} {act : Iso → A → A}
    (zero : ∀ φ, act φ 0 = 0) (id : ∀ x, act Iso.ident x = x)
    (hf : (h.window u).free.Reg f) (loc : s.Local (s.edit u v) f)
    (move : ∀ a c φ v, D a c φ → Spin s.b φ v → ∀ p ∈ s.zone, f c (p+v) = act φ (f a p)) :
    Port s D u act f := by
  have eq : ∀ a, ∀ p ∈ s.zone, s.cart f a (s.b.pocketChart p) = f a p := by
    intro a p hp
    refine h.here ?_ hp a
    intro z q hq r hr e
    simpa only [add_sub_cancel, id] using
      move z z _ _ (h.same z) (Spin.fiber h.regular (h.band hr) (h.band hq) e) _ hr
  have out : ∀ a, ∀ p ∈ s.b.pocketBand, s.cart f a (s.b.pocketChart p) = s.out f a p := by
    intro a p hp
    by_cases hz : p ∈ s.zone
    · rw [Studio.here hz, eq a p hz]
    · rw [Studio.away hz, h.outside (mt (h.scan_iff hp).mp hz)]
  refine ⟨fun n => by_contra fun k => n (h.outside k _), eq,
    h.cart_lifts (h.lifts_out hf loc) out, h.test_out hf out, ?_⟩
  intro a c φ d x
  obtain ⟨v, t, sp⟩ := h.slide_exists d
  by_cases hx : x ∈ scan y s.b
  · obtain ⟨p, hp, rfl⟩ := h.represent hx
    rw [← sp.pos (h.band hp), eq _ _ ((h.deck_zone t).mpr hp), eq _ _ hp,
      move a c φ v d sp p hp]
  · rw [h.outside (mt (h.turn_iff d).mp hx), h.outside hx, zero]

end Studio

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade
