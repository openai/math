module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Blink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Mosaic

/-!
# Sending signals from the deep launches

Proof of `BlinkLaw` (local scalar delivery; F, D7/D10). The signal and its
spatial-Fourier bandwidth analysis are organized around `Study`. The exact
reassembly and its estimate at a meeting are organized around `Scene`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false

@[expose] public section

noncomputable section
section
namespace Film
open scoped DPrice ZoomCalc.ZRead KArith

open ZoomCalc
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Place T.Glide
open Aurora (Widths)

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {a : Atlas b} (ha : Pane a) {c : a.Cell} {e : Ask b.page}

/-! ## Geometry available from a pane and a visit -/

omit [Request] [Design] [Forecast] in
theorem bounded {x : K} (lo : 0.2 ≤ x) (hi : x ≤ 2) : ExactPrice 0 x := by
  zprice +sign [lo, hi]

section

include ha

theorem dilation : ExactPrice b.d a.lamp.D := by
  unfold Lamp.D
  ezprice [ha.venue.clear.price]

theorem xpos : 0 < b.yr.x := by eprice [ha.pos]

variable (c)

theorem diag (i) : ExactPrice 0 ((a.lensAt c).tc.frame i i) := by
  have h := (ha.venue.lit c).fair.frame i i
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
  exact bounded (by karith [(abs_le.mp h).1]) (by karith [(abs_le.mp h).2])

theorem alpha : ExactPrice 0 (a.lensAt c).α := diag ha c _

theorem beta : ExactPrice 0 (a.lensAt c).β := by
  have h := abs_le.mp (ha.venue.lit c).β_bound
  exact bounded (by karith [h.1]) (by karith [h.2])

theorem curve : ExactPrice 0 (a.lensAt c).κ := by
  have h := abs_le.mp (ha.venue.lit c).κ_bound
  exact bounded (by karith [h.1]) (by karith [h.2])

theorem size_price : ExactPrice (-b.clock) (size a c) := by
  have sc : ExactPrice 0 (a.lensAt c).A := diag ha c _
  unfold size
  dprice (xpos ha) [ha.venue.clock, sc]

end

variable (a c e) in
def vel (i : Place.Part) := (a.line c (e.hit i)).vX

variable (a c e) in
def gap := vel a c e dims.mark - vel a c e dims.mate

section

variable (he : Visit a c e)
include ha he

theorem line (i) : a.LineOK c (e.hit i) :=
  (ha.venue.turf he.1).line rfl

theorem vel_price (i) : Price 0 (vel a c e i) :=
  (line ha he i).x

theorem slope (i) : Price b.narrow (Aurora.slope a c (e.hit i)) := by
  have t : Price b.narrow (a.lamp.τ ^ 3) := by ezprice [ha.pos, ha.venue.clear.price]
  unfold Aurora.slope Line.cost
  dprice (xpos ha) [t, (line ha he i).x, (line ha he i).z]

theorem gap_low : Low 0 (gap a c e) := by
  refine (ha.venue.turf he.1).slope (r := e.hit dims.mark) (r' := e.hit dims.mate) rfl rfl ?_
  intro h
  have h' := congrArg (fun r : Ray b.page => dims.part r.leg) h
  change dims.part (dims.hit e.edge dims.mark) = dims.part (dims.hit e.edge dims.mate) at h'
  rw [dims.part_hit, dims.part_hit] at h'
  exact dims.mate_ne h'.symm

theorem zero_s : a.s c e.node = 0 :=
  he.2 ▸ (ha.venue.turf he.1).root

theorem bias (i) : a.bias c (e.hit i) = a.x c e.node := by
  change _ - _ * a.s c e.node = _
  rw [zero_s ha he, mul_zero, sub_zero]
  rfl

theorem depth : a.depth (a.rho c) =
    a.lamp.D^2 * ((a.lensAt c).α * a.x c e.node) := by
  have birth : a.birth c e.node = a.rho c := by rw [he.2]; rfl
  rw [← birth, ← (ha.venue.turf he.1).depth (n := e.node) rfl]
  unfold Atlas.deep
  change _ * (_ * _ - _ * (a.s c e.node)^2) = _
  rw [zero_s ha he, zero_pow (by decide), mul_zero, sub_zero]
  rfl

end

/-! ## The spatial diagonal

Solve in the two intercepts, staying centered at the visit.
-/

section
variable (a c e)

/-- First intercept read off a radial pair. -/
def intercept (i : Place.Part) (r : K × K) :=
  r.1 - vel a c e i * r.2 - a.bias c (e.hit i)

def radial (r : K × K) :=
  a.lamp.D^2 * ((a.lensAt c).α * r.1 - (a.lensAt c).κ * r.2^2)

def angular (r : K × K) :=
  a.y c + a.lamp.D * (a.lensAt c).β * r.2

end

section

variable (he : Visit a c e)
include ha he

theorem rule_eq (Y y : K) (r : K × K) :
    rule a c e Y y = r ↔ intercept a c e dims.mark r = Y ∧ intercept a c e dims.mate r = y := by
  let t := y + a.bias c (e.hit dims.mate) - Y - a.bias c (e.hit dims.mark)
  let s := t / gap a c e
  unfold intercept
  change (Y + a.bias c (e.hit dims.mark) + vel a c e dims.mark * s, s) = r ↔ _
  constructor
  · rintro rfl
    dsimp only
    have key : s * (vel a c e dims.mark - vel a c e dims.mate) = t :=
      div_mul_cancel₀ _ (gap_low ha he).ne_zero
    dsimp only [t] at key
    exact ⟨by karith, by karith [key]⟩
  · rintro ⟨hm, hn⟩
    have es : s = r.2 := by
      apply (div_eq_iff (gap_low ha he).ne_zero).mpr
      unfold gap t
      karith [hm, hn]
    rw [es]
    exact Prod.ext (by dsimp; karith [hm]) rfl

theorem locate {r : K × K}
    (hx : Price (tileX b) (radial a c r - a.depth (a.rho c)))
    (hy : Price (tileY b) (angular a c r - a.y c)) :
    Price 0 r.2 ∧ ∀ i, Price (8*b.pad) (intercept a c e i r) := by
  unfold angular tileY at hy
  rw [add_sub_cancel_left] at hy
  have small : Price (8*b.pad) r.2 := by ezprice [hy, dilation ha, beta ha c]
  have offset : Price (8*b.pad) (r.1 - a.x c e.node) := by
    rw [depth ha he] at hx
    unfold radial tileX at hx
    rw [← mul_sub, sub_right_comm, ← mul_sub] at hx
    ezprice [ha.pos, hx, dilation ha, alpha ha c, curve ha c, small]
  refine ⟨small.mono (by eprice [ha.pos]), fun i => ?_⟩
  rw [intercept, bias ha he, sub_right_comm]
  dprice (xpos ha) [offset, vel_price ha he i, small]

theorem rule_local {x : ℝ} {Y Y' y y' : K}
    (hY : High x (Y - Y')) (hy : High x (y - y')) :
    let r := rule a c e Y y
    let r' := rule a c e Y' y'
    High x (r.1 - r'.1) ∧ High x (r.2 - r'.2) := by
  intro r r'
  obtain ⟨hm, hn⟩ := (rule_eq ha he Y y r).mp rfl
  obtain ⟨hm', hn'⟩ := (rule_eq ha he Y' y' r').mp rfl
  unfold intercept at hm hm' hn hn'
  have hs : High x (r.2 - r'.2) := by
    have eq : gap a c e * (r.2 - r'.2) = y - y' - (Y - Y') := by
      unfold gap
      karith [hm, hm', hn, hn']
    zprice [hY, hy, eq, gap_low ha he]
  refine ⟨?_, hs⟩
  have eq : r.1 - r'.1 = Y - Y' + vel a c e dims.mark * (r.2 - r'.2) := by karith [hm, hm']
  zprice [eq, hY, hs, vel_price ha he dims.mark]

end

include ha in
theorem radial_local {x : ℝ} (hx : 0 < x) {r r' : K × K} (hp : Price 0 r'.2)
    (h : High x (r.1 - r'.1) ∧ High x (r.2 - r'.2)) :
    High (2*b.d + x) (radial a c r - radial a c r') ∧
      High (b.d + x) (angular a c r - angular a c r') := by
  have sq : High x (r.2 ^ 2 - r'.2 ^ 2) := by
    rw [sq_sub_sq]
    zprice [hx, hp, h.2]
  constructor
  · unfold radial
    rw [← mul_sub, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
    ezprice [dilation ha, alpha ha c, curve ha c, h.1, sq]
  · unfold angular
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    ezprice [dilation ha, beta ha c, h.2]

variable {w : Widths} {F : Text}

structure Study (a : Atlas b) (c : a.Cell) (e : Ask b.page) (w : Widths) (F : Text) : Prop where
  pane : Pane a
  visit : Visit a c e
  gentle : Gentle b w
  text : Text.Valid b F w
  focused : ∀ v p, F v p ≠ 0 → Focus a c p

variable (a c e F) in
/-- Function to be expanded in spatial modes on the normalized box. -/
def signal (u : KV 4) (z : K × K) : KC := F (u 3) (post a c e u z)

variable (a c e) in
theorem arc_rule {Y y : K → K} (hY : Arc Y) (hy : Arc y) :
    Arc (fun t => rule a c e (Y t) (y t)) := by
  have hs : Arc (fun t => (rule a c e (Y t) (y t)).2) := by
    unfold rule
    simp only [div_eq_mul_inv]
    exact (((hy.add (.const _)).sub hY).sub (.const _)).mul (.const _)
  exact ((hY.add (.const _)).add (.mul (.const _) hs)).pair hs

variable (a c e) in
theorem arc_post {u : K → KV 4} {z : K → K × K} (hu : Arc u) (hz : Arc z) :
    Arc (fun t => post a c e (u t) (z t)) := by
  have hr := arc_rule a c e (hu.apply 0) (hz.snd.sub (.const (1/2)))
  intro i
  fin_cases i
  · exact hu.apply 2
  · exact (Arc.const _).mul hz.fst
  · exact (Arc.const _).mul (((Arc.const _).mul hr.fst).sub ((Arc.const _).mul (hr.snd.pow 2)))
  · exact (Arc.const _).add ((Arc.const _).mul hr.snd)

namespace Study
variable (h : Study a c e w F)
include h

theorem x_pos : 0 < w.x := by eprice [h.pane.pos, h.gentle.1]

theorem found {u z} (ne : signal a c e F u z ≠ 0) :
    Price 0 (rule a c e (u 0) (z.2 - 1/2)).2 ∧
    Price (8*b.pad) (u 0) ∧ Price (8*b.pad) (z.2 - 1/2) := by
  obtain ⟨hx, hy⟩ := h.focused (u 3) (post a c e u z) ne
  let r := rule a c e (u 0) (z.2 - 1/2)
  obtain ⟨hp, hi⟩ := locate h.pane h.visit (r := r) hx hy
  obtain ⟨hm, hn⟩ := (rule_eq h.pane h.visit _ _ r).mp rfl
  exact ⟨hp, hm ▸ hi dims.mark, hn ▸ hi dims.mate⟩

theorem post_local {u u' z z'} (ne : signal a c e F u' z' ≠ 0)
    (hu : u ∈ box (w.spark b) u')
    (h1 : High w.time (zstep b * z.1 - zstep b * z'.1))
    (h2 : High w.x (z.2 - z'.2)) :
    post a c e u z ∈ box (w.pocket b) (post a c e u' z') := by
  have close : High w.x ((z.2 - 1/2) - (z'.2 - 1/2)) := by simpa using h2
  have hxy := radial_local (c := c) h.pane h.x_pos (h.found ne).1
    (rule_local h.pane h.visit (hu 0) close)
  intro i
  fin_cases i
  · exact hu 2
  · exact h1
  · exact hxy.1
  · exact hxy.2

theorem arc {u : K → KV 4} {z : K → K × K} (hu : Arc u) (hz : Arc z)
    (small : ∀ t ∈ delta, ∀ t' ∈ delta,
      u t ∈ box (w.spark b) (u t') ∧
      High w.time (zstep b * (z t).1 - zstep b * (z t').1) ∧
      High w.x ((z t).2 - (z t').2)) :
    Arc (fun t => signal a c e F (u t) (z t)) := by
  -- No location bound was assumed on the sampled coordinates.
  by_cases van : ∀ t ∈ delta, signal a c e F (u t) (z t) = 0
  · exact (Arc.const 0).congr (fun _ ht => (van _ ht).symm)
  push Not at van
  obtain ⟨t', ht', ne⟩ := van
  refine h.text.hol (u t' 3) (post a c e (u t') (z t'))
    ((hu.apply 3).pair (arc_post a c e hu hz)) ?_
  intro t ht
  obtain ⟨hu', h1, h2⟩ := small t ht t' ht'
  exact ⟨hu' 3, h.post_local ne hu' h1 h2⟩

end Study

include ha in
theorem cash_step : b.cashUnit * zstep b = 2 * K.pi :=
  mul_div_cancel₀ _ ha.cash.ne_zero

include ha in
theorem step_ne : zstep b ≠ 0 :=
  right_ne_zero_of_mul (by rw [cash_step ha]; exact mul_ne_zero two_ne_zero K.pi_ne_zero :
    b.cashUnit * zstep b ≠ 0)

variable (a c e) in
theorem post_add (u : KV 4) (x n y : K) :
    post a c e u (x + n, y) =
      T.Glide.slide 0 (zstep b * n) (post a c e u (x, y)) := by
  funext i
  fin_cases i
  · exact (add_zero _).symm
  · exact mul_add _ _ _
  · exact (add_zero _).symm
  · exact (add_zero _).symm

include ha in
theorem signal_period (hf : Text.Valid b F w) (u : KV 4) (x y : K) {n} (hn : IntK n) :
    signal a c e F u (x + n, y) = signal a c e F u (x, y) := by
  have ht : b.DeckT 0 0 := by simp only [Book.DeckT, zero_mul]; exact Round.zero
  have hz : b.DeckZ (zstep b * n) := by
    rw [Book.DeckZ, ← mul_assoc, cash_step ha, Turn,
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)]
    exact hn
  unfold signal
  rw [post_add]
  simpa only [add_zero] using hf.deck ht hz (u 3) (post a c e u (x, y))

theorem signal_deck (hf : Text.Valid b F w) {v t} (ht : b.DeckT v t) (u : KV 4) :
    signal a c e F (u + ![0, 0, t, v]) = signal a c e F u := by
  have hz : b.DeckZ 0 := by simp [Book.DeckZ, Turn]
  funext z
  let v' := u + ![0, 0, t, v]
  have ep : post a c e v' z = T.Glide.slide t 0 (post a c e u z) := by
    unfold post
    rw [show v' 0 = u 0 from add_zero _]
    funext i
    fin_cases i
    · rfl
    · exact (add_zero _).symm
    · exact (add_zero _).symm
    · exact (add_zero _).symm
  unfold signal
  rw [ep]
  exact hf.deck ht hz (u 3) _

/-! ## Liftability -/

omit [Request] [Design] [Forecast] in
theorem lift_std {B R D : Type} [Reps B R] [Reps D D] [StandardZ D]
    {g : B → D → K} (h : Lifts g) :
    Lifts (fun z : B × D => g z.1 z.2) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨fun z => r z.1 z.2, fun z _ _ hz => ?_⟩
  exact ((hr.reads_univ hz.fst).apply z.2).congr
    (hz.snd.ev_standard.mono fun e => by dsimp only; rw [e])

section
include ha

theorem lift_vel (i : Place.Part) :
    Lifts (fun z : a.Cell × Ask b.page => vel a z.1 z.2 i) := by
  unfold vel
  zread [lift_std ha.venue.read.vX, lifts_standard (fun x : Ask b.page => x.hit i)]

theorem lift_bias (i : Place.Part) :
    Lifts (fun z : a.Cell × Ask b.page => a.bias z.1 (z.2.hit i)) := by
  change Lifts (fun z : a.Cell × Ask b.page =>
    a.x z.1 z.2.node - vel a z.1 z.2 i * a.s z.1 z.2.node)
  zread [lift_std ha.venue.read.x, lift_vel ha i, lift_std ha.venue.read.s,
    lifts_standard (fun x : Ask b.page => x.node)]

theorem lift_gap : Lifts (fun z : a.Cell × Ask b.page => gap a z.1 z.2) := by
  unfold gap
  zread [lift_vel ha dims.mark, lift_vel ha dims.mate]

theorem lift_rule :
    LiftsOn (fun z : a.Cell × Ask b.page × K × K => rule a z.1 z.2.1 z.2.2.1 z.2.2.2)
      {z | Visit a z.1 z.2.1} := by
  change LiftsOn (fun z : a.Cell × Ask b.page × K × K =>
    let s := (_ : K) / gap a z.1 z.2.1
    ((_ : K) + vel a z.1 z.2.1 dims.mark * s, s)) _
  zread [lift_gap ha, lift_vel ha dims.mark, lift_bias ha dims.mark, lift_bias ha dims.mate]
  exact fun _ he => (gap_low ha he).ne_zero

theorem lift_post :
    LiftsOn (fun z : a.Cell × Ask b.page × KV 4 × K × K => post a z.1 z.2.1 z.2.2.1 z.2.2.2)
      {z | Visit a z.1 z.2.1} := by
  unfold post
  zread [lift_rule ha, ha.curve, ha.alpha, ha.beta, ha.venue.read.y]
  exact fun _ he => he

theorem lift_size : Lifts (size a) := by
  unfold size
  zread [ha.scale]

theorem lift_slope (i : Place.Part) :
    Lifts (fun z : a.Cell × Ask b.page => Aurora.slope a z.1 (z.2.hit i)) := by
  unfold Aurora.slope Line.cost
  zread [lift_std ha.venue.read.vZ, lift_std ha.venue.read.vX,
    lifts_standard (fun x : Ask b.page => x.hit i)]
  exact two_ne_zero

theorem lift_pulse : Lifts (fun z : a.Cell × Ask b.page => a.pulse z.1 z.2.node.job) := by
  zread [lift_std ha.venue.read.pulse, lifts_standard (fun x : Ask b.page => x.node.job)]

end

theorem Study.lift_signal (h : Study a c e w F) :
    Lifts (fun z : KV 4 × K × K => signal a c e F z.1 z.2) := by
  have hP : Lifts (fun z : KV 4 × K × K => post a c e z.1 z.2) :=
    (lift_post h.pane).comp (f := fun z => (c, e, z)) (by zread) (fun _ _ => h.visit)
  exact ((show Lifts (fun z : KV 4 × K × K => z.1 3) from by zread).pair hP).post h.text.lift

/-! ## Pulse -/

def front (r : ℝ) (x : K) := K.smoothTransition (x / mon r)

omit [Request] [Design] [Forecast] in
theorem lift_front (r : ℝ) : Lifts (front r) := by
  unfold front
  zread
  exact (mon_pos _).ne'

omit [Request] [Design] [Forecast] in
theorem hol_front [ElemTheory] (r : ℝ) (x : K) : Hol (front r) (disc r x) := by
  refine (hol_smoothTransition (x / mon r)).comp (f := fun y => y / mon r) ?_ ?_
  · simp only [div_eq_mul_inv]
    exact Hol.id.mul (.const _)
  · intro y hy
    rw [mem_disc, ← sub_div]
    zprice [hy]

theorem flash_eq : flash b = (fun x => difZ (front (4*b.pulse)) x 1) := rfl

theorem flash_price [ElemTheory] [ArcTheory] (x) : Price (-(4*b.pulse)) (flash b x) := by
  have h := (hol_front (4*b.pulse) x).price_difZ_disc (fun _ _ => Price.smoothTransition _)
    mem_disc_self (Price.one (A := K))
  rw [flash_eq]
  simpa only [add_zero, zero_sub] using h

theorem hol_flash [ElemTheory] [ArcTheory] (x) :
    Hol (flash b) (disc (4*b.pulse) x) := by
  rw [flash_eq]
  exact (hol_front _ x).hol_difZ_const (.disc _ _) 1

theorem flash_lift [ElemTheory] [TransferTheory] [FilterTheory] : Lifts (flash b) := by
  rw [flash_eq]
  apply ((lift_front (4*b.pulse)).difZ_local
    (fun x _ => ⟨Set.subset_univ _, hol_front _ x⟩)).comp (f := fun x => (x, 1))
  · exact LiftsOn.id.pair (.const 1)
  · exact fun _ _ => ⟨trivial, trivial⟩

omit [Request] [Design] [Forecast] in
theorem front_left {r : ℝ} {x : K} (h : x ≤ 0) : front r x = 0 :=
  K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (mon_pos r).le)

omit [Request] [Design] [Forecast] in
theorem front_right {r : ℝ} {x : K} (h : mon r ≤ x) : front r x = 1 :=
  K.smoothTransition.one_of_one_le ((one_le_div (mon_pos r)).mpr h)

omit [Request] [Design] [Forecast] in
theorem front_flat (r : ℝ) {x : K} (h : ¬Price r x) : difZ (front r) x 1 = 0 := by
  refine (difZ_congr (g := fun _ => front r x) ?_ 1).trans (difZ_const _ x 1)
  refine mem_nhdsZ.mpr ((NearZ.disc r x).mono ?_)
  intro y hy
  change front r y = front r x
  rcases le_total x 0 with hx|hx
  · rw [front_left (show y ≤ 0 from by zprice +sign [hx, hy, h]), front_left hx]
  · rw [front_right, front_right]
    · zprice +sign [mon_pos r, hx, h]
    · zprice +sign [mon_pos r, hx, h, hy]

theorem flash_support {x : K} (h : flash b x ≠ 0) : Price (4*b.pulse) x := by
  rw [flash_eq] at h
  exact of_not_not (fun hn => h (front_flat _ hn))

theorem flash_integral [ElemTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] {m : K} (hl : 0 ≤ m) (hr : mon (4*b.pulse) ≤ 1 - m) :
    (∫ᶻ ξ, flash b (ξ-m) ∂unitZ) = 1 := by
  let tr : K → K := fun ξ => ξ - m
  have ht : LiftsOn tr (Set.uIcc 0 1) := LiftsOn.id.sub (.const _)
  refine (integralZ_eq_sub (ht.post (lift_front (4*b.pulse))) (ht.post flash_lift) ?_).trans ?_
  · intro x _ p
    rw [flash_eq]
    obtain ⟨r, h⟩ := HolAt.hasDifZ ⟨_, hol_front (4*b.pulse) (tr x)⟩ 1 p
    refine ⟨r, fun t ht hn => ?_⟩
    simp only
    rw [show tr (x + t • (1 : K)) = tr x + t • 1 from by unfold tr; rw [add_sub_right_comm]]
    exact h t ht hn
  · simp only [tr, front_left (sub_nonpos.mpr hl), front_right hr, sub_zero]

variable (a c e) in
def proxy (p : KV 4) := (p 3 - a.y c) / (a.lamp.D * (a.lensAt c).β)

variable (a c e) in
def shift (p : KV 4) :=
  size a c * Aurora.slope a c (e.hit dims.mark) * proxy a c p

section
include ha

theorem stamp_lift [ElemTheory] [TransferTheory] [FilterTheory] :
    Lifts (fun z : a.Cell × Ask b.page × K × KV 4 =>
      stamp a z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold stamp
  zread [flash_lift (b := b), lift_pulse ha, lift_size ha, lift_slope ha dims.mark,
    ha.venue.read.y, ha.beta]
  exact fun _ _ => mul_ne_zero (dilation ha).ne_zero (beta ha _).ne_zero

variable (he : Visit a c e) {p : KV 4} (near : p ∈ Glass.window b.d (a.y c))
include he near

theorem shift_price : Price (4*b.pulse) (shift a c e p) := by
  unfold shift proxy
  ezprice [ha.pos, size_price ha c, slope ha he dims.mark, near.2, dilation ha, beta ha c]

theorem stamp_near {ξ} (ne : stamp a c e ξ p ≠ 0) :
    Price (4*b.pulse) (ξ - a.pulse c e.node.job) := by
  change flash b (_ + shift a c e p) ≠ 0 at ne
  ezprice [flash_support ne, shift_price ha he near]

theorem stamp_unit [ElemTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] :
    (∫ᶻ ξ, stamp a c e ξ p ∂unitZ) = 1 := by
  let s := shift a c e p
  let w := a.pulse c e.node.job
  change (∫ᶻ ξ, flash b (ξ - w + s) ∂unitZ) = 1
  simp only [show ∀ ξ : K, ξ - w + s = ξ - (w - s) from fun ξ => by karith]
  have hw : w ∈ Set.Icc 0.2 0.3 := ha.venue.pulse ..
  have ps : High 0 s := (shift_price ha he near).high (by eprice [ha.pos])
  have hs : -0.1 < s ∧ s < 0.1 := by zprice +sign [ps]
  have tiny : mon (4*b.pulse) < 0.1 := by ezprice +sign [ha.pos]
  exact flash_integral (m := w - s) (by karith [hw.1, hs.2]) (by karith [tiny, hw.2, hs.1])

end

/-! ## Message estimates -/

include ha in
theorem msg_liftsOn [ElemTheory] [TransferTheory] [FilterTheory] [FourierTheory]
    {B R : Type} [Reps B R] {s : Set B}
    {c : B → a.Cell} {e : B → Ask b.page} {F : B → Text}
    {k : B → K × K} {u : B → KV 4}
    (hc : LiftsOn c s) (he : LiftsOn e s)
    (ok : ∀ x ∈ s, Visit a (c x) (e x))
    (hf : LiftsOn (fun z : B × K × KV 4 => F z.1 z.2.1 z.2.2) (s ×ˢ Set.univ))
    (hk : LiftsOn k s) (hu : LiftsOn u s) :
    LiftsOn (fun x => msg a (c x) (e x) (F x) (k x) (u x)) s := by
  unfold msg
  have fst : LiftsOn (fun z : B × (K × K) => z.1) (s ×ˢ unitZ.set) := .fst .id
  have hs : Set.MapsTo (fun z : B × (K × K) => z.1) (s ×ˢ unitZ.set) s :=
    fun _ h => h.1
  have U := hu.comp fst hs
  have P := (lift_post ha).comp ((hc.comp fst hs).pair
    ((he.comp fst hs).pair (U.pair (.snd .id)))) (fun _ h => ok _ h.1)
  refine ((((hc.post (lift_size ha)).neg.mul (hu.apply 1)).post flash_lift).smul
    ((hk.snd.mul (.const _)).wave.mul (liftsOn_fourierCoeffZ ?_ hk)))
  exact hf.comp (fst.pair ((U.apply 3).pair P)) (fun _ h => ⟨h.1, trivial⟩)

theorem msg_eq (k u) : msg a c e F k u =
    flash b (-size a c * u 1) •
      (KC.wave (k.2 * (1/2)) * fourierCoeffZ (signal a c e F u) k) := rfl

namespace Study
variable (h : Study a c e w F)
include h

theorem lift_at (u) : Lifts (signal a c e F u) :=
  ((LiftsOn.const u).pair .id).post h.lift_signal

theorem msg_price [ElemTheory] [ArcTheory] [FourierTheory] {r : ℝ}
    (hp : ∀ v p, Price r (F v p)) (k u) :
    Price (r - 4*b.pulse) (msg a c e F k u) := by
  have cen : Price r (fourierCoeffZ (signal a c e F u) k) :=
    price_fourierCoeffZ ((h.lift_at u).mono (Set.subset_univ _)) (fun _ _ => hp ..) k
  rw [msg_eq]
  ezprice [cen, flash_price (b := b) (-size a c * u 1)]

theorem lift_integrand (u) (k : K × K) :
    Lifts (fun z => waveZ (-k) z * signal a c e F u z) := by
  refine LiftsOn.mul ?_ (h.lift_at u)
  change Lifts (fun z => waveZ (-k) z)
  simp only [waveZ, pairZ_prod, pairZ_k]
  zread

theorem hol_coeff [IntegrationTheory] (x k) :
    Hol (fun u => fourierCoeffZ (signal a c e F u) k) (box (w.spark b) x) := by
  intro u hu small
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  apply arc_integralZ_finite
  · intro z _
    refine (Arc.const _).mul (h.arc hu (.const z) ?_)
    intro t ht t' ht'
    rw [box_eq (small ht')]
    exact ⟨small ht, by zprice [], by zprice []⟩
  · exact fun t _ => (h.lift_integrand (u t) k).mono (Set.subset_univ _)

theorem msg_hol [ElemTheory] [ArcTheory] [IntegrationTheory] (k x) :
    Hol (msg a c e F k) (box (w.spark b) x) := by
  rw [show msg a c e F k = _ from funext (msg_eq k)]
  refine Hol.smul ?_ ((Hol.const _).mul (h.hol_coeff x k))
  refine (hol_flash (-size a c * x 1)).comp ((Hol.const _).mul (Hol.id.apply 1)) ?_
  intro u hu
  rw [mem_disc, ← mul_sub]
  have d : High (w.x + b.clock) (u 1 - x 1) := hu 1
  ezprice [h.pane.pos, h.gentle.1, d, size_price h.pane c]

theorem msg_soft [ElemTheory] [ArcTheory] [IntegrationTheory] (k) :
    Soft b w 0 (msg a c e F k) where
  hol x := by simpa using h.msg_hol k x
  support {u} ne := by
    rw [msg_eq] at ne
    have light : flash b (-size a c * u 1) ≠ 0 := fun e => ne (by rw [e, zero_smul])
    obtain ⟨z, hz⟩ : ∃ z, signal a c e F u z ≠ 0 := by
      by_contra! van
      exact ne (by rw [funext van, fourierCoeffZ_zero, mul_zero, smul_zero])
    ezprice [h.pane.pos, (h.found hz).2.1, flash_support light, size_price h.pane c]
  deck {v t} ht u := by
    rw [msg_eq, msg_eq, signal_deck h.text ht]
    rw [show (u + ![0, 0, t, v]) 1 = u 1 from add_zero _]

omit h [Request] [Design] [Forecast] in
theorem unit_rev [IntegrationTheory] {f : K × K → KC} (hf : Lifts f) :
    integralZ unitZ f = ∫ᶻ y, (∫ᶻ x, f (x, y) ∂unitZ) ∂unitZ := by
  have sw : Cart.Reindex (fun z : K × K => (z.2, z.1)) :=
    ⟨Equiv.sumComm _ _, fun _ i => by cases i <;> rfl⟩
  rw [← unitZ_reindex sw (hf.mono (Set.subset_univ _))]
  exact unitZ_prod ((LiftsOn.id.snd.pair LiftsOn.id.fst).post hf)

omit h [Request] [Design] [Forecast] in
theorem int_mul {A : Type} (μ : MeasureZ A) (c : KC) (f : A → KC) :
    (∫ᶻ x, c * f x ∂μ) = c * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mulLeft K c)).symm

theorem msg_mean [IntegrationTheory] (hz : ∀ v p, zmean b F v p = 0) (j) :
    msg a c e F (0, j) = 0 := by
  funext u
  have van (y : K) : (∫ᶻ x, signal a c e F u (x, y) ∂unitZ) = 0 := by
    have ep (x) := post_add a c e u 0 x y
    simp only [zero_add] at ep
    -- change using funext to avoid rewriting post in its expansion
    refine Eq.trans ?_ (hz (u 3) (post a c e u (0, y)))
    unfold signal zmean
    exact congrArg _ (funext (fun x => congrArg (F (u 3)) (ep x)))
  have wave (x y) : waveZ (-((0:K), j)) (x, y) = waveZ (-j) y := by rw [waveZ_prod]; simp
  rw [msg_eq, fourierCoeffZ_apply]
  simp only [smul_eq_mul]
  rw [unit_rev (h.lift_integrand u (0, j))]
  simp only [wave, int_mul, van, mul_zero, integralZ_zero, smul_zero, Pi.zero_apply]

end Study

/-! ## Closing the cylinder

Extend a function on the box periodically in the second variable.
The cut at integer points is harmless thanks to support on representatives
well inside the interval, so this is again a liftable function.
-/

namespace Cylinder
omit [Request] [Design] [Forecast]

def close (g : K × K → KC) (z : K × K) := g (z.1, z.2 - z.2.floor)

def Centered (g : K × K → KC) :=
  ∀ x y, g (x, y) ≠ 0 → 1/4 < y ∧ y < 3/4

variable {g : K × K → KC} (hg : Centered g) {i j x y : K}

include hg in
theorem same (hi : IntK i) (hj : IntK j)
    (ne : g (x, y - i) ≠ 0) (h : y - j ∈ Set.Icc (-1/8) (1+1/8)) : i = j := by
  have e := hg _ _ ne
  rcases lt_trichotomy i j with e'|e'|e'
  · exfalso; karith [hi.add_one_le hj e', e.2, h.1]
  · exact e'
  · exfalso; karith [hj.add_one_le hi e', e.1, h.2]

theorem window (y : K) : y - y.floor ∈ Set.Icc (-1/8) (1+1/8) :=
  ⟨by karith [y.floor_le], by karith [y.lt_floor_add_one]⟩

include hg

theorem close_eq (hi : IntK i) (h : y - i ∈ Set.Icc (-1/8) (1+1/8)) :
    close g (x, y) = g (x, y - i) := by
  by_cases e : y.floor = i
  · subst i; rfl
  exact (not_ne_iff.mp fun ne => e (same hg (.floor y) hi ne h)).trans
    (not_ne_iff.mp fun ne => Ne.symm e (same hg hi (.floor y) ne (window y))).symm

theorem close_on (h : y ∈ Set.Icc (-1/8) (1+1/8)) :
    close g (x, y) = g (x, y) := by
  rw [close_eq hg IntK.zero (by rwa [sub_zero]), sub_zero]

theorem close_right (hi : IntK i) :
    close g (x, y+i) = close g (x, y) := by
  rw [close_eq hg ((IntK.floor y).add hi)
    (by rw [add_sub_add_right_eq_sub]; exact window y), add_sub_add_right_eq_sub]
  rfl

open Ultra in
theorem lift (hl : Lifts g) : Lifts (close g) := by
  -- Use the raw fractional part; either endpoint works.
  obtain ⟨g₀, h₀⟩ := hl
  refine ⟨fun z => g₀ (z.1, Int.fract z.2), ?_⟩
  intro z _ y hy
  have mn : Ev (0 ≤ Int.fract y.2) := .of_forall (Int.fract_nonneg _)
  have mx : Ev (Int.fract y.2 ≤ 1) := .of_forall (Int.fract_lt_one _).le
  have hm : Moderate (Int.fract y.2) := (Moderate.const 1).of_bound (.of_le mn mx)
  obtain ⟨p, hp⟩ := hm.exists_value
  have int : IntK (z.2 - p) := ⟨⌊y.2⌋, (hy.snd.sub hp).congr (.of_forall (sub_sub_cancel _ _))⟩
  have win : p ∈ Set.Icc (-1/8) (1+1/8) :=
    ⟨by karith [hp.nonneg mn], by karith [hp.le .one mx]⟩
  change Reads (close g (z.1, z.2)) _
  rw [close_eq hg int (by rwa [sub_sub_cancel]), sub_sub_cancel]
  exact h₀.reads_univ (hy.fst.pair hp)

end Cylinder

variable (a c e F) in
def reel (u : KV 4) := Cylinder.close (signal a c e F u)

namespace Study
variable (h : Study a c e w F) (u : KV 4)
include h

theorem centered : Cylinder.Centered (signal a c e F u) := by
  intro x y ne
  have sm : Price (8*b.pad) (y - 1/2) := (h.found ne).2.2
  have ht : -(1/4) < y - 1/2 ∧ y - 1/2 < 1/4 := by ezprice +sign [h.pane.pos, sm]
  exact ⟨by karith [ht.1], by karith [ht.2]⟩

theorem lift_reel : Lifts (reel a c e F u) :=
  Cylinder.lift (h.centered u) (h.lift_at u)

theorem periodic : PeriodicZ (reel a c e F u) := by
  rintro ⟨x, y⟩ ⟨i, j⟩ hz
  have hi : IntK i := hz (Sum.inl ())
  have hj : IntK j := hz (Sum.inr ())
  change Cylinder.close _ (x+i, y+j) = _
  rw [Cylinder.close_right (h.centered u) hj]
  exact signal_period h.pane h.text u x _ hi

theorem reel_on (x y) (hy : y ∈ Set.Icc (0 : K) 1) :
    reel a c e F u (x, y) = signal a c e F u (x, y) :=
  Cylinder.close_on (h.centered u) ⟨by karith [hy.1], by karith [hy.2]⟩

/-- Despite using the box rather than the torus to send, exactly the
periodic coefficients are sent. -/
theorem reel_coeff :
    fourierCoeffZ (reel a c e F u) = fourierCoeffZ (signal a c e F u) := by
  funext k
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply]
  apply integralZ_congr
  rw [unitZ_set_prod, unitZ_set_k]
  rintro ⟨x, y⟩ hz
  dsimp only
  rw [h.reel_on u x y hz.2]

theorem arc_reel {v : K × K} (h1 : Price w.time (zstep b * v.1)) (h2 : Price w.x v.2)
    (z : K × K) :
    Arc (fun t => reel a c e F u (z + t • v)) := by
  let z' := (z.1, z.2 - z.2.floor)
  refine Arc.congr (h.arc (.const u) (.line z' v) ?_) ?_
  · intro t ht t' ht'
    refine ⟨mem_box_self, ?_, ?_⟩
    · rw [show _ - _ = (t - t') * (zstep b * v.1) from by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; karith]
      zprice [h1, ht, ht']
    · change High w.x (z'.2 + t * v.2 - (z'.2 + t' * v.2))
      rw [add_sub_add_left_eq_sub, ← sub_mul]
      zprice [h2, ht, ht']
  · intro t ht
    have small : -(1/8) < t * v.2 ∧ t * v.2 < 1/8 := by zprice +sign [ht, h2, h.x_pos]
    symm
    change Cylinder.close _ (z.1 + t*v.1, z.2 + t*v.2) = _
    rw [Cylinder.close_eq (h.centered u) (IntK.floor z.2), add_sub_right_comm]
    · rfl
    · exact ⟨by karith [small.1, z.2.floor_le], by karith [small.2, z.2.lt_floor_add_one]⟩

variable [FourierTheory]

/-- Bandwidth of the message content (even without the flash). -/
theorem bandwidth {k : K × K} (hk : CartInt k) (ne : fourierCoeffZ (signal a c e F u) k ≠ 0) :
    Price (-w.time) (k.1 * b.cashUnit) ∧ Price (-w.x) k.2 := by
  rw [← h.reel_coeff] at ne
  have aux {v w' : K} (h1 : Price w.time (zstep b * v)) (h2 : Price w.x w') :
      Price 0 (k.1 * v + k.2 * w') := by
    have hw := (arc_line_iff_fourierCoeffZ (h.lift_reel u) (h.periodic u)).mp
      (h.arc_reel u (v := (v, w')) h1 h2) k hk ne
    simpa only [pairZ_prod, pairZ_k] using hw
  have h1 : Price w.time (zstep b * (b.cashUnit * mon w.time)) := by
    rw [← mul_assoc, mul_comm (zstep b), cash_step h.pane]
    zprice []
  have v := aux (w' := 0) h1 (by zprice [])
  rw [← mul_assoc] at v
  zprice [v, aux (v := 0) (by zprice []) (Price.mon w.x)]

theorem msg_money {k : K × K} (hk : CartInt k) (ne : msg a c e F k ≠ 0) :
    Price (-w.time) (k.1 * b.cashUnit) ∧ Price (-w.x) k.2 := by
  obtain ⟨u, hu⟩ : ∃ u, msg a c e F k u ≠ 0 :=
    not_forall.mp (fun eq => ne (funext eq))
  exact h.bandwidth u hk (fun eq => hu (by rw [msg_eq, eq, mul_zero, smul_zero]))

/-- Synthesis of the partly spatial, partly axial function from all
the sent ingredients. -/
theorem synth :
    synthZ (fourierCoeffZ (signal a c e F u)) = reel a c e F u := by
  rw [← h.reel_coeff]
  apply synthZ_fourierCoeffZ (h.lift_reel u) (h.periodic u)
  rw [h.reel_coeff]
  refine ⟨min (-w.time - b.i 1) (-w.x), ?_⟩
  rintro ⟨k₁, k₂⟩ hk ne
  have hb : Price (-w.time) (k₁ * b.cashUnit) ∧ Price (-w.x) k₂ :=
    h.bandwidth u hk ne
  zprice [hb, h.pane.cash]

end Study

/-! ## Watching a meeting

Fix a passive value and a spacetime query. Describe precisely the arguments
sampled there; compare the intended envelope to the requested signal.
-/

set_option genSizeOf false
set_option genInjectivity false

structure Scene (a : Atlas b) (c : a.Cell) (e : Ask b.page) where
  ξ : K
  v : K
  p : KV 4

namespace Scene
variable (s : Scene a c e)

def q := a.unroll c e.node.job s.ξ s.p

def time := a.time c e.node.job s.ξ s.p

def axial := a.lamp.τ ^ 13 * (a.lensAt c).C * s.q 0

def pair := (s.q 2, s.q 3)

def Y (i) := intercept a c e i s.pair

def B (i) := Aurora.row a c (e.hit i) s.q

def leg (i) := Aurora.mark a c (e.hit i) s.ξ s.p s.v

theorem leg_eq (i) : s.leg i = ![s.Y i, s.B i, s.time, s.v] := rfl

def arg := -size a c * s.B dims.mark

def vars := (s.axial / zstep b, s.Y dims.mate + 1/2)

def target : KV 4 :=
  ![s.time, s.axial, radial a c s.pair, angular a c s.pair]

include ha in
theorem diag (he : Visit a c e) :
    post a c e (s.leg dims.mark) s.vars = s.target := by
  have rd : rule a c e ((s.leg dims.mark) 0) (s.vars.2 - 1/2) = s.pair :=
    (rule_eq ha he ..).mpr ⟨rfl, (add_sub_cancel_right ..).symm⟩
  unfold post
  rw [rd, show zstep b * s.vars.1 = s.axial from mul_div_cancel₀ _ (step_ne ha)]
  rfl

theorem located (h : Study a c e w F) (ne : F s.v s.target ≠ 0) :
    Price 0 (s.q 3) ∧ ∀ i, Price (8*b.pad) (s.Y i) := by
  obtain ⟨hx, hy⟩ := h.focused _ _ ne
  exact locate h.pane h.visit (r := s.pair) hx hy

def Near := s.p ∈ Glass.window b.d (a.y c) ∧ s.ξ ∈ unitZ.set

def center := s.ξ - a.pulse c e.node.job + shift a c e s.p

include ha

theorem cash (k : K) :
    a.bar c e.node.job (k * b.mz) s.ξ s.p = 2*K.pi * (k * s.vars.1) := by
  have eq : a.bar c e.node.job (k * b.mz) s.ξ s.p = b.cashUnit * k * s.axial := by
    unfold Atlas.bar Touch.Chart.frequency Book.cashUnit axial q Glass.C
    karith
  rw [eq, ← cash_step ha]
  have hx : s.axial = zstep b * s.vars.1 := (mul_div_cancel₀ _ (step_ne ha)).symm
  rw [hx]
  karith

theorem also_flashes (he : Visit a c e) (hq : Price 0 (s.q 3))
    (hi : flash b s.arg ≠ 0) (i) :
    High (2*b.pulse + b.clock) (s.B i) := by
  have hp := flash_support hi
  unfold arg B Aurora.row at hp
  unfold B Aurora.row
  ezprice [hp, ha.pos, hq, size_price ha c, slope ha he dims.mark, slope ha he i]

variable (hs : s.Near)
include hs

theorem slip :
    Price (0.2*b.d) (s.ξ - a.pulse c e.node.job + size a c * Aurora.vert a s.q) ∧
    Price (0.8*b.d) (s.p 0 - s.time) ∧ Price (0.8*b.d) (s.p 1 - s.axial) :=
  ha.slip c e.node.job hs.1 _ hs.2

theorem geometry :
    Price (2*b.d + 0.9*b.d) (radial a c s.pair - s.p 2) ∧
    Price (b.d + 0.9*b.d) (angular a c s.pair - s.p 3) := by
  let p' := T.Glide.slide (-s.time) 0 s.p
  have rt : p' 2 = s.p 2 := add_zero _
  have at' : p' 3 = s.p 3 := add_zero _
  have win : p' ∈ Glass.window b.d (a.lensAt c).y :=
    ⟨by rw [rt]; exact hs.1.1, by rw [at', ha.venue.y_eq]; exact hs.1.2⟩
  have lit := ha.venue.lit c
  have inq : s.q ∈ Glass.patch := lit.into_back win
  have eq : (a.lensAt c).port s.q = p' := lit.right win
  constructor
  · have hx := lit.depth inq
    rw [eq, rt] at hx
    simp only [radial, pair]
    rw [← mul_div_cancel₀ (s.p 2) (pow_ne_zero 2 (dilation ha).ne_zero), ← mul_sub]
    ezprice [hx, dilation ha]
  · have hy := lit.angle inq
    rw [eq, at', ha.venue.y_eq] at hy
    simp only [angular, pair]
    rw [add_comm (a.y c), ← sub_sub_eq_add_sub,
      ← mul_div_cancel₀ (s.p 3 - a.y c) (dilation ha).ne_zero,
      mul_assoc, ← mul_sub]
    ezprice [hy, dilation ha]

theorem proxy_err : Price (0.9*b.d) (s.q 3 - proxy a c s.p) := by
  have hy := (s.geometry ha hs).2
  simp only [angular, pair] at hy
  rw [add_comm (a.y c), ← sub_sub_eq_add_sub, ← mul_div_cancel₀ (s.p 3 - a.y c)
    (mul_ne_zero (dilation ha).ne_zero (beta ha c).ne_zero), ← mul_sub] at hy
  unfold proxy
  ezprice [hy, dilation ha, beta ha c]

theorem clock_err (he : Visit a c e) :
    Price (0.2*b.d) (s.arg - s.center) := by
  have eq : s.arg - s.center =
      size a c * Aurora.slope a c (e.hit dims.mark) * (s.q 3 - proxy a c s.p)
      - (s.ξ - a.pulse c e.node.job + size a c * Aurora.vert a s.q) := by
    unfold arg center B Aurora.row shift
    karith
  rw [eq]
  ezprice [ha.pos, size_price ha c, slope ha he dims.mark, s.proxy_err ha hs, (s.slip ha hs).1]

theorem close (hw : Gentle b w) (i) :
    Price (w.pocket b i + 0.2*b.d) (s.target i - s.p i) := by
  have hx := hw.2.1
  have ht := hw.2.2
  obtain ⟨-, h0, h1⟩ := s.slip ha hs
  obtain ⟨h2, h3⟩ := s.geometry ha hs
  have bds : b.tz ≤ 0.5*b.d ∧ b.band ≤ 0.5*b.d ∧ 0 < b.d := by
    eprice [xpos ha]
  have bt : w.time + 0.2*b.d ≤ 0.8*b.d := by
    karith [ht.trans bds.1, bds.2.2]
  have bx (d) : d + w.x + 0.2*b.d ≤ d + 0.9*b.d := by
    karith [hx.trans bds.2.1, bds.2.2]
  fin_cases i
  · rw [← neg_sub]; exact h0.neg.mono bt
  · rw [← neg_sub]; exact h1.neg.mono bt
  · exact h2.mono (bx _)
  · exact h3.mono (bx _)

omit hs in
theorem pulse_le : 8*b.pulse < 0.1*b.d ∧ 0 < b.d := by eprice [xpos ha]

theorem pulse_err [ArcTheory] [ElemTheory] (he : Visit a c e) :
    Price (0.1*b.d) (flash b s.arg - stamp a c e s.ξ s.p) := by
  have dx := s.clock_err ha hs he
  change Price _ (_ - flash b s.center)
  exact ((hol_flash (b := b) s.center).price_sub_disc (fun x _ => flash_price x)
    (mem_disc.mpr (dx.high (by eprice [ha.pos]))) mem_disc_self dx).mono
      (by karith [(pulse_le ha).1])

omit ha

variable (h : Study a c e w F) {r : ℝ} (hp : ∀ v p, Price r (F v p))
include h hp

theorem signal_err [ArcTheory] :
    Price (r + 0.2*b.d) (F s.v s.target - F s.v s.p) := by
  have hol : Hol (F s.v) (box (w.pocket b) s.p) :=
    (h.text.hol s.v s.p).comp ((Hol.const s.v).pair Hol.id)
      (fun _ ht => ⟨mem_disc_self, ht⟩)
  have dx := s.close h.pane hs h.gentle
  have mem : s.target ∈ box (w.pocket b) s.p :=
    fun i => (dx i).high (by eprice [h.pane.pos])
  exact hol.price_sub_box (fun x _ => hp _ x) mem mem_box_self dx

theorem approx [ArcTheory] [ElemTheory] :
    Price (r + 0.1*b.d) (flash b s.arg • F s.v s.target - stamp a c e s.ξ s.p • F s.v s.p) := by
  rw [← sub_add_sub_cancel _ (flash b s.arg • F s.v s.p),
    ← smul_sub, ← sub_smul]
  obtain ⟨hb, hd⟩ := pulse_le h.pane
  exact ((flash_price s.arg).smul (s.signal_err hs h hp)).mono (by karith [hb, hd]) |>.add
    (((s.pulse_err h.pane hs h.visit).smul (hp _ _)).mono (by karith))

end Scene

/-! ## Policies for unmarked legs -/

variable (b) in
def padPair (u : KV 4) : KC :=
  ↑(patch (2*b.pad) (u 0) * patch (2*b.pulse + b.clock) (u 1))

theorem still_eq (echo u) : still b echo u = KC.wave (echo * u 0) * padPair b u := rfl

theorem still_price (echo u) : Price 0 (still b echo u) := by
  unfold still
  zprice [price_patch (2*b.pad) (u 0), price_patch (2*b.pulse+b.clock) (u 1)]

theorem still_lift : Lifts (Function.uncurry (still b)) := by
  unfold Function.uncurry still
  zread [lifts_patch (2*b.pad), lifts_patch (2*b.pulse+b.clock)]

theorem padPair_support {u} (ne : padPair b u ≠ 0) :
    Price (2*b.pad) (u 0) ∧ Price (2*b.pulse+b.clock) (u 1) := by
  unfold padPair at ne
  constructor <;> apply patch_support <;> intro hz <;> exact ne (by simp [hz])

include ha in
theorem still_soft [ElemTheory] (le : b.blank ≤ w.x) (echo) :
    Soft b w echo (still b echo) where
  hol x := by
    simp only [still_eq, ← mul_assoc, ← KC.wave_add, neg_add_cancel, KC.wave_zero, one_mul]
    intro u hu sm
    unfold padPair
    apply Arc.ofK
    apply Arc.mul
    · apply hol_patch _ (x 0) (hu.apply 0)
      intro t ht
      exact mem_disc.mpr ((sm ht 0).mono (show _ ≤ w.x from by eprice [le, ha.pos]))
    · apply hol_patch _ (x 1) (hu.apply 1)
      intro t ht
      exact mem_disc.mpr ((sm ht 1).mono (show _ ≤ w.x+b.clock from by eprice [le, ha.pos]))
  support {u} ne :=
    padPair_support (fun hz => ne (by rw [still_eq, hz, mul_zero]))
  deck {v t} _ u := by
    simp [still]

/-! ## Exact factorization and delivery -/

namespace Scene
variable (s : Scene a c e)

def pads := ∏ i, if i = dims.mark then 1 else padPair b (s.leg i)

theorem all_lamps (k) :
    ∏ i, lamps a c e F k i (s.leg i) =
      msg a c e F k (s.leg dims.mark) * KC.wave (k.2 * s.Y dims.mate) * s.pads := by
  have at_i (i) : lamps a c e F k i (s.leg i) =
      (if i = dims.mark then msg a c e F k (s.leg i) else 1) *
      (if i = dims.mate then KC.wave (k.2 * s.Y i) else 1) *
      (if i = dims.mark then 1 else padPair b (s.leg i)) := by
    unfold lamps
    split
    · subst i; rw [ite_eq_right dims.mate_ne.symm, mul_one, mul_one]
    · rw [still_eq, one_mul]
      split
      · rfl
      · rw [zero_mul, KC.wave_zero]
  simp only [at_i, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, pads]

include ha in
theorem wave (k : K × K) :
    waveZ k s.vars = KC.phase (a.bar c e.node.job (k.1 * b.mz) s.ξ s.p) *
      (KC.wave (k.2 * s.Y dims.mate) * KC.wave (k.2 * (1/2))) := by
  rw [waveZ_prod, s.cash ha, ← KC.wave_add]
  simp only [waveZ, pairZ_k]
  rw [← mul_add]
  rfl

variable (h : Study a c e w F)
include h

/-- Exact reading in terms of the periodically extended signal. -/
theorem factor [FourierTheory] :
    readout a c e F s.ξ s.v s.p =
      flash b s.arg • (s.pads * reel a c e F (s.leg dims.mark) s.vars) := by
  rw [← h.synth, synthZ_apply, ← Study.int_mul, ← integralZ_smul]
  unfold readout
  apply congrArg (integralZ gridZ)
  funext k
  rw [s.wave h.pane]
  change _ * (∏ i, lamps a c e F k i (s.leg i)) = _
  rw [s.all_lamps, msg_eq, show -size a c * s.leg dims.mark 1 = s.arg from rfl]
  rw [smul_eq_mul, KC.smul_def, KC.smul_def]
  karith

theorem reel_sample (ne : s.pads ≠ 0) :
    reel a c e F (s.leg dims.mark) s.vars = F s.v s.target := by
  unfold pads at ne
  have nz := Finset.prod_ne_zero_iff.mp ne dims.mate (Finset.mem_univ _)
  rw [ite_eq_right dims.mate_ne] at nz
  have stay : High 0 (s.Y dims.mate) :=
    (padPair_support nz).1.high (by eprice [h.pane.pos])
  have within : -(1/2) < s.Y dims.mate ∧ s.Y dims.mate < 1/2 := by zprice +sign [stay]
  have hy : s.vars.2 ∈ Set.Icc (0 : K) 1 := by
    change s.Y dims.mate + 1/2 ∈ _
    exact ⟨by karith [within.1], by karith [within.2]⟩
  refine (h.reel_on _ s.vars.1 s.vars.2 hy).trans ?_
  change F s.v (post a c e _ s.vars) = _
  rw [s.diag h.pane h.visit]

theorem pads_one (ne : F s.v s.target ≠ 0) (hi : flash b s.arg ≠ 0) : s.pads = 1 := by
  obtain ⟨hq, hy⟩ := s.located h ne
  apply Finset.prod_eq_one
  intro i _
  split
  · rfl
  · change (↑(patch _ (s.Y i) * patch _ (s.B i)) : KC) = 1
    rw [patch_one ((hy i).high (show 2*b.pad < _ from by eprice [h.pane.pos])),
        patch_one (s.also_flashes h.pane h.visit hq hi i)]
    simp

theorem exact_signal [FourierTheory] :
    readout a c e F s.ξ s.v s.p = flash b s.arg • F s.v s.target := by
  rw [s.factor h]
  by_cases hi : flash b s.arg = 0
  · rw [hi, zero_smul, zero_smul]
  by_cases ne : F s.v s.target = 0
  · by_cases hz : s.pads = 0
    · rw [hz, zero_mul, ne]
    · rw [s.reel_sample h hz, ne, mul_zero]
  · have one := s.pads_one h ne hi
    rw [s.reel_sample h (by rw [one]; exact one_ne_zero), one, one_mul]

end Scene

theorem Study.delivery [ElemTheory] [ArcTheory] [IntegrationTheory] [FourierTheory]
    (h : Study a c e w F) : Delivery a c e w F where
  soft := h.msg_soft
  money := h.msg_money
  mean := h.msg_mean
  price := h.msg_price
  delivered hp ξ hξ v p near := by
    let s : Scene a c e := ⟨ξ, v, p⟩
    rw [show readout a c e F ξ v p = _ from s.exact_signal h]
    exact s.approx ⟨near, hξ⟩ h hp

end Film
end

section
open ZoomCalc Film

theorem blinkLaw [ElemTheory] [ArcTheory] [IntegrationTheory] [FourierTheory]
    [TransferTheory] [FilterTheory] : BlinkLaw where
  blink ha := {
    still_price := still_price
    still_soft := still_soft ha
    still_lift := still_lift
    flash_lift := flash_lift
    flash_price := flash_price
    stamp_lift := stamp_lift ha
    stamp_near := stamp_near ha
    stamp_unit := fun he _ near => stamp_unit ha he near
    msg_liftsOn := msg_liftsOn ha
    deliver := fun he _ hw _ hf focused => Study.delivery ⟨ha, he, hw, hf, focused⟩
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Microwave.blinkLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
