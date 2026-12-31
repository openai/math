module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch.Trim

/-!
# Cabin geometry for the polar pencils

Here the shot is **central**, not on a fringe patch. We have
its calibration from the firing fan. We give the corresponding
chart and tie it to the masks of `Trim`; this gets us a good,
injective chart on a whole buffer around any paint we'll have
to use. Also the bare and painted shot tests there.

Includes: size margins, matrix of mesh coordinates, rendering at
one snapshot. The `Half.Groom` tests. Then the joint widths, through `Broad`
and `SharpThrough` for the pencil.

Compare ADS rgeo, and the interfaces in `Stagecast.Ward`, `Yard`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VBrace ZoomCalc.Brace ZoomCalc.ZRead

open Ultra ZoomCalc DSL Set ZoomCalc.Cart Geod Stave Silo Paint
open scoped Matrix

variable [Zoom]

/-! ## Positive square at a shot

The transported tile gradient annihilates the central flow.
With the t-coordinate timelike, this suffices for nonnegative
square. We already have nonvanishing from the firing calibration.
-/

section
variable {g : Mat4 K} {p z : V4 K}

private theorem spatial (h : Healthy g) (e : p 0 = 0) (n : p ≠ 0) :
    0 < quadForm g p := by
  have b := Fin.cons_self_tail p
  rw [e] at b
  rw [← b]
  refine h.spatial_pos _ fun f => n ?_
  rw [← b, f]
  exact Fin.cons_self_tail (0 : V4 K)

theorem positive_square (h : Healthy g)
    (n : p ≠ 0) (e : quadForm g p = 0)
    (a : z ⬝ᵥ (g⁻¹ *ᵥ p) = 0) (u : quadForm g z ≠ 0) :
    0 < quadForm g z := by
  have v : p 0 ≠ 0 := fun f => (spatial h f n).ne' e
  let y := z - (z 0 / p 0) • p
  have y0 : y 0 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ v).symm
  have b : p ⬝ᵥ (g⁻¹ *ᵥ z) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.symm.inv.eq, dotProduct_comm]
    exact a
  have c : quadForm g y = quadForm g z := by
    unfold quadForm y at *
    simp only [sub_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, a, b, e, smul_zero, sub_zero]
  rw [← c]
  exact spatial h y0 (fun f => u (by rw [← c, f, quadForm, zero_dotProduct]))

variable {d : Guide K} {a : Coord K} {w : Scale} {p' : ℝ}

theorem normal_last (j : (d.jac a).det ≠ 0) (x : V4 K) :
    (((d.jac a)⁻¹)ᵀ *ᵥ x) ⬝ᵥ d.heading a = x 3 := by
  have c : d.heading a = d.jac a *ᵥ Pi.single 3 1 := by
    rw [Matrix.mulVec_single_one]
    exact Eq.refl _
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, c, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr j), Matrix.one_mulVec,
    dotProduct_single, mul_one]

theorem normal_grad {F : Fan K} (j : (F.guide.jac a).det ≠ 0) :
    F.grad a ⬝ᵥ F.guide.heading a = 0 := by
  have w : (Wing.unit 3).1 = 0 := by funext i; fin_cases i <;> rfl
  rw [Fan.grad, normal_last j]
  change difZ _ _ _ = 0
  rw [w]
  exact difZ_dir_zero _ _

variable [Geod.Theory]

theorem hol_ride (r : d.Ready p' w a) : HolAt d.ride a := by
  have h := r.ride_fair.holAt.fst
  change HolAt (fun b => d.ride b - (d.Z a, 0)) a at h
  have := h.add (.const (d.Z a, 0))
  simp only [sub_add_cancel] at this
  exact this

theorem heading_vel [ArcTheory] (r : d.Ready p' w a) :
    d.heading a = -((d.g (d.Z a))⁻¹ *ᵥ (d.ride a).2) := by
  have := (Tip.ofHol (hol_ride r) (0,1)).fst.val
  rw [r.ride_time] at this
  exact this

theorem ride_null (r : d.Ready p' w a) :
    quadForm (d.g (d.Z a)) (d.ride a).2 = 0 := by
  have h := (r.fire_laws _ mem_disc_self).null
  change ((d.ride a).2 ⬝ᵥ (-((d.g (d.Z a))⁻¹ *ᵥ (d.ride a).2))) / 2 = 0 at h
  rw [dotProduct_neg] at h
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))

theorem grad_square_pos [ArcTheory] {F : Fan K}
    (r : F.guide.Ready p' w a) (j : (F.guide.jac a).det ≠ 0)
    (h : Healthy (F.guide.g (F.guide.Z a)))
    (u : quadForm (F.guide.g (F.guide.Z a)) (F.grad a) ≠ 0) :
    0 < quadForm (F.guide.g (F.guide.Z a)) (F.grad a) := by
  have c := normal_grad j
  rw [heading_vel r, dotProduct_neg, neg_eq_zero] at c
  refine positive_square h ?_ (ride_null r) c u
  intro e
  have b := normal_last j (fun _ => 1)
  rw [heading_vel r, e, Matrix.mulVec_zero, neg_zero, dotProduct_zero] at b
  exact zero_ne_one b

end

/-! ## Raising fees -/

section
variable {p q : ℝ} {w : Scale}

theorem safe_mono {g z s} (h : Safe p w g z s) (e : p ≤ q) :
    Safe q w g z s where
  nonneg := h.nonneg.trans e
  pays :=
    ⟨h.pays.price_x.mono (neg_le_neg e), h.pays.price_p.mono (neg_le_neg e),
      h.pays.low_x.mono e, h.pays.low_p.mono e⟩
  reach := h.reach
  tank := by
    obtain ⟨B,r,L,a,b,c⟩ := h.tank
    exact ⟨B,r,L,a,b,c.mono e⟩
  hol t a := (h.hol t a).mono (fun _ b => High.mono b e)

theorem ready_guide {d : Guide K} {a} (h : d.Ready p w a) (e : p ≤ q) :
    d.Ready q w a where
  wide := h.wide.mono e
  margin :=
    ⟨h.margin.low_det.mono e, h.margin.pos_b, h.margin.low_b.mono e,
      h.margin.pos_delta, h.margin.low_delta.mono e⟩
  safe := safe_mono h.safe e
  symm t a x b := h.symm t a x (High.mono b e)

theorem ready_fringe {f : Fringe K} {d l} (h : f.Ready p d l) (e : p ≤ q) :
    f.Ready q d l where
  wide := h.wide.mono e
  slope l a := h.slope l (High.mono a e)
  bias_j := h.bias_j
  bias_tile := h.bias_tile

end

/-! ## The protected cabin -/

/-- Some room to spare before clamping. -/
def cushion : Set (V4 K) :=
  {c | |c 1| ≤ 0.75 ∧ |c 2| ≤ 0.75 ∧ |c 3| ≤ 0.75}

theorem cushion_subset : cushion ⊆ bunk := by intro c h; brace [h]

theorem berth_cabin : berth ⊆ cabin := by
  intro c h
  change (|c 1| ≤ _ ∧ |c 2| ≤ _) ∧ _
  brace [h]

theorem cushion_cabin : cushion ⊆ cabin :=
  cushion_subset.trans (bunk_subset.trans berth_cabin)

theorem disc_to_bunk {c c' : V4 K} (h : c ∈ cushion) (e : High 0 (c'-c)) :
    c' ∈ bunk := by
  have m i : |c' i - c i| ≤ 0.01 := tiny (e.apply i)
  brace [h, m 1, m 2, m 3]

structure RadiusBox (x : V4 K) : Prop where
  height : |x 1| ≤ 1
  side : size (y x) ≤ 6

section
variable {β : ℝ} {B : Bay K}

theorem run_in (t : Lode.Temper B β) {z : K} (hz : |z| ≤ 1) :
    B.R z ∈ Icc 0.115 0.117 := by
  vbrace [t.ee, hz] t.small_e

theorem distance_in (t : Lode.Temper B β) {z : K} (hz : |z| ≤ 1) :
    B.r z ∈ Icc 2.99 3.01 := by
  unfold Bay.r
  brace [run_in t hz] t.small_e t.small_s

theorem labels_bound (t : Lode.Temper B β) {c} (hc : c ∈ cabin) :
    let a := B.param gloss c
    |a.1 1| ≤ 1 ∧ |a.1 2| ≤ 1 ∧ |a.2| ≤ 1 := by
  change |B.s * B.R (c 1)| ≤ 1 ∧ |B.p * c 2| ≤ 1 ∧
    |B.p * K.sqrt 3 * c 3| ≤ 1
  vbrace [t.ee, cabin_box hc] t.small_e t.small_s

end

variable [Request] [Design] [Forecast]

/-- A snapshot. Through the cabin, geodesy. -/
structure Mug (β w : ℝ) (B : Bay K) (A : Almanac K) (k : Kit K)
    (m : Weft.Pattern K) (f : Half K) : Prop
    extends Drawn B A k m f where
  temper : Lode.Temper B β
  healthy (x) : Healthy (k.fan.g x)
  chamber : Chamber k.fan
  fires {c} : c ∈ cabin → Lode.Fires k.fan β w c (B.param gloss c)

variable {β w : ℝ} {B : Bay K} {A : Almanac K} {k : Kit K}
  {m : Weft.Pattern K} {f : Half K}

namespace Mug
variable (s : Mug β w B A k m f)
include s

variable {c : V4 K} {a : Coord K}

theorem protect (h : 0 < f.ink a) : B.normCoord gloss a ∈ cushion := by
  brace [s.pen h]

theorem firesAt (h : B.normCoord gloss a ∈ cabin) :
    Lode.Fires k.fan β w (B.normCoord gloss a) a := by
  simpa only [s.positive.param_normCoord] using s.fires h

theorem north (h : B.normCoord gloss a ∈ cabin) :
    0 < B.orient (k.fan.guide.Z a) 3 := by
  simpa only [s.bay] using (s.firesAt h).north

theorem position (h : B.normCoord gloss a ∈ cushion) :
    f.win.pos =ᶠ[nhdsZ a] k.fan.guide.Z :=
  Filter.eventually_of_mem (disc_mem_nhdsZ (0+β)) fun _ e =>
    s.pos_bunk (disc_to_bunk h (s.temper.normCoord e))

theorem scaled (c) :
    k.fan.Z c = B.cap gloss (k.fan.guide.Z (B.param gloss c)) := by
  rw [Fan.Z, s.bay]

theorem vector (a) :
    k.fan.Z (B.normCoord gloss a) = B.cap gloss (k.fan.guide.Z a) := by
  rw [s.scaled, s.positive.param_normCoord]

theorem physical (h : B.normCoord gloss a ∈ cabin) :
    k.fan.guide.Z a = B.cart gloss (k.fan.Z (B.normCoord gloss a)) := by
  rw [s.vector, s.positive.cart_cap _ (s.north h)]

theorem box (hc : c ∈ cabin) : RadiusBox (k.fan.Z c) where
  height := by
    have e : |k.fan.Z c 1 - c 1| ≤ _ := ((Sizes.size_vec_le ..).mp (s.chamber.err hc)).2 1
    brace [e, (cabin_box hc).1.1]
  side := (s.chamber.inside hc).trans (by brace)

theorem radius (h : B.normCoord gloss a ∈ cabin) :
    gloss.radius (k.fan.guide.Z a) ∈ Icc 2.99 3.01 := by
  rw [← s.positive.r_cap, ← s.vector]
  exact distance_in s.temper (s.box h).height

theorem space (h : B.normCoord gloss a ∈ cabin) :
    Price 0 (Fin.tail (k.fan.guide.Z a)) := by
  have q (x : V4 K) (h : gloss.radius x ≤ 3.01) :
      Price 0 (Fin.tail x) := by
    have e : |x 1| ≤ 1000 ∧ |x 2| ≤ 1000 ∧ |x 3| ≤ 1000 := by vbrace [h]
    refine price_pi_iff.mpr fun i => price_of_small ?_
    fin_cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  exact q _ (s.radius h).2

theorem labels (h : B.normCoord gloss a ∈ cabin) :
    |a.1 1| ≤ 1 ∧ |a.1 2| ≤ 1 ∧ |a.2| ≤ 1 := by
  simpa only [s.positive.param_normCoord] using labels_bound s.temper h

theorem extent (h : B.normCoord gloss a ∈ cabin) : Price 0 a.2 :=
  price_of_small ((s.labels h).2.2.trans (by brace))

theorem elapsed (h : B.normCoord gloss a ∈ cabin) :
    |B.orient (k.fan.guide.Z a) 0 - a.1 0| ≤ 1 := by
  have e := ((Sizes.size_vec_le ..).mp (s.chamber.err h)).2 0
  rw [s.vector] at e
  exact e.trans (by brace)

theorem size_coord [GenericTheory] (h : B.normCoord gloss a ∈ cabin) :
    size a ≤ 1 + |k.fan.guide.Z a 0| := by
  let x := k.fan.guide.Z a
  change _ ≤ 1 + |x 0|
  have h₁ : |B.orient x 0| = |x 0| := by
    unfold Bay.orient
    split
    · exact abs_neg _
    · rfl
  have h₂ : |a.1 0| ≤ 1 + |x 0| := by
    calc |a.1 0|
      _ = |-(B.orient x 0 - a.1 0) + B.orient x 0| := by rw [neg_sub, sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add
        ((abs_neg _).le.trans (s.elapsed h)) h₁.le)
  have p : (1 : K) ≤ 1 + |x 0| := le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨i,j,l⟩ := s.labels h
  rw [BigZ.size_prod, Sizes.three, Sizes.scalar]
  exact max_le (max_le h₂ (max_le (i.trans p) (j.trans p))) (l.trans p)

theorem square_pos [ArcTheory] [Geod.Theory] (h : B.normCoord gloss a ∈ cabin) :
    0 < f.square a ∧ ExactPrice (-2*β) (f.square a) := by
  have c := s.firesAt h
  unfold Half.square Half.grad
  rw [s.guide, s.fringe]
  exact ⟨grad_square_pos c.guide c.jac.ne_zero (s.healthy _) c.grad.ne_zero, c.grad⟩

theorem token (h : B.normCoord gloss a ∈ cushion) :
    Geod.Token (Lode.cost w) f.shot k.fan.guide k.fan.fringe a := by
  have c := s.firesAt (cushion_cabin h)
  refine ⟨?_, s.position h, ⟨_, c.guide⟩, c.fringe⟩
  rw [← s.guide, ← s.fringe]
  exact ⟨rfl, rfl, rfl, s.hit⟩

theorem tokenBare (h : B.normCoord gloss a ∈ cushion) :
    Geod.Token (Lode.cost w) f.bare.shot k.fan.guide k.fan.fringe a := by
  have t := s.token h
  exact ⟨⟨t.g,t.tile,t.u,t.hit⟩, t.pos, t.guide, t.fringe⟩

theorem calibrated (h : B.normCoord gloss a ∈ cushion) :
    Calibrated B.p f.shot a :=
  s.bay ▸ (s.firesAt (cushion_cabin h)).calibrated _ (s.token h)
    (congrFun s.q _) (congrFun s.p _)

theorem calibratedBare (h : B.normCoord gloss a ∈ cushion) :
    Calibrated B.p f.bare.shot a :=
  s.bay ▸ (s.firesAt (cushion_cabin h)).calibrated _ (s.tokenBare h)
    (congrFun s.q _) (congrFun s.p _)

theorem time (h : B.normCoord gloss a ∈ cabin) :
    ExactPrice 0 (f.guide.heading a 0) := by
  rw [s.guide]
  have t := (s.firesAt h).time
  have u : |k.fan.guide.heading a 0| ∈ Icc 2 4 := by
    simpa only [abs_mul, Sizes.sign, mul_one] using
      (show |k.fan.guide.heading a 0 * bitSign k.fan.bay.south| ∈ Icc 2 4 by brace [t])
  exact ⟨price_of_small (u.2.trans (by brace)), low_abs_iff.mp (low_of_one ((by brace : (1:K) ≤ 2).trans u.1))⟩

theorem growth [GenericTheory] (τ : 0 < f.tau) (ha : 0 < f.ink a) :
    size a ≤ (1 + |f.win.pos a 0| + f.tau⁻¹)^2 := by
  rw [s.pos_ink ha]
  apply (s.size_coord (cushion_cabin (s.protect ha))).trans
  have e := inv_nonneg.mpr τ.le
  exact (le_add_of_nonneg_right e).trans
    (le_self_pow₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right e)) (by decide))

theorem signed (ha : 0 < f.ink a) :
    0 < bitSign B.south * f.win.pos a 3 := by
  rw [s.pos_ink ha]
  have p := s.north (cushion_cabin (s.protect ha))
  rw [Sizes.orient] at p
  exact p

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem left (h : B.normCoord gloss a ∈ cabin) :
    B.param gloss (k.fan.decode (B.cap gloss (k.fan.guide.Z a))) = a := by
  rw [← s.vector, s.chamber.left h, s.positive.param_normCoord]

theorem unique_ink {b} (ha : 0 < f.ink a) (hb : 0 < f.ink b)
    (e : f.win.pos a = f.win.pos b) : a = b := by
  rw [s.pos_ink ha, s.pos_ink hb] at e
  rw [← s.left (cushion_cabin (s.protect ha)), e]
  exact s.left (cushion_cabin (s.protect hb))

theorem unique {b} (ha : f.Check a) (hb : f.Check b)
    (e : f.win.pos a = f.win.pos b) : a = b :=
  s.unique_ink (lit_one (s.ink_check ha)) (lit_one (s.ink_check hb)) e

end Mug

/-! ## The gear -/

/-- Fee schedule for these shots. -/
structure Till (β w : ℝ) (A : Almanac K) (m : Weft.Pattern K) (r : Gear) : Prop where
  beta : 0 ≤ β
  base : β ≤ w
  bid : Lode.cost w ≤ bid r
  eta : β ≤ r.η / 100
  valid : r.Valid
  port : r.port = 1 / 10^8
  tiled : r.tiled = true
  tau_pos : 0 < A.leaflet.tau cell
  tau : ExactPrice r.pitch (A.leaflet.tau cell)
  paid : m.Paid r.stitch (ask r)

variable {r : Gear} {a : Coord K}

namespace Till
variable (t : Till β w A m r)
include t

theorem width : 0 ≤ r.b := t.valid.η_nonneg.trans t.valid.η_le

theorem bid_nn : 0 ≤ Relay.bid r := div_nonneg t.width (by norm_num)

theorem ask_nn : 0 ≤ ask r := div_nonneg t.width (by norm_num)

theorem bid_le : Relay.bid r ≤ ask r :=
  div_le_div_of_nonneg_left t.width (by norm_num) (by norm_num)

theorem pitch : 0 < r.pitch :=
  lt_of_le_of_lt (mul_nonneg (by norm_num) t.width) t.valid.lt_pitch

theorem cost_pitch : Lode.cost w ≤ r.pitch := by
  apply t.bid.trans
  unfold Relay.bid
  linarith only [t.width, t.valid.lt_pitch]

end Till

/-! ## Snapshot tests -/

section
omit [Request] [Design] [Forecast]

theorem echo_refl (f : Half K) (a) : f.Echo a a := by
  constructor <;> intros <;> exact Eq.refl _

theorem dub_refl (f : Half K) (l) : f.Dub r l l where
  launch := ⟨0, fun _ _ => by rw [sub_self, add_zero]; exact ⟨rfl,rfl,rfl⟩⟩
  fringe := ⟨0, fun _ _ => by rw [sub_self, add_zero, add_zero]⟩
  q := rfl
  p := rfl
  theta := by rw [sub_self]; exact IntK.zero
  knit _ := by rw [sub_self]; exact IntK.zero
  mask := by rw [sub_self]; exact IntK.zero
  knit_shift _ := rfl
  fine_shift _ := rfl

end

namespace Mug

variable (s : Mug β w B A k m f) (t : Till β w A m r)
include s t

theorem tau_pos : 0 < f.tau := s.tau.symm ▸ t.tau_pos

theorem fit : f.bare.BaseFit r where
  hit := s.hit
  origin := s.origin
  window := s.window
  tau_pos := s.tau_pos t
  tau := show ExactPrice _ f.tau by rw [s.tau]; exact t.tau
  port := s.port.trans t.port.symm
  port_pos := t.valid.port_pos.trans_eq (t.port.trans s.port.symm)
  port_small := s.port.le.trans (by brace)
  port_low := by
    apply Low.mono (p := 0) _ (le_min t.ask_nn (div_nonneg t.valid.offset_nonneg (by norm_num)))
    change Low _ f.port
    rw [s.port]
    zprice []
  plain e := by rw [t.tiled] at e; cases e
  bias l := by
    change Price _ (f.fringe.bias l)
    rw [s.fringe]
    exact Price.zero

theorem seat [Geod.Theory] [ArcTheory] (h : B.normCoord gloss a ∈ cushion) :
    f.bare.Seat r a := by
  have e := cushion_cabin h
  have c := s.firesAt e
  have d : f.bare.guide = k.fan.guide := s.guide
  have g : f.bare.fringe = k.fan.fringe := s.fringe
  constructor
  · rw [d]
    exact s.position h
  · rw [d]
    exact ⟨_,ready_guide c.guide t.bid⟩
  · rw [d,g]
    exact ready_fringe c.fringe t.bid
  · exact (s.calibratedBare h).center t.valid t.ask_nn (s.port.le.trans (by brace))
  · exact (s.time e).low.mono t.ask_nn
  · obtain ⟨x,y⟩ := s.square_pos e
    have u : -2*β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) t.beta
    exact fun _ => ⟨x, y.low.mono (u.trans t.ask_nn)⟩
  · rw [d]
    exact s.space e

theorem grid (l) : f.bare.Grid r l := by
  have x : f.bare.shot.knit = m.knit := s.knit
  have q : f.bare.shot.mesh l = m.matrix := by
    rw [Lens.Shot.mesh, x]
    exact m.mesh l
  constructor
  · rw [q]
    exact t.paid.price
  · rw [q]
    exact t.paid.det
  · intro d _
    have e : f.bare.knit = m.knit := x
    rw [q,e]
    exact m.knit_add l d

variable [Geod.Theory] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem groom : f.Groom r where
  fit := s.fit t
  seat h := s.seat t (s.protect (lit h))
  grid _ := s.grid t _
  aperture := s.aperture fun _ h =>
    (s.extent (cushion_cabin (s.protect h))).mono (neg_nonpos.mpr t.ask_nn)
  between i := s.between i
  light := s.light_mem
  flag := s.flag_mem
  haze := s.haze_mem
  mark := s.mark_mem
  tag := s.tag_mem
  haze_light i := s.haze_light i
  haze_mark := s.haze_mark
  flag_mark := s.flag_mark
  mark_light _ i := s.mark_light i
  plain e := by rw [t.tiled] at e; cases e
  check := s.ink_check
  echo h j e := by
    rw [s.unique h j e]
    exact echo_refl _ _
  dub h j e := by
    rw [s.unique (s.check_light h) (s.check_light j) e]
    exact dub_refl _ _
  cover := s.cover
  unique i {_ _} h j := s.unique (.inr ⟨i,h⟩) (.inr ⟨i,j⟩)
  growth h := s.growth (s.tau_pos t) (lit_one (s.ink_check (.inr h)))

end Mug

section
variable {B : Bool → Bay K} {k : Bool → Kit K} {f : Bool → Half K}

theorem duo [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    (s : ∀ i, Mug β w (B i) A (k i) m (f i))
    (b : ∀ i, (B i).south = i) (t : Till β w A m r) :
    Half.Duo r f where
  disjoint e := by rw [t.tiled] at e; cases e
  agree {i j a c} e h g := by
    have x : (f i).Check a := .inl (.inr h)
    have y : (f j).Check c := g.imp_left Or.inr
    have u := (s i).signed (lit_one ((s i).ink_check x))
    have v := (s j).signed (lit_one ((s j).ink_check y))
    rw [b i, e] at u
    rw [b j] at v
    have ij : i = j := by
      cases i <;> cases j <;> try rfl
      all_goals
        simp [bitSign] at u v
        exact False.elim (lt_asymm u v)
    subst j
    rw [(s i).unique x y e, sub_self]
    exact IntK.zero

end

/-! ## Rendering -/

section
omit [Request] [Design] [Forecast]

private theorem read_mix {g : Mat2 K} {r : Mat2 ℝ} (h : Reads g r) :
    Reads (mix (swap*axes)⁻¹ g) (mix (swap*axes)⁻¹ r) := by
  have x : Reads (swap (A := K)) swap := by unfold swap; zread
  have y : Reads (axes (A := K)) axes := by unfold axes; zread
  have e : ((swap (A := K))*axes).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    change (0*0-1*1)*(1*1-0*1) ≠ (0:K)
    norm_num
  have q := (x.mul y).inv_mat e
  refine Reads.mul (Reads.mul ?_ h) q
  exact fun i j => q j i

theorem read_matQ : Reads (matQ (A := K)) matQ := read_mix (by zread)

theorem read_matP : Reads (matP (A := K)) matP := read_mix (by zread; norm_num)

end

namespace Mug
variable (s : Mug β w B A k m f) {g : Hy (Kit ℝ)}

include s

theorem bay_positive : k.fan.bay.Positive := by rw [s.bay]; exact s.positive

variable (L : k.Link g)
include L

theorem models_q : Models k.fan.guide.q g.fan.raw.q :=
  fun _ _ _ h => L.bay.start trivial (L.bay.normLabel s.bay_positive trivial h)

theorem models_j : Models k.fan.guide.j g.fan.raw.j := by
  intro x _ y h
  change Reads (![1, _ / _, 0]) (![1, _ / _, 0])
  zread
  · exact L.charge.tilt trivial h
  · exact L.bay.s
  · exact s.bay_positive.s.ne'

theorem models_guide (a) :
    k.fan.guide.Models (Lode.cost w) g.fan.raw a where
  q := fun _ _ _ h => s.models_q L trivial h
  lead := fun _ _ _ h => L.charge.lead trivial h
  j := fun _ _ _ h => s.models_j L trivial h
  g _ _ := fun _ _ _ h => L.g trivial h

variable [Geod.Theory]

theorem read_Z (fine : Geod.Fine (Lode.cost w) g.tau)
    (hc : B.normCoord gloss a ∈ cabin) {d : Hy (Coord ℝ)} (h : Reads a d) :
    Reads (k.fan.guide.Z a) (Geod.Raw.Z g.tau g.fan.raw d) :=
  ((s.firesAt hc).guide.ride_reads (s.models_guide L a) fine h).fst

theorem models_pos (fine : Geod.Fine (Lode.cost w) g.tau) (p : Hy Print) :
    Models f.win.pos (g.raw p).win.pos := by
  rw [s.pos]
  intro a _ d h
  refine s.read_Z L fine ?_ (s.modelClamp L trivial h)
  rw [clamp, s.positive.normCoord_param]
  exact berth_cabin (fence_berth _)

theorem bareRender (fine : Geod.Fine (Lode.cost w) g.tau) (τ : Reads f.tau g.tau)
    (p : Hy Print) (weft : m.Link (Kit.weave p).weft) :
    f.bare.BareRender (g.raw p).bare := by
  have guide : f.bare.guide = k.fan.guide := s.guide
  have fringe : f.bare.fringe = k.fan.fringe := s.fringe
  refine {
    hit := Ev.of_forall (Eq.refl _)
    tau := τ
    port := by
      change Reads f.port (1 / 10^8)
      rw [s.port]
      zread; norm_num
    window := by
      change Reads f.win.tau _
      rw [s.window]
      exact τ
    origin := by
      change Reads f.win.origin _
      rw [s.origin]
      exact Reads.zero
    metric := guide.symm ▸ L.g
    guide_q := guide.symm ▸ s.models_q L
    guide_lead := guide.symm ▸ L.charge.lead
    guide_j := guide.symm ▸ s.models_j L
    tile := fringe.symm ▸ L.bay.tile s.bay_positive.s.ne'
    base := ?_
    tilt := fringe.symm ▸ L.charge.tilt
    focus := fringe.symm ▸ L.charge.focus
    bias := ?_
    pos := s.models_pos L fine p
    q := ?_
    p := ?_
    knit := ?_
    fine := ?_
  }
  · rw [fringe]
    intro _ _ _ h
    exact h.apply 0
  · rw [fringe]
    exact fun _ _ _ _ => Reads.zero
  · change Models f.q _
    rw [s.q]
    exact fun _ _ _ _ => read_matQ
  · change Models f.p _
    rw [s.p]
    exact fun _ _ _ _ => read_matP
  · change Models f.knit _
    rw [s.knit]
    exact weft.knit
  · change Models f.fine _
    rw [s.fine]
    exact weft.fine

theorem render (t : Till β w A m r) {y : Year} (good : A.leaflet.Good y)
    (p : Hy Print) (weft : m.Link (Kit.weave p).weft) :
    f.Render (g.raw p) := by
  have h := (s.linkYear L).leaflet.knob good cell 20000
  have fine : Geod.Fine (Lode.cost w) g.tau := ⟨_,_,h,t.tau,t.pitch,t.cost_pitch⟩
  have τ : Reads f.tau g.tau := by rw [s.tau]; exact h
  exact s.toDrawn.render L p (s.bareRender L fine τ p weft)

end Mug

/-! ## Width for use in the full stave

We budget in two currencies. `w` covered launches and individual
snapshots. Let γ cover normalized reporter motions, including
motion of seam markers. In actual launch coordinates we can then
spend γ+β.

The pose-security hypothesis in normalized coordinates will
come from the boilers controlling local trajectory shifts.
-/

/-- Physical endpoint from normalized coordinates. -/
def scene (B : Bay K) (k : K → Kit K) (z : K × V4 K) :=
  (k z.1).fan.guide.Z (B.param gloss z.2)

structure Company (β w γ : ℝ) (B : Bay K) (A : Almanac K)
    (k : K → Kit K) (m : Weft.Pattern K) (f : K → Half K) : Prop where
  mug (v) : Mug β w B A (k v) m (f v)
  dry : Lode.Dry (fun v => (k v).fan.charge) w
  pulse : UniformZ γ (fun z : K × V4 K => (k z.1).pulse z.2)
  lifts : LiftsOn (fun z : K × V4 K => (k z.1).fan.track z.2) {z | z.2 ∈ berth}
  pose (z : K × V4 K) : z.2 ∈ berth →
    Swirl (around γ z) γ (scene B k)
  margin : 0 ≤ γ
  narrow : Low γ A.width.narrow
  pole : Low γ A.width.pole

structure Afford (β w γ : ℝ) (A : Almanac K) (m : Weft.Pattern K) (r : Gear) : Prop
    extends Till β w A m r where
  labels : γ + β ≤ ask r

variable {γ : ℝ} {k : K → Kit K} {f : K → Half K} {v : K}

namespace Company
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

variable (s : Company β w γ B A k m f) (t : Afford β w γ A m r)

include s

theorem temper : Lode.Temper B β := (s.mug 0).temper

theorem normalize {X : Type} [Arcs X] {S : Span X} {u : ℝ} {a : X → Coord K}
    (h : Swirl S (u + β) a) : Swirl S u (fun x => B.normCoord gloss (a x)) where
  hol := h.thenHol (B.hol_normCoord _)
  moves e := s.temper.normCoord (h.moves e)

include t in
theorem tapestry : Tapestry (ask r) B A k m f where
  draw v := (s.mug v).toDrawn
  glide x := by
    have g := s.normalize ((Swirl.id _ x).snd.mono t.labels)
    exact ⟨g.mono s.margin, fun _ e =>
      .of_high s.temper.coin_h.price s.narrow s.pole ((g.atIdx 1).moves e)⟩
  lifts := s.pulse.lifts
  pulse x := by
    have i := (Swirl.id _ x).mono t.labels
    exact ((i.fst.mono (le_add_of_nonneg_right t.beta)).pair (s.normalize i.snd)).thenHol
      (s.pulse.hol _)

theorem lifts_scene : LiftsOn (scene B k) {z | z.2 ∈ berth} := by
  obtain ⟨_,L⟩ := B.exists_link
  have cart : Lifts (B.cart gloss) := ⟨_, L.cart⟩
  refine (LiftsOn.comp cart s.lifts.fst (fun _ _ => trivial)).congr ?_
  intro z e
  change B.cart gloss ((k z.1).fan.Z z.2) = (k z.1).fan.guide.Z (B.param gloss z.2)
  rw [(s.mug z.1).physical, s.temper.normCoord_param]
  rw [s.temper.normCoord_param]
  exact berth_cabin e

include t in
theorem position [ArcTheory] [ElemTheory] :
    UniformZ (ask r) (fun z : K × Coord K => (f z.1).win.pos z.2) := by
  let move (z : K × Coord K) := (z.1, fence gloss (B.normCoord gloss z.2))
  have eq (z : K × Coord K) : (f z.1).win.pos z.2 = scene B k (move z) :=
    congrFun (s.mug z.1).pos _
  simp only [eq]
  have lift : Lifts move := by
    unfold move
    zmove [lifts_normCoord, lifts_fence] <;> zside
  constructor
  · exact s.lifts_scene.comp lift (fun _ _ => fence_berth _)
  · intro z
    have i := (Swirl.id _ z).mono t.labels
    have q : Swirl (around (ask r) z) γ move :=
      (i.fst.mono (le_add_of_nonneg_right t.beta)).pair
        (swirl_fence s.margin (s.normalize i.snd))
    exact q.thenHol (s.pose _ (fence_berth _)).hol

theorem trajectory (z : K × Coord K) (h : B.normCoord gloss z.2 ∈ berth) :
    Swirl (around (γ + β) z) γ (fun x => (f x.1).bare.guide.Z x.2) := by
  have i := Swirl.id (γ + β) z
  have q := (i.fst.mono (le_add_of_nonneg_right s.temper.beta)).pair (s.normalize i.snd)
  have eq (x : K × Coord K) :
      (f x.1).bare.guide.Z x.2 = scene B k (x.1, B.normCoord gloss x.2) := by
    have g : (f x.1).bare.guide = (k x.1).fan.guide := (s.mug x.1).guide
    rw [g]
    exact (congrArg _ (s.temper.param_normCoord _)).symm
  simp only [eq]
  exact q.thenSwirl (s.pose _ h)

theorem derivative [ArcTheory] (z : K × Coord K) (h : B.normCoord gloss z.2 ∈ berth)
    {d : K × Coord K} (hd : Price 0 d) :
    Price (-β) (difZ (fun x => (f x.1).bare.guide.Z x.2) z d) := by
  let F (x : K × Coord K) := (f x.1).bare.guide.Z x.2
  have q := s.trajectory z h
  have g : Hol F (disc (γ + β) z) := q.hol
  have e := (g.sub (.const (F z))).price_difZ_disc
    (fun _ e => (q.moves e).price) mem_disc_self hd
  rw [((Tip.ofHol (show HolAt F z from ⟨_,g⟩) d).subConst (F z)).val] at e
  exact e.mono (by linarith)

include t in
theorem sharp [ArcTheory] (h : B.normCoord gloss a ∈ berth) :
    Half.Sharp r (fun u => (f u).bare) v a where
  rate p := (s.derivative (v,a) h p).mono (by linarith only [t.eta])
  jac := by
    change Low _ ((f v).guide.jac a).det
    rw [(s.mug v).guide]
    exact ((s.mug v).firesAt (berth_cabin h)).jac.low.mono (t.beta.trans t.eta)

include t in
theorem sharpThrough [ArcTheory] : Half.SharpThrough r f :=
  fun v _ h => s.sharp t ((s.mug v).berth_ink (lit_one ((s.mug v).ink_light h)))

/-! ## Joint launches

The guide position and tile here only care about the bay and
the label. Thus their fairness doesn't need rechecking on joint
disks; the other fields are covered by the dryness assumption.
-/

theorem guide (v) : (f v).bare.guide = (k v).fan.guide := (s.mug v).guide

theorem fringe (v) : (f v).bare.fringe = (k v).fan.fringe := (s.mug v).fringe

theorem q (v l) :
    (k v).fan.guide.q l = B.start gloss (B.normLabel l) := by
  rw [← (s.mug v).bay]
  exact rfl

theorem tile (v) : (k v).fan.fringe.tile = B.tile := by
  rw [← (s.mug v).bay]; rfl

theorem j (v l) :
    (k v).fan.guide.j l = ![1, (k v).fan.charge.tilt l / B.s, 0] := by
  rw [← (s.mug v).bay]; rfl

theorem lifts_q : Lifts (fun z : K × Launch K => (k z.1).fan.guide.q z.2) := by
  obtain ⟨_,L⟩ := B.exists_link
  have g : Lifts (B.start gloss) := ⟨_, L.start⟩
  simp only [s.q]
  have h : Lifts (fun z : K × Launch K => B.normLabel z.2) := by
    zmove [lifts_normLabel]; zside
  exact g.comp h (fun _ _ => trivial)

theorem joint_j : UniformZ (Lode.cost w)
    (fun z : K × Launch K => (k z.1).fan.guide.j z.2) := by
  let x (z : K × Launch K) := (k z.1).fan.charge.tilt z.2
  simp only [s.j]
  change UniformZ _ (fun z => ![1, x z / B.s, 0])
  have h : UniformZ (Lode.cost w) x := s.dry.tilt
  exact ⟨by zmove [h.lifts], fun z => by zmove [h.hol z]; zside⟩

section

variable (e : β ≤ w)
include e

theorem half_cost : β ≤ Lode.cost w / 2 := by
  unfold Lode.cost
  linarith only [e, s.temper.beta]

theorem cost_nn : 0 ≤ Lode.cost w := by
  linarith only [s.temper.beta, s.half_cost e]

theorem fair_dry (z) : FairZ (Lode.cost w) z (fun x : K × Launch K =>
    ((k x.1).fan.charge.lead x.2, (k x.1).fan.charge.tilt x.2, (k x.1).fan.charge.focus x.2)) where
  nonneg := s.cost_nn e
  hol := (s.dry.lead.hol z).pair ((s.dry.tilt.hol z).pair (s.dry.focus.hol z))
  bound _ _ := (s.dry.price ..).mono (by linarith only [s.cost_nn e])

theorem fair_j (z) :
    FairZ (Lode.cost w) z (fun x : K × Launch K => (k x.1).fan.guide.j x.2) where
  nonneg := s.cost_nn e
  hol := s.joint_j.hol z
  bound x _ := by
    rw [s.j]
    have d := (s.dry.price x.1 x.2).snd.fst
    refine price_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact Price.one.mono (neg_nonpos.mpr (s.cost_nn e))
    · exact (d.div s.temper.cost.low).mono (by linarith only [s.half_cost e])
    · exact Price.zero

theorem launch (h : B.normCoord gloss a ∈ cabin) :
    FairZ (Lode.cost w) (v,a.1)
      (fun z => (k z.1).fan.guide.probe ((k v).fan.guide.q a.1) z.2) := by
  have g := ((s.mug v).firesAt h).guide.wide
  unfold Guide.probe at *
  simp only [s.q] at *
  exact (g.fst.pull (z := (v,a.1)) (.snd .id) (fun _ b => High.snd b)).pair
    ((s.fair_dry e _).fst.pair (s.fair_j e _))

theorem warp (h : B.normCoord gloss a ∈ cabin) :
    Fringe.Joint (Lode.cost w) (fun x => (k x).fan.fringe) v a.1 := by
  have g := ((s.mug v).firesAt h).fringe.wide.pull (z := (v,a.1)) (.snd .id)
    (fun _ b => High.snd b)
  have d := (s.fair_dry e (v,a.1)).snd
  constructor
  unfold Fringe.probe at *
  simp only [s.tile] at *
  exact g.fst.pair (g.snd.fst.pair (d.fst.pair (d.snd.pair g.snd.snd.snd.snd)))

end

include t

theorem atSeat (h : B.normCoord gloss a ∈ cabin) :
    Half.AtSeat r (fun x => (f x).bare) v a := by
  constructor
  · simp only [s.guide]
    exact (s.launch t.base h).mono t.bid
  · simp only [s.fringe]
    exact ⟨(s.warp t.base h).launch.mono t.bid⟩

theorem thread (v l) : Half.Thread r (fun x => (f x).bare) v l where
  knit h := by
    have e (x) : (f x).bare.knit = m.knit := (s.mug x).knit
    simp only [e]
    exact t.paid.knit_dif _ h
  fine h := by
    have e (x) : (f x).bare.fine = m.fine := (s.mug x).fine
    simp only [e]
    exact t.paid.fine_dif _ h

variable [ArcTheory] [ElemTheory]

theorem platform : Half.Platform r (fun x => (f x).bare) where
  tau x y := (s.mug x).tau.trans (s.mug y).tau.symm
  guide_q := by simp only [s.guide]; exact s.lifts_q
  guide_lead := by simp only [s.guide]; exact s.dry.lead.lifts
  guide_j := by simp only [s.guide]; exact s.joint_j.lifts
  tile := by
    simp only [s.fringe, s.tile, Bay.tile]
    exact ⟨by zmove, fun _ => by zmove⟩
  base := by
    simp only [s.fringe]
    change UniformZ _ (fun z : K × Launch K => z.2 0)
    exact ⟨by zmove, fun _ => by zmove⟩
  tilt := by
    simp only [s.fringe]
    exact ⟨s.dry.tilt.lifts, fun x => (s.dry.tilt.hol x).mono (disc_anti t.bid)⟩
  focus := by
    simp only [s.fringe]
    exact ⟨s.dry.focus.lifts, fun x => (s.dry.focus.hol x).mono (disc_anti t.bid)⟩
  bias := by
    simp only [s.fringe]
    change UniformZ _ (fun _ => 0)
    exact ⟨by zmove, fun _ => .const _⟩
  pos := s.position t
  q := by
    have e (x) : (f x).bare.q = fun _ => matQ := (s.mug x).q
    simp only [e]
    exact ⟨by zmove, fun _ => .const _⟩
  p := by
    have e (x) : (f x).bare.p = fun _ => matP := (s.mug x).p
    simp only [e]
    exact ⟨by zmove, fun _ => .const _⟩
  knit := by
    have e (x) : (f x).bare.knit = m.knit := (s.mug x).knit
    simp only [e]
    exact m.uniform_knit
  fine := by
    have e (x) : (f x).bare.fine = m.fine := (s.mug x).fine
    simp only [e]
    exact m.uniform_fine

variable [Geod.Theory] [GenericTheory] [IntegrationTheory]

theorem broad : Half.Broad r f where
  groom v := (s.mug v).groom t.toTill
  platform := s.platform t
  atSeat h := s.atSeat t (cushion_cabin ((s.mug _).protect (lit h)))
  thread _ := s.thread t _ _
  tag := (s.tapestry t).tag
  ink := (s.tapestry t).ink
  light := (s.tapestry t).light
  flag := (s.tapestry t).flag
  mark := (s.tapestry t).mark
  haze := (s.tapestry t).haze
  canvas := (s.tapestry t).canvas
  hinge := (s.tapestry t).hinge
  plus := (s.tapestry t).plus
  minus := (s.tapestry t).minus
  shine := (s.tapestry t).shine

end Company

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch
