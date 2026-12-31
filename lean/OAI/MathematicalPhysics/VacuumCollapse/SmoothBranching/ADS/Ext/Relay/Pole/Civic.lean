module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Inverse

/-!
# Getting around the cap

Quantitative chart comparisons to and from physical coordinates, and
geometry of a useful range of sites on which we'll work.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VBrace ZoomCalc.Brace

open Ultra ZoomCalc ZoomCalc.Cart Set ZoomCalc.BigZ
open scoped Matrix

variable [Zoom]

/-! ## Two big zones

Two boxes for using the chart. -/

/-- In scaled coordinates. -/
def block : Set (V4 K) :=
  {x | |x 1| ≤ 10 ∧ |x 2| ≤ 10 ∧ |x 3| ≤ 10}

theorem mem_block {x : V4 K} (hx : x ∈ block) :
    |x 1| ≤ 10 ∧ |x 2| ≤ 10 ∧ |x 3| ≤ 10 := hx

theorem block_solid : Solid block :=
  fun _ hx _ hy _ ht =>
    ⟨interp_abs hx.1 hy.1 ht,
     interp_abs hx.2.1 hy.2.1 ht,
     interp_abs hx.2.2 hy.2.2 ht⟩

namespace Bay
variable (B : Bay K)

/-- In physical coordinates. -/
def cone : Set (V4 K) :=
  {X | |B.orient X 1| ≤ 0.2 ∧ |B.orient X 2| ≤ 0.2 ∧ |B.orient X 3 - 3| ≤ 0.2}

theorem orient_sub (b c : V4 K) : B.orient (b-c) = B.orient b - B.orient c :=
  eq_sub_of_add_eq ((B.orient_add ..).symm.trans (congrArg _ (sub_add_cancel ..)))

theorem cone_solid : Solid B.cone := by
  intro x hx z hz t ht
  rw [cone, mem_ofPred, orient_add, orient_smul, orient_sub]
  refine ⟨interp_abs hx.1 hz.1 ht, interp_abs hx.2.1 hz.2.1 ht, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [add_sub_right_comm,
    ← sub_sub_sub_cancel_right (B.orient x 3) (B.orient z 3) 3]
  exact interp_abs hx.2.2 hz.2.2 ht

variable {B}

theorem mem_cone {X : V4 K} (hx : X ∈ B.cone) :
    |B.orient X 1| ≤ 0.2 ∧ |B.orient X 2| ≤ 0.2 ∧ |B.orient X 3 - 3| ≤ 0.2 := hx

theorem cone_pos {X : V4 K} (hx : X ∈ B.cone) :
    0 < B.orient X 3 := by brace [hx.2.2]

theorem cone_radius {X : V4 K} (hx : X ∈ B.cone) :
    gloss.radius X ∈ Icc 2 4 := by
  rw [← B.radius_orient]
  vbrace [mem_cone hx]

theorem pull_unit {X : V4 K} (hx : X ∈ B.cone) {v : V4 K} (hv : size v ≤ 1) :
    size (B.pull X v) ≤ 5 := by
  vbrace expanding [pull, radial, twist]
    [mem_cone hx, cone_radius hx, Sizes.sign B.south, hv, B.orient_orient X]

variable (B)

theorem cart_lifts : Lifts (B.cart gloss) :=
  let ⟨_, l⟩ := B.exists_link
  ⟨_, l.cart⟩

/-- For secant comparisons. -/
def fromCart (X : V4 K) := B.unscale (B.cap gloss X)

namespace Positive
open scoped ZoomCalc.ZRead
variable {B} (h : Positive B)
include h

theorem cap_lifts : LiftsOn (B.cap gloss) B.cone :=
  let ⟨_, l⟩ := B.exists_link
  ⟨_, (l.cap h).mono fun _ hx => (cone_pos hx).ne'⟩

theorem fromCart_lifts : LiftsOn B.fromCart B.cone := by
  have lifts : Lifts (B.unscale) := by
    obtain ⟨r, l⟩ := B.exists_link
    refine ⟨r.unscale, ?_⟩
    unfold Bay.unscale
    zread [model_put, l.p, l.s, l.h, model_y]
  exact h.cap_lifts.post lifts

variable [ArcTheory] [ElemTheory]

theorem fromCart_tip {X} (hx : X ∈ B.cone) (v) :
    Tip X v B.fromCart (B.pull X v) :=
  (((Tip.id X v).cap B (cone_pos hx)).unscale B).set (h.unscale_scale _)

variable [GenericTheory]

theorem pull_le {X} (hx : X ∈ B.cone) (v) :
    size (B.pull X v) ≤ 5 * size v := by
  rw [← (h.fromCart_tip hx v).val]
  exact dif_bound (h.fromCart_tip hx v).hol
    (fun w hw => (h.fromCart_tip hx w).val.symm ▸ pull_unit hx hw) v

theorem cap_lip [IntegrationTheory] {X Y} (hx : X ∈ B.cone) (hy : Y ∈ B.cone) :
    size (B.unscale (B.cap gloss X - B.cap gloss Y)) ≤ 5 * size (X-Y) := by
  have m := B.cone_solid.lip h.fromCart_lifts (fun _ ht => (h.fromCart_tip ht 0).hol)
    (fun _ ht v hv => (h.fromCart_tip ht v).val.symm ▸ pull_unit ht hv)
  rw [show B.unscale = ⇑B.unscaleLinear from rfl, map_sub]
  exact m X hx Y hy

end Positive
end Bay

theorem linear_le [GenericTheory] {L : V4 K → V4 K} {C : K}
    (lin : ∀ (c : K) v, L (c • v) = c • L v)
    (h : ∀ v, size v ≤ 1 → size (L v) ≤ C) (v) : size (L v) ≤ C * size v := by
  have r := size_nonneg v
  rcases r.eq_or_lt with e|e
  · obtain rfl := size_eq_zero.mp e.symm
    have := lin 0 0
    rw [zero_smul, zero_smul] at this
    rw [this, size_zero, mul_zero]
  have i := abs_of_pos (inv_pos.mpr e)
  have f := h ((size v)⁻¹ • v) (by rw [size_smul, i, inv_mul_cancel₀ e.ne'])
  rwa [lin, size_smul, i, inv_mul_le_iff₀ e, mul_comm] at f

namespace Lode.Temper
variable {B : Bay K} {β : ℝ} (h : Temper B β)
include h

theorem r_pos {z} (hz : |z| ≤ 10) : 0 < B.r z := by
  vbrace [h.ee, hz] h.small_e h.small_s

theorem roundtrip {x : V4 K} (hx : x ∈ block) :
    B.cap gloss (B.cart gloss x) = x :=
  h.cap_cart x (h.r_pos hx.1)

theorem cart_in {x Y : V4 K} (hx : x ∈ block)
    (hy : size (Y - B.cart gloss x) ≤ 0.1) : Y ∈ B.cone := by
  have e : size (B.orient Y - B.orient (B.cart gloss x)) ≤ 0.1 := by
    rw [← B.orient_sub]
    vbrace [hy,Sizes.sign B.south]
  rw [Bay.cart, Bay.cartesian, Bay.orient_orient] at e
  rw [Bay.cone, mem_ofPred]
  vbrace [h.ee, mem_block hx, e] h.small_e h.small_s

theorem cart_in' {x : V4 K} (hx : x ∈ block) : B.cart gloss x ∈ B.cone :=
  h.cart_in hx (by rw [sub_self]; vbrace)

theorem velocity_unit {x v : V4 K} (hx : x ∈ block) (hv : size v ≤ 1) :
    size (B.velocity gloss x v) ≤ 5 := by
  vbrace expanding [Bay.velocity] [mem_block hx, hv, h.ee, Sizes.sign B.south]
    h.small_e h.small_s

theorem unscale_unit {v : V4 K} (hv : size v ≤ 1) :
    size (B.unscale v) ≤ 1 := by
  vbrace expanding [Bay.unscale] [hv, h.ee] h.small_e h.small_s

variable [GenericTheory]

theorem scale_le (v) :
    size (B.scale v) ≤ 1 / (B.s * B.h) * size v :=
  linear_le B.scale_smul (fun v hv => by
    vbrace expanding [Bay.scale] [hv, h.ee] h.small_e h.small_s) v

variable [ArcTheory] [ElemTheory]

theorem velocity_le {x : V4 K} (hx : x ∈ block) (v) :
    size (B.velocity gloss x v) ≤ 5 * size v :=
  linear_le (h.velocity_smul _) (fun _ => h.velocity_unit hx) v

theorem cart_lip [IntegrationTheory] : SizeLip 5 (B.cart gloss) block :=
  block_solid.lip (B.cart_lifts.mono (subset_univ _)) (fun _ _ => B.cart_hol _)
    (fun _ hx _ hv => by rw [B.dif_cart]; exact h.velocity_unit hx (h.unscale_unit hv))

end Lode.Temper

/-- Strike the radial component (which needs a different estimate). -/
def leave (v : V4 K) : V4 K :=
  put (v 0) 0 (y v)

theorem leave_smul (c : K) (v : V4 K) : leave (c • v) = c • leave v :=
  ext4 rfl (mul_zero _).symm rfl rfl

theorem leave_size (v : V4 K) :
    size v = max |v 1| (size (leave v)) := by
  rw [Sizes.four, Sizes.four, max_left_comm]
  have e : max 0 (max |v 2| |v 3|) = _ := max_eq_right (le_sup_of_le_left (abs_nonneg _))
  change _ = max |v 1| (max |v 0| (max |(0 : K)| (max |v 2| |v 3|)))
  rw [abs_zero, e]

namespace Lode.Temper
variable [GenericTheory] {B : Bay K} {β : ℝ} (h : Temper B β)
include h

theorem scale_leave (v) :
    size (leave (B.scale v)) ≤ 1 / B.p * size v :=
  linear_le (L := fun v => leave (B.scale v))
    (fun c v => by rw [B.scale_smul, leave_smul])
    (fun v hv => by
      vbrace expanding [leave, Bay.scale] [hv,h.ee] h.small_e) v

theorem leave_le {v : V4 K} {c : K} (hv : size (B.unscale v) ≤ 5*c) :
    size (leave v) ≤ 5 / B.p * c := by
  have e := h.scale_leave (B.unscale v)
  rw [h.scale_unscale] at e
  calc
    _ ≤ 1 / B.p * (5 * c) := e.trans
        (mul_le_mul_of_nonneg_left hv (one_div_nonneg.mpr h.p.le))
    _ = _ := by ring

variable [ArcTheory] [ElemTheory]

theorem dif_cap_leave {X} (hx : X ∈ B.cone) (v) :
    size (leave (difZ (B.cap gloss) X v)) ≤ 5 / B.p * size v := by
  apply h.leave_le
  rw [B.dif_cap _ _ (Bay.cone_pos hx), h.unscale_scale]
  exact h.pull_le hx v

theorem cap_leave [IntegrationTheory] {X Y} (hx : X ∈ B.cone) (hy : Y ∈ B.cone) :
    size (leave (B.cap gloss X - B.cap gloss Y)) ≤ 5 / B.p * size (X-Y) :=
  h.leave_le (h.cap_lip hx hy)

end Lode.Temper

theorem radius_hall (X : V4 K) : Hall.radius X = gloss.radius X := by
  rw [Hall.radius, Hall.length, Sizes.dot3, Tools.radius, sq,sq,sq]
  rfl

open Room.Zones (ray)

theorem radial_ray (X v : V4 K) : radial X v = ray X ⬝ᵥ v := by
  rw [Room.Zones.ray, smul_dotProduct, smul_eq_mul, dot4, radial, div_eq_inv_mul]
  congr 1
  · exact congrArg Inv.inv (radius_hall X).symm
  · rw [Fin.cons_zero, zero_mul, zero_add]; rfl

/-! ## Coordinates in town -/

open Zinc (p ep u)

variable [Grain]

structure City (h : Hall K) (b : Bool) (β : ℝ) : Prop extends
  Lode.Temper (cape h b) β

section
variable (h : Hall K) (b : Bool)

theorem cape_h : (cape h b).h = ep :=
  (map_mul K.real _ _).symm

theorem cape_R (X) :
    (cape h b).cap gloss X 1 = (h.R X - 0.116) / ep := by
  rw [Hall.R, radius_hall, ← cape_h h b]
  rfl

theorem cap_time (X) : (cape h b).cap gloss X 0 = bitSign b * X 0 :=
  Sizes.orient _ _ _

theorem cart_time (x) : (cape h b).cart gloss x 0 = bitSign b * x 0 :=
  Sizes.orient _ _ _
end

namespace City
variable {h : Hall K} {b : Bool} {β : ℝ} (c : City h b β)
include c

theorem p_pos : 0 < p := c.p

theorem ep_pos : 0 < ep := (cape_h h b) ▸ c.h_pos

theorem ep_coin : ExactPrice 0 ep := (cape_h h b) ▸ c.coin_h

theorem cap_R (X) :
    h.R X = 0.116 + ep * ((cape h b).cap gloss X 1) := by
  rw [cape_R, mul_div_cancel₀ _ c.ep_pos.ne', add_sub_cancel]

theorem cap_sub (X Y) :
    h.R X - h.R Y = ep * (((cape h b).cap gloss X - (cape h b).cap gloss Y) 1) := by
  rw [c.cap_R X, c.cap_R Y, add_sub_add_left_eq_sub, ← mul_sub]; rfl

theorem cart_R {x} (hx : x ∈ block) :
    h.R ((cape h b).cart gloss x) = 0.116 + ep * x 1 := by
  rw [c.cap_R, c.roundtrip hx]

theorem cart_sub {x z} (hx : x ∈ block) (hz : z ∈ block) :
    h.R ((cape h b).cart gloss x) - h.R ((cape h b).cart gloss z) = ep * ((x-z) 1) := by
  rw [c.cap_sub, c.roundtrip hx, c.roundtrip hz]

variable [ArcTheory] [ElemTheory]

omit c in
theorem cap_one {X} (hx : X ∈ (cape h b).cone) (v) :
    difZ ((cape h b).cap gloss) X v 1 = (ray X ⬝ᵥ v) / (h.s * ep) := by
  rw [Bay.dif_cap _ _ _ (Bay.cone_pos hx), ← cape_h h b, ← radial_ray]
  rfl

variable [GenericTheory] [IntegrationTheory]
  {X Y : V4 K} (hx : X ∈ (cape h b).cone) (hy : Y ∈ (cape h b).cone)
include hx hy

theorem cap_bound :
    size ((cape h b).cap gloss X - (cape h b).cap gloss Y) ≤
      max (|h.R X - h.R Y| / ep) (5 / p * size (X-Y)) := by
  rw [c.cap_sub, abs_mul, abs_of_pos c.ep_pos, mul_div_cancel_left₀ _ c.ep_pos.ne',
      leave_size]
  exact max_le_max le_rfl (c.cap_leave hx hy)

theorem R_bound : |h.R X - h.R Y| ≤ 5 * size (X-Y) / h.s := by
  rw [le_div_iff₀' (show 0 < h.s from c.s), c.cap_sub, ← cape_h h b,
    ← abs_of_pos (show 0 < h.s from c.s), ← abs_mul, ← mul_assoc]
  exact ((Sizes.size_vec_le _ _).mp (c.cap_lip hx hy)).2 1

theorem cap_price {t} (s : Price t (X-Y)) (r : Price t (h.R X - h.R Y)) :
    Price t ((cape h b).cap gloss X - (cape h b).cap gloss Y) := by
  apply price_size.mp
  refine Price.of_le ?_ (size_nonneg _) (c.cap_bound hx hy)
  zprice [price_size.mpr s, r, c.ep_coin, (show ExactPrice 0 p from c.grain)]

theorem cap_high {t} (s : High t (X-Y)) (r : High t (h.R X - h.R Y)) :
    High t ((cape h b).cap gloss X - (cape h b).cap gloss Y) := by
  obtain ⟨t',e,g⟩ := s.pair r
  exact ⟨t',e,c.cap_price hx hy g.fst g.snd⟩

theorem R_price {t} (s : Price (t+β) (X-Y)) : Price t (h.R X - h.R Y) := by
  refine Price.of_abs_le ?_ ((c.R_bound hx hy).trans (le_abs_self _))
  zprice [price_size.mpr s, (show ExactPrice β h.s from c.cost)]

theorem R_high {t} (s : High (t+β) (X-Y)) : High t (h.R X - h.R Y) := by
  obtain ⟨t',e,g⟩ := s
  exact ⟨t'-β, lt_sub_iff_add_lt.mpr e, c.R_price hx hy ((sub_add_cancel t' β).symm ▸ g)⟩

omit hx hy

theorem cart_price {x z} (hx : x ∈ block) (hz : z ∈ block) {t}
    (s : Price t (x-z)) :
    Price t ((cape h b).cart gloss x - (cape h b).cart gloss z) :=
  price_size.mp (Price.of_le (by zprice [price_size.mpr s])
    (size_nonneg _) (c.cart_lip x hx z hz))

theorem cart_high {x z} (hx : x ∈ block) (hz : z ∈ block) {t}
    (s : High t (x-z)) :
    High t ((cape h b).cart gloss x - (cape h b).cart gloss z) :=
  let ⟨_,e,g⟩ := s
  ⟨_,e,c.cart_price hx hz g⟩

end City

/-! ## Inclination -/

omit [Grain] in
theorem ray_three (X : V4 K) : ray X 3 = X 3 / gloss.radius X := by
  rw [← radius_hall, div_eq_inv_mul]
  rfl

omit [Grain] in
theorem ray_three_le (X : V4 K) (hx : 0 < gloss.radius X) : (ray X 3)^2 ≤ 1 := by
  rw [ray_three, div_pow, div_le_one (pow_pos hx _), Bay.radius_sq]
  exact le_add_of_nonneg_left (by positivity)

namespace City
variable {h : Hall K} {b : Bool} {β : ℝ} (c : City h b β)
include c

theorem u_nn (X : V4 K) : 0 ≤ u X :=
  div_nonneg (K.sqrt_nonneg _) c.p_pos.le

theorem u_sq (X : V4 K) (hx : 0 < gloss.radius X) :
    (p * u X)^2 = 1 - (ray X 3)^2 := by
  rw [Zinc.u, mul_div_cancel₀ _ c.p_pos.ne']
  exact K.sq_sqrt (sub_nonneg.mpr (ray_three_le X hx))

omit c in
theorem secant_sq (x) :
    gloss.secant (p • y x)^2 = 1 + (p * a x)^2 := by
  rw [Pole.secant_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, a, mul_pow, norm_sq, sq p, mul_assoc]

theorem ray_orient {X} (hx : 0 < (cape h b).orient X 3) :
    bitSign b * ray X 3 = 1 / gloss.secant (p • y ((cape h b).cap gloss X)) := by
  have e := (cape h b).orient_cart_third ((cape h b).cap gloss X)
  rw [c.r_cap, c.cart_cap X hx] at e
  have r := hx.trans_le ((cape h b).radius_ge _)
  have d : bitSign b * X 3 = _ := (Sizes.orient (cape h b) X 3).symm
  rw [ray_three, ← mul_div_assoc, d, e, div_right_comm, div_self r.ne']
  rfl

theorem incline {X} (hx : 0 < (cape h b).orient X 3) :
    u X = bitSign b * ray X 3 * a ((cape h b).cap gloss X) := by
  let x := (cape h b).cap gloss X
  let k := gloss.secant (p • y x)
  have t := c.ray_orient hx
  have r := hx.trans_le ((cape h b).radius_ge _)
  have z : (ray X 3)^2 = (1 / k)^2 := by
    rw [← show bitSign b * ray X 3 = 1 / k from t, mul_pow,
      ← sq_abs (bitSign b : K), Sizes.sign, one_pow, one_mul]
  have o : 0 < k := secant_pos _
  rw [t]
  change _ = 1 / k * a x
  apply mul_left_cancel₀ c.p_pos.ne'
  rw [← sq_eq_sq₀ (mul_nonneg c.p_pos.le (c.u_nn X))
    (mul_nonneg c.p_pos.le (mul_nonneg (one_div_nonneg.mpr o.le) (show 0 ≤ a x from norm_nn _))),
    c.u_sq X r, z]
  field_simp
  rw [show k^2 = _ from secant_sq x]
  ring

theorem p_small : Brace.Initial 200 p := by
  change Brace.Initial 200 (cape h b).p
  rw [← c.ee]
  exact ⟨pow_pos c.e _, by brace c.small_e⟩

theorem incline_close {X} (hx : 0 < (cape h b).orient X 3)
    (small : a ((cape h b).cap gloss X) ≤ 20) :
    |u X - a ((cape h b).cap gloss X)| ≤ p := by
  let x := (cape h b).cap gloss X
  rw [c.incline hx, c.ray_orient hx]
  let k := gloss.secant (p • y x)
  have e : k - 1 = (p * a x)^2 / (k+1) := by
    rw [eq_div_iff (by brace [show 1 ≤ k from secant_ge _])]
    linear_combination secant_sq x
  change |1 / k * a x - a x| ≤ p
  rw [← sub_one_mul, div_sub_one (show k ≠ 0 from (secant_pos _).ne')]
  change a x ≤ 20 at small
  brace [e, show 1 ≤ k from secant_ge _, small, show 0 ≤ a x from norm_nn _] c.p_small

theorem cart_u {x} (hx : x ∈ block) :
    |u ((cape h b).cart gloss x) - a x| ≤ p := by
  have pos := Bay.cone_pos (c.cart_in' hx)
  have := c.incline_close pos
  rw [c.roundtrip hx] at this
  exact this (by vbrace [mem_block hx])

theorem upright {X}
    (north : 0 ≤ bitSign b * X 3) (radius : 2.9 ≤ gloss.radius X) (small : u X ≤ 10) :
    2 ≤ (cape h b).orient X 3 ∧ |u X - a ((cape h b).cap gloss X)| ≤ p := by
  let d := bitSign b * ray X 3
  have r : 0 < gloss.radius X := by brace [radius]
  have e : d = bitSign b * X 3 / gloss.radius X := by
    rw [mul_div_assoc, ← ray_three]
  have s : 0 ≤ d := e ▸ (by exact div_nonneg north r.le)
  have dsq : d^2 = 1 - (p * u X)^2 := by
    unfold d
    rw [mul_pow, ← sq_abs (bitSign b : K), Sizes.sign, one_pow, one_mul,
      c.u_sq X r, sub_sub_cancel]
  have hi : 0.99 ≤ d := by
    apply (sq_le_sq₀ (by brace) s).mp
    brace [dsq, small, c.u_nn X] c.p_small
  have n : 2 ≤ (cape h b).orient X 3 := by
    rw [show _ = bitSign b * X 3 from Sizes.orient (cape h b) _ 3,
      ← (eq_div_iff r.ne').mp e]
    brace [radius, hi]
  have pos : 0 < (cape h b).orient X 3 := by brace [n]
  refine ⟨n, c.incline_close pos ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < d by brace [hi])
  change bitSign _ * _ * _ ≤ _
  rw [← c.incline pos]
  brace [small,hi]

theorem cap_near {X z}
    (north : 0 ≤ bitSign b * X 3) (close : |h.R X - 0.116| ≤ z * ep)
    (hz : z ≤ 10) (small : u X ≤ 10) :
    2 ≤ (cape h b).orient X 3 ∧ |(cape h b).cap gloss X 1| ≤ z ∧
      |u X - a ((cape h b).cap gloss X)| ≤ p := by
  have k : |(cape h b).cap gloss X 1| ≤ z := by
    rw [cape_R, abs_div, abs_of_pos c.ep_pos]
    exact (div_le_iff₀ c.ep_pos).mpr close
  have r : 2.9 ≤ gloss.radius X := by
    rw [← c.r_cap X]
    vbrace [k,hz,c.ee] c.small_e c.small_s
  obtain ⟨d,m⟩ := c.upright north r small
  exact ⟨d,k,m⟩

end City

/-! ## Working site

A site is in this cap with room to invert the shot.
-/

structure Site (h : Hall K) (b : Bool) (X : V4 K) : Prop where
  north : 2 ≤ bitSign b * X 3
  mem : |(cape h b).cap gloss X 1| ≤ 0.915 ∧ a ((cape h b).cap gloss X) ≤ 1.45

namespace Site
variable {h : Hall K} {b : Bool} {β : ℝ} {X : V4 K} (s : Site h b X)
include s

theorem pos : 0 < (cape h b).orient X 3 := by
  rw [show _ = bitSign b * X 3 from Sizes.orient (cape h b) _ 3]
  brace [s.north]

theorem unique {b'} (t : Site h b' X) : b = b' := by
  have hs := s.north
  have ht := t.north
  cases b <;> cases b' <;> try rfl
  all_goals
    simp only [bitSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hs ht
    exact False.elim ((show X 3 < X 3 by brace [hs,ht]).false)

theorem holds : (cape h b).cap gloss X ∈ hold := by
  rw [hold, mem_ofPred]; brace [s.mem]

theorem in_block : (cape h b).cap gloss X ∈ block := by
  rw [block, mem_ofPred]; vbrace [s.mem]

variable (c : City h b β)
include c

theorem cart : (cape h b).cart gloss ((cape h b).cap gloss X) = X :=
  c.cart_cap X s.pos

theorem cone : X ∈ (cape h b).cone :=
  s.cart c ▸ c.cart_in' s.in_block

theorem nearby {Y} (hy : size (Y-X) ≤ 0.1) : Y ∈ (cape h b).cone :=
  c.cart_in s.in_block (by rwa [s.cart c])

theorem incline : |u X - a ((cape h b).cap gloss X)| ≤ p :=
  c.incline_close s.pos (by brace [s.mem])

end Site

namespace City
variable {h : Hall K} {b : Bool} {β : ℝ} (c : City h b β)
include c

theorem site {X}
    (north : 0 ≤ bitSign b * X 3)
    (close : |h.R X - 0.116| ≤ 0.915 * ep)
    (small : u X ≤ 1.44) : Site h b X := by
  obtain ⟨n,k,m⟩ := c.cap_near north close (by brace) (by brace [small])
  exact ⟨n.trans (Sizes.orient _ _ _).le, k, by brace [small,m] c.p_small⟩

theorem cart_site {x} (hx : |x 1| ≤ 0.915 ∧ a x ≤ 1.45) :
    Site h b ((cape h b).cart gloss x) := by
  have f : x ∈ block := by rw [block, mem_ofPred]; vbrace [hx]
  refine ⟨le_trans ?_ (Sizes.orient (cape h b) _ 3).le, ?_⟩
  · brace [Bay.mem_cone (c.cart_in' f)]
  · rwa [c.roundtrip f]

theorem quay_site {x} (hx : x ∈ quay) : Site h b ((cape h b).cart gloss x) :=
  c.cart_site (by brace [hx.1,hx.2])

end City

omit [Grain] in section

/-! ## Widths -/

theorem price_of_ten {x : K} (hx : |x| ≤ 10) : Price 0 x :=
  Price.of_abs_le (by zprice []) (hx.trans (le_abs_self _))

theorem block_held {x : V4 K} (hx : x ∈ block) {t} (ht : 0 ≤ t) :
    Held (around t x) t (fun x => x) :=
  let f := Swirl.id t x
  ⟨f.atIdx 0,
   (f.atIdx 1).quiet ht (price_of_ten hx.1),
   (f.atIdx 2).quiet ht (price_of_ten hx.2.1),
   (f.atIdx 3).quiet ht (price_of_ten hx.2.2)⟩

theorem Bay.block_of_cone {B : Bay K} {X} (hx : X ∈ B.cone) : X ∈ block := by
  rw [block, mem_ofPred]
  vbrace [Bay.mem_cone hx, B.orient_orient X, Sizes.sign B.south]

variable [ArcTheory] [ElemTheory]

theorem Lode.Temper.cart_swirl {B : Bay K} {β} (h : Temper B β) {x} (hx : x ∈ block)
    {t} (ht : 0 ≤ t) : Swirl (around t x) t (B.cart gloss) :=
  ((block_held hx ht).cart h).swirl

theorem Bay.hol_radius {B : Bay K} {X} (hx : X ∈ B.cone) :
    Hol gloss.radius (disc 0 X) :=
  ((block_held (Bay.block_of_cone hx) le_rfl).radius
    (le_trans (by brace) (Bay.cone_radius hx).1)).hol

theorem Bay.hol_cap {B : Bay K} {X} (hx : X ∈ B.cone) :
    Hol (B.cap gloss) (disc 0 X) := by
  have f := block_held (Bay.block_of_cone hx) le_rfl
  have g := Hol.smul (.const B.p⁻¹)
    (f.gno B (low_of_one (show 1 ≤ B.orient X 3 by brace [Bay.mem_cone hx]))).hol
  have d : Hol (B.xcoord gloss) (disc 0 X) := by
    unfold Bay.xcoord
    simp only [div_eq_mul_inv]
    exact ((((Bay.hol_radius hx).sub (.const _)).mul (.const _)).sub (.const _)).mul (.const _)
  refine hol_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact (f.orient B).zero.hol
  · exact d
  · exact g.apply 0
  · exact g.apply 1

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
