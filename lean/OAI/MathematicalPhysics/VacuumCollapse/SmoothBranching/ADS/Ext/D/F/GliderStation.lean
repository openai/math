module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderFolio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Geometry of emission stations

Placement and glider data at all the slot loci in a kiosk.
Given the kiosk conditions and the placement, we show the assumptions
for ray normalization as well as the geometric inputs for the frequency
choice.

We also work with the moving charts of the stations here.
Coordinate systems:
* pocket `u`, coordinates T,Z,x,y
* annular `b.pocket u`, coordinates t,z,p,s
* Gaussian, at a station
* moving
* penrose `X`.
In particular we need to keep track rather finely of the correspondence
between radial distances at the station in the two end systems.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice XPay ZoomCalc.ZMove ZoomCalc.ZMove.Side
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J

namespace Glider

/-- Kiosk hypotheses. -/
structure Planted (k : Kiosk) : Prop extends Prepared k.c, k.c.Valid where
  good : ∃ H, k.Good H

variable {k : Kiosk} (h : Planted k) (i : k.Stop)

namespace Planted

local notation "ω" => k.c.ω
local notation "ε" => geo k.c.y
local notation "budget" => k.c.y.pos

lemma α_sq : k.c.penScale ^ 2 = mon ω := by
  rw [Chance.penScale, sq, ← mon_add]
  congr 1
  ring

include h

lemma slot : ExactPrice (ω * 0.275) (k.xSlot i) := by
  obtain ⟨_, g⟩ := h.good
  dprice budget [g.spread i]

lemma close : |k.xSlot i - k.center| ≤ 0.0001 * k.center := by
  rw [show (0.0001 : K) = (1 / 10000) by norm_num]
  obtain ⟨_, g⟩ := h.good
  refine (((g.spread i).high (show ω * 0.275 < _ by xpay budget [])).abs_lt ?_).le.trans
    (abs_of_pos (mul_pos (by norm_num) (mon_pos _))).le
  dprice budget []

lemma slot_pos : 0 < k.xSlot i := by
  have := abs_le.mp (h.close i)
  linarith only [this.1, show 0 < k.center from mon_pos _]

lemma x_locus : k.c.b.x (k.locus i) = k.xSlot i :=
  k.c.b.x_atDepth h.regular.a.pos.ne' _

lemma lift_locus : Lifts k.locus := by
  obtain ⟨_, g⟩ := h.good
  unfold Kiosk.locus Ann.atDepth
  zmove [g.lift_x]

lemma placed_locus : ∃ z : Spot K, z.EOK k.c.b.toSpine k.c.m k.c.f (k.locus i) := by
  obtain ⟨z, z_ok⟩ := h.placed
  refine ⟨z, z_ok.e ?_ ?_⟩ <;>
    rw [h.x_locus i, ← abs_of_pos (h.slot_pos i)]
  · exact ((h.slot i).low.mon_lt_abs (by xpay budget [])).le
  · exact ((h.slot i).price.high (by xpay budget [])).abs_lt_mon.le

lemma quiet : k.c.b.Quiet (k.locus i) :=
  (h.placed_locus i).choose_spec.quiet

lemma near : k.c.b.Near (k.locus i) :=
  h.regular.quiet_near (h.quiet i)

lemma wide : k.c.b.Wide (k.locus i) :=
  h.regular.near_wide (h.near i)

lemma healthyAt (X : KV 4) (e : X 2 = k.locus i) :
    Healthy (k.c.b.gCart (k.c.b.chart X)) := by
  have d : X ∈ k.c.b.band := show k.c.b.Wide (X 2) by rw [e]; exact h.wide i
  apply h.healthy
  rw [Ann.level, h.regular.pitch_chart d, e, h.x_locus i]
  change |k.xSlot i| ≤ 1e-14 * (mon k.c.db) ^ 2
  rw [show (1e-14 : K) = 1 / 100000000000000 by norm_num]
  have hpos := mon_pos k.c.db
  refine (((h.slot i).price.high (show 2 * k.c.db < _ by xpay budget [])).abs_lt ?_).le.trans
    (abs_of_pos (by positivity)).le
  have hconst : ExactPrice 0 ((1 : K) / 100000000000000) := by dprice []
  rw [sq]
  simpa only [zero_add, two_mul] using
    (hconst.mul ((ExactPrice.mon k.c.db).mul (ExactPrice.mon k.c.db))).low

lemma emission_valid : k.emission.Valid := by
  have e : ε ≤ k.emission.geo := by
    change _ ≤ k.c.f * (k.c.m.v 241.8 : ℝ)⁻¹
    xpay budget []
  refine
    { scene := ⟨mon_pos _, h.regular.toRegular.mono e, h.flown.mono e, h.regular.a.mono e⟩
      linked := ⟨_, h.link.choose_spec.toLink⟩
      center_price := (Price.mon (ω * 0.275)).mono ?_
      center_low := (ExactPrice.mon (ω * 0.275)).low.mono ?_
      lifts := h.lift_locus
      close := ?_
      spaced := ?_
      gap := h.placed_locus
      healthy := h.healthyAt }
  · change ω * 0.274 ≤ _
    xpay budget []
  · change _ ≤ ω * 0.276
    xpay budget []
  · intro i
    change |k.c.b.x (k.locus i) - k.center| ≤ _
    rw [h.x_locus i]
    exact h.close i
  · intro i j ne
    change Low (ω * _) (k.c.b.x (k.locus i) - k.c.b.x (k.locus j))
    rw [h.x_locus i, h.x_locus j]
    exact (h.good.choose_spec.spacing ne).mono (by xpay budget [])

lemma slope_valid : (k.slope i).Valid ε :=
  h.flown.frame h.regular.toRegular (h.quiet i) (mon_pos _)

/-! ### Court -/

lemma wide_dag : k.c.b.Wide k.c.b.pdag := by
  apply h.regular.near_wide
  apply h.regular.quiet_near
  unfold Spine.Quiet
  exact h.regular.pdag.trans_lt (by linarith only [h.regular.quiet.pos])

lemma cu_aux {p} (w : k.c.b.Wide p) : 0 < k.c.b.cu p :=
  div_pos h.regular.vz.pos (lt_trans (by norm_num) (h.regular.ℓ_pos w).1)

section
omit [Request] [Design] [Forecast] h

lemma bright_app {x : K} : Bright x ↔ Plane.Appreciable x := by
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    exact ⟨s, hs, by rintro rfl; exact h hs⟩
  · rintro ⟨s, hs, ne⟩
    exact ⟨hs.limited, fun g => ne (hs.uniq g)⟩

private lemma app_half {x : K} (l : 1 / 2 ≤ x) (u : x ≤ 2) : Plane.Appreciable x := by
  have t : Shadows (2 : K) 2 := .ofNat _
  have z := Shadows.one.div t (by norm_num)
  obtain ⟨s, hs⟩ := z.limited.squeeze t.limited l u
  exact ⟨s, hs, (lt_of_lt_of_le (by norm_num) (z.le hs l)).ne'⟩

end

lemma G_pos : 0 < k.c.G := by
  have g := (mon_pos _).trans_le h.G_lo
  exact pos_of_mul_pos_left (pos_of_mul_pos_left g (h.cu_aux h.wide_dag).le) h.mz_pos.le

lemma app_ℓ {p} (w : k.c.b.Wide p) : Plane.Appreciable (k.c.b.ℓ p) := by
  obtain ⟨l, u⟩ := h.regular.ℓ_pos w
  exact app_half l.le u.le

lemma bright : Bright ((k.slope i).α ^ 2 * (k.slope i).cu * (k.c.G * k.c.mz)) := by
  apply bright_app.mpr
  have md : mon (-ω) * mon ω = 1 := by
    rw [← mon_add, neg_add_cancel, mon_zero]
  have a : Plane.Appreciable (k.c.G * k.c.mz * k.c.b.cu k.c.b.pdag * mon ω) := by
    refine app_half ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right h.G_lo (mon_pos _).le)
      rw [md]
      norm_num
    · refine (mul_le_mul_of_nonneg_right h.G_hi (mon_pos ω).le).trans ?_
      rw [mul_assoc, md, mul_one]
  change Plane.Appreciable (k.c.penScale ^ 2 * k.c.b.cu (k.locus i) * _)
  rw [α_sq]
  have d := h.app_ℓ h.wide_dag
  refine (congrArg Plane.Appreciable ?_).mp ((a.mul d).mul (h.app_ℓ (h.wide i)).inv)
  unfold Spine.cu
  rw [mul_right_comm (_ * _ * _) (mon ω), mul_assoc (_ * _) (_ / _), div_mul_cancel₀ _ d.ne]
  ring

lemma bounds [PlaneTheory] : (k.base i).Bounds :=
  (h.slope_valid i).plane.bounds

lemma seat [PlaneTheory] : Seated (k.slope i) ω := by
  have r : ε ≤ ω * 1e-12 := by xpay budget []
  refine ⟨(h.flown.mono r).flights (h.near i), h.cu_aux (h.wide i),
    bright_app.mpr (h.bounds i).c, (h.bounds i).Φ.limited, (h.bounds i).Ω, ?_⟩
  obtain ⟨z, hz⟩ := h.placed_locus i
  refine ⟨z.e, ?_⟩
  have p : (k.slope i).Φ = _ := h.flown.phi (h.quiet i)
  have b : (k.slope i).Ω = _ := h.flown.omega (h.quiet i)
  rw [p, b]
  exact ⟨hz.gap, Price.of_mon hz.hi, (ExactPrice.mon _).low.of_abs_le
    ((abs_of_pos (mon_pos _)).le.trans hz.lo)⟩

lemma lift_inv_ℓ : Lifts fun i => (k.c.b.ℓ (k.locus i))⁻¹ :=
  (h.regular.ℓ_reg.lifts.comp h.lift_locus (fun {_} _ => h.wide _)).inv
    (fun i _ => (h.app_ℓ (h.wide i)).ne)

lemma lift_ct : Lifts fun i => (k.slope i).ct := by
  change Lifts fun i => k.c.b.ct (k.locus i)
  unfold Spine.ct
  zmove [h.lift_inv_ℓ]

lemma lift_cz : Lifts fun i => (k.slope i).cz := by
  change Lifts fun i => k.c.b.cz (k.locus i)
  unfold Spine.cz Spine.E
  zmove [h.lift_inv_ℓ, h.lift_locus]

lemma lift_cu : Lifts fun i => (k.slope i).cu := by
  change Lifts fun i => k.c.b.cu (k.locus i)
  unfold Spine.cu
  zmove [h.lift_inv_ℓ]

lemma lift_dz : Lifts fun i => (k.slope i).dz :=
  h.regular.dz_reg.lifts.comp h.lift_locus (fun {_} _ => h.wide _)

lemma lift_τ : Lifts fun i => (k.slope i).τ :=
  h.regular.τ_reg.lifts.comp h.lift_locus (fun {_} _ => h.wide _)

lemma lift_A : Lifts fun z : k.Stop × K => (k.base z.1).A z.2 :=
  h.link.choose_spec.A.lifts.comp ((LiftsOn.id.fst.post h.lift_locus).pair LiftsOn.id.snd)
    (fun {_} _ => h.wide _)

lemma lift_B : Lifts fun z : k.Stop × K => (k.base z.1).B z.2 :=
  h.link.choose_spec.B.lifts.comp ((LiftsOn.id.fst.post h.lift_locus).pair LiftsOn.id.snd)
    (fun {_} _ => h.wide _)

lemma lift_C : Lifts fun z : k.Stop × K => (k.base z.1).C z.2 :=
  h.link.choose_spec.C.lifts.comp ((LiftsOn.id.fst.post h.lift_locus).pair LiftsOn.id.snd)
    (fun {_} _ => h.wide _)

lemma lift_ξ : Lifts fun z : k.Stop × K => (k.base z.1).ξ z.2 :=
  h.link.choose_spec.ξ.lifts.comp ((LiftsOn.id.fst.post h.lift_locus).pair LiftsOn.id.snd)
    (fun {_} _ => h.wide _)

lemma lift_ρ : Lifts fun z : k.Stop × K => (k.base z.1).ρ z.2 :=
  h.link.choose_spec.ρ.lifts.comp ((LiftsOn.id.fst.post h.lift_locus).pair LiftsOn.id.snd)
    (fun {_} _ => h.wide _)

lemma court [PlaneTheory] [IntegrationTheory] [GenericAPI.FubiniTheory] : Court k := by
  refine
    { G := h.G_pos
      mz := h.mz_pos
      small := h.mz_price.mono (by xpay budget [])
      bright := h.bright
      time := h.time
      seat i := h.seat i
      ct := h.lift_ct
      cz := h.lift_cz
      cu := h.lift_cu
      dz := h.lift_dz
      τ := h.lift_τ
      c := ?_
      Φ := (h.link.choose_spec.Φ.lifts.comp h.lift_locus (fun {_} _ => h.wide _)).congr
        (fun {_} _ => (h.flown.phi (h.quiet _)).symm)
      Ω := (h.link.choose_spec.Ω.lifts.comp h.lift_locus (fun {_} _ => h.wide _)).congr
        (fun {_} _ => (h.flown.omega (h.quiet _)).symm) }
  unfold Plane.c Plane.W Plane.f
  simp only [div_eq_mul_inv]
  apply LiftsOn.mul _ (.const _)
  apply LiftsOn.integralZ_finite
  zmove [h.lift_A, h.lift_B, h.lift_ξ] <;> try zside
  exact fun z _ => pow_ne_zero _ ((h.bounds z.1).A_unit z.2).ne

end Planted

end Glider

/-! ## Maps -/

namespace Kiosk
variable (k : Kiosk) (i : k.Stop)

local notation "ε" => geo k.c.y

def zone : Set K4 := {u | Price (3 * ε) (u 2 / k.c.b.a)}
def tube : Set K4 := {v | Price (3 * ε) (v 2)}
def shaft : Set K4 := {X | dil k.c.penScale X ∈ k.tube}

/-- Pocket to Gaussian. -/
def normal (u : K4) : K4 := k.c.b.ungauss (k.locus i) (k.c.b.pocket u)

/-- Moving to Gaussian. -/
def ride (v : K4) : K4 :=
  let s := k.slope i
  ![s.ct * v 0 + s.τ * v 3, s.cz * v 0 + s.cu * v 1 + s.dz * v 3, v 2, v 3]

def unride (z : K4) : K4 :=
  let s := k.slope i
  let y := (z 0 - s.τ * z 3) / s.ct
  ![y, (z 1 - s.dz * z 3 - s.cz * y) / s.cu, z 2, z 3]

/-- Pocket to moving. -/
def inward (u : K4) : K4 := k.unride i (k.normal i u)

/-- Moving to pocket. -/
def outward (v : K4) : K4 := k.c.b.unpocket (k.c.b.gauss (k.locus i) (k.ride i v))

/-- Pocket to Penrose. -/
def see (u : K4) : K4 := dil k.c.penScale⁻¹ (k.inward i u)

/-- Penrose to pocket. -/
def read (X : K4) : K4 := k.outward i (dil k.c.penScale X)

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "ε" => geo k.c.y
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

omit [Request] [Design] [Forecast] in
lemma dil_twice {x y : K} (hy : x * y = 1) (u : K4) : dil x (dil y u) = u := by
  apply funext; apply byFour <;>
    simp only [dil, dilWeight, getFour, ← mul_assoc, ← mul_pow, hy, one_mul, one_pow]

lemma dil_left (u : K4) : dil α⁻¹ (dil α u) = u :=
  dil_twice (inv_mul_cancel₀ (mon_pos _).ne') u

lemma dil_right (u : K4) : dil α (dil α⁻¹ u) = u :=
  dil_twice (mul_inv_cancel₀ (mon_pos _).ne') u

lemma see_3 (u : K4) : k.see i u 3 = k.normal i u 3 :=
  one_mul _

include h

lemma ride_unride (z : K4) : k.ride i (k.unride i z) = z := by
  have := (h.slope_valid i).drift
  apply funext; apply byFour <;>
    simp only [ride, unride, getFour, mul_div_cancel₀ _ this.ct_ne,
      mul_div_cancel₀ _ this.cu_ne] <;> ring

lemma unride_ride (v : K4) : k.unride i (k.ride i v) = v := by
  have := (h.slope_valid i).drift
  apply funext; apply byFour <;>
    simp only [ride, unride, getFour, add_sub_cancel_right, mul_div_cancel_left₀ _ this.ct_ne,
      add_sub_cancel_left, mul_div_cancel_left₀ _ this.cu_ne]

lemma slot_zone : Price (3 * ε) (k.xSlot i / k.c.b.a) := by
  rw [div_eq_mul_inv]
  exact ((h.slot i).price.mul h.regular.a.inv).mono (by xpay budget [])

lemma pocket_zone (u : K4) : u ∈ k.zone ↔
    Price (3 * ε) (k.c.b.pocket u 2 - k.locus i) := by
  change Price (3 * ε) (u 2 / k.c.b.a) ↔ Price _ ((_ + _ / _) - (_ + _ / _))
  rw [add_sub_add_left_eq_sub]
  constructor
  · exact (·.sub (h.slot_zone i))
  · intro b
    simpa only [sub_add_cancel] using b.add (h.slot_zone i)

omit h [Request] [Design] [Forecast] in
lemma low_pos {x : K} {p : ℝ} (g : Pos p x) : Low p x := by
  simpa only [neg_neg, inv_inv] using g.inv.inv (inv_ne_zero g.pos.ne')

omit h in
lemma tiny {x y : K} (m : Price (3 * ε) x) (g : Pos ε y) : |x| < y :=
  ((m.high (by xpay budget [])).abs_lt (low_pos g)).trans_eq (abs_of_pos g.pos)

variable {u v X : K4}

lemma zone_udom (m : u ∈ k.zone) : (k.locus i, k.c.b.pocket u) ∈ k.c.b.udom :=
  ⟨h.near i, tiny ((h.pocket_zone i _).mp m) h.regular.near⟩

lemma tube_gdom (m : v ∈ k.tube) : (k.locus i, v) ∈ k.c.b.gdom :=
  ⟨h.near i, tiny m h.regular.near⟩

lemma out_in (m : u ∈ k.zone) : k.outward i (k.inward i u) = u := by
  rw [outward, inward, h.ride_unride, normal,
    h.regular.gauss_ungauss (h.zone_udom i m), h.regular.unpocket_pocket]

lemma in_out (m : v ∈ k.tube) : k.inward i (k.outward i v) = v := by
  have g := h.tube_gdom i (v := k.ride i v) m
  rw [inward, outward, normal, h.regular.pocket_unpocket, h.regular.ungauss_gauss g,
    h.unride_ride]

lemma read_see (m : u ∈ k.zone) : k.read i (k.see i u) = u := by
  rw [Kiosk.read, see, dil_right, h.out_in i m]

lemma see_read (m : X ∈ k.shaft) : k.see i (k.read i X) = X := by
  rw [Kiosk.read, see, h.in_out i m, dil_left]

lemma inward_cost (m : u ∈ k.zone) {p} (g : Price p (k.c.b.pocket u 2 - k.locus i)) :
    Price p (k.inward i u 2) := by
  have z := h.regular.ungauss_n (h.zone_udom i m)
  rw [abs_sub_comm (k.locus i) _] at z
  have e := g.of_abs_le (z.trans (div_le_self (abs_nonneg _) (by norm_num)))
  have e' := e.sub g
  rwa [sub_sub, sub_add_sub_cancel, sub_self, sub_zero] at e'

lemma outward_cost (m : v ∈ k.tube) {p} (g : Price p (v 2)) :
    Price p (k.c.b.pocket (k.outward i v) 2 - k.locus i) := by
  rw [outward, h.regular.pocket_unpocket]
  change Price p (k.ride i v 2) at g
  have z := h.regular.gauss_n (h.tube_gdom i (v := k.ride i v) m)
  have e := g.of_abs_le (z.trans (div_le_self (abs_nonneg _) (by norm_num)))
  have e' := e.sub g
  rwa [sub_sub, sub_add_cancel] at e'

lemma inward_mem (m : u ∈ k.zone) : k.inward i u ∈ k.tube :=
  h.inward_cost i m ((h.pocket_zone i _).mp m)

lemma outward_mem (m : v ∈ k.tube) : k.outward i v ∈ k.zone :=
  (h.pocket_zone i _).mpr (h.outward_cost i m m)

lemma see_mem (m : u ∈ k.zone) : k.see i u ∈ k.shaft := by
  change dil _ _ ∈ k.tube
  rw [see, dil_right]
  exact h.inward_mem i m

lemma read_mem (m : X ∈ k.shaft) : k.read i X ∈ k.zone :=
  h.outward_mem i m

omit h in
lemma across (u : K4) : k.across i (u 2) =
    α⁻¹ * (k.c.b.pocket u 2 - k.locus i) := by
  change (_ - _) / (_ * _) = _ * ((_ + _ / _) - (_ + _ / _))
  rw [add_sub_add_left_eq_sub, ← sub_div, ← div_div, inv_mul_eq_div]

omit h [Request] [Design] [Forecast] in
lemma scale_iff {x : K} {w} (e : ExactPrice w x) (p : ℝ) (y : K) :
    Price p (x * y) ↔ Price (p - w) y := by
  constructor
  · intro t
    rw [sub_eq_neg_add]
    simpa only [inv_mul_cancel_left₀ e.ne_zero] using e.inv.price.mul t
  · intro t
    simpa only [add_sub_cancel] using e.price.mul t

lemma see_cost (m : u ∈ k.zone) (p : ℝ) :
    Price p (k.see i u 2) ↔ Price p (k.across i (u 2)) := by
  rw [across]
  change Price _ (α⁻¹ * k.inward i u 2) ↔ _
  have e := (ExactPrice.mon (ω * 0.5)).inv
  rw [scale_iff e, scale_iff e]
  constructor
  · intro t
    have z := h.outward_cost i (h.inward_mem i m) t
    rwa [h.out_in i m] at z
  · exact h.inward_cost i m

lemma read_cost (m : X ∈ k.shaft) (p : ℝ) :
    Price p (k.across i (k.read i X 2)) ↔ Price p (X 2) := by
  rw [← h.see_cost i (h.read_mem i m), h.see_read i m]

/-! ## Widths -/

local notation "γ" => k.c.dfee

lemma rg : k.c.b.Regular γ :=
  h.regular.mono (by xpay budget [])

lemma fly : k.c.b.Flown γ :=
  h.flown.mono (by xpay budget [])

lemma drift : (k.slope i).toDrift.Valid γ :=
  h.fly.flights (h.near i)

lemma red : ExactPrice 0 k.c.b.red := by
  rw [h.regular.red]
  exact (Shadows.ofNat 3).sqrt.exactPrice (by positivity)

lemma unit : Pos γ k.c.b.pocketUnit := by
  have z := h.regular.len
  have a := h.regular.a
  unfold Spine.pocketUnit
  refine ⟨h.regular.pocketUnit_pos, (z.val.div (low_pos a)).mono (by xpay budget []), ?_⟩
  rw [inv_div]
  exact (a.val.div (low_pos z)).mono (by xpay budget [])

variable [ArcTheory]

section
omit h [Request] [Design] [Forecast]
variable {U : Set K4} {f : K4 → K} {c : K} {r s : ℝ}

lemma left (ns : 0 ≤ s) (p : Price (-s) c) (e : ShiftRate (r - s) U f) :
    ShiftRate r U (fun u => c * f u) := by
  simpa only [sub_add_cancel, smul_eq_mul] using e.const_smul p ns

lemma right (ns : 0 ≤ s) (p : Price (-s) c) (e : ShiftRate (r - s) U f) :
    ShiftRate r U (fun u => f u * c) := by
  simpa only [sub_add_cancel, smul_eq_mul] using e.smul_const p ns

omit [ArcTheory] in
lemma pick (n : 0 ≤ r) (j : Fin 4) : ShiftRate r U (fun u => u j) :=
  (ShiftRate.id n).apply j

end

lemma ride_reg (U) : ShiftRate γ U (k.ride i) := by
  have n := h.rg.width
  have f := h.drift i
  have t := sub_nonneg.mpr (le_refl γ)
  apply ShiftRate.pi
  apply byFour
  · exact (left n f.ct_price (pick t 0)).add (left n f.τ_price (pick t 3))
  · exact ((left n f.cz_price (pick t 0)).add
      (left n f.cu_price (pick t 1))).add (left n f.dz_price (pick t 3))
  · exact pick n 2
  · exact pick n 3

lemma unride_reg (U) : ShiftRate (4 * γ) U (k.unride i) := by
  have n := h.rg.width
  have f := h.drift i
  have t : 0 ≤ 4 * γ := by linarith only [n]
  have x : ShiftRate (2 * γ) U (fun z : K4 => (z 0 - (k.slope i).τ * z 3) * (k.slope i).ct⁻¹) := by
    apply right n f.ct_inv_price
    apply ShiftRate.sub (pick (by linarith only [n]) 0)
    apply left n f.τ_price
    exact pick (by linarith only [n]) _
  apply ShiftRate.pi
  apply byFour <;> simp only [unride, getFour, div_eq_mul_inv (G := K)]
  · exact x.mono (by linarith only [n])
  · apply right n f.cu_inv_price
    apply ShiftRate.sub
    · apply ShiftRate.sub (pick (by linarith only [n]) 1)
      apply left n f.dz_price
      exact pick (by linarith only [n]) _
    · apply left n f.cz_price
      exact x.mono (by linarith only [n])
  · exact pick t 2
  · exact pick t 3

lemma pocket_reg (U) : ShiftRate (γ + γ) U k.c.b.pocket := by
  have n := h.rg.width
  have e : Price (-γ) k.c.b.red := h.red.price.mono (neg_nonpos.mpr n)
  have t : Price 0 ((3 : K)⁻¹) := by dprice []
  have t := t.mono (neg_nonpos.mpr n)
  have a := h.rg.a.inv
  have u := h.unit.val
  have p : 0 ≤ γ + γ - γ := by rwa [add_sub_cancel_right]
  have q : 0 ≤ γ + γ - γ - γ := by rw [add_sub_cancel_right, sub_self]
  apply ShiftRate.pi
  apply byFour <;> simp only [Ann.pocket, Ann.atDepth, getFour, div_eq_mul_inv (G := K)]
  · exact right n e (right n u (pick q 0))
  · exact right n t (right n u (pick q 1))
  · exact (ShiftRate.const _).add (right n a (pick p 2))
  · exact right n a (pick p 3)

lemma unpocket_reg (U) : ShiftRate (γ + γ) U k.c.b.unpocket := by
  have n := h.rg.width
  have e := h.red.inv.price.mono (neg_le_neg n)
  have t : Price 0 (3 : K) := by dprice []
  have t := t.mono (neg_nonpos.mpr n)
  have a := h.rg.a.val
  have u := h.unit.inv
  have p : 0 ≤ γ + γ - γ := by rwa [add_sub_cancel_right]
  have q : 0 ≤ γ + γ - γ - γ := by rw [add_sub_cancel_right, sub_self]
  apply ShiftRate.pi
  apply byFour <;> simp only [Ann.unpocket, Ann.x, getFour, div_eq_mul_inv (G := K)]
  · exact right n u (right n e (pick q 0))
  · exact right n u (right n t (pick q 1))
  · exact left n a ((pick p 2).sub (.const _))
  · exact right n a (pick p 3)

lemma normal_reg : ShiftRate (γ + γ + γ) k.zone (k.normal i) :=
  h.rg.ungauss_reg.comp ((ShiftRate.const _).pair (h.pocket_reg _))
    (fun _ m => h.zone_udom i m) h.rg.width

lemma inward_reg : ShiftRate (7 * γ) k.zone (k.inward i) :=
  ((h.unride_reg i Set.univ).comp (h.normal_reg i) (Set.mapsTo_univ ..)
    (by xpay budget [])).mono (by xpay budget [])

lemma outward_reg : ShiftRate (4 * γ) k.tube (k.outward i) :=
  ((h.unpocket_reg Set.univ).comp
    (h.rg.gauss_reg.comp ((ShiftRate.const _).pair (h.ride_reg i _))
      (fun _ m => h.tube_gdom i m) h.rg.width)
    (Set.mapsTo_univ ..) (add_nonneg h.rg.width h.rg.width)).mono (by xpay budget [])

lemma lift_normal :
    LiftsOn (Function.uncurry k.normal) (Set.univ ×ˢ k.zone) := by
  exact h.regular.ungauss_reg.lifts.comp
    ((LiftsOn.id.fst.post h.lift_locus).pair (LiftsOn.id.snd.post (h.pocket_reg _).lifts))
    (fun _ m => h.zone_udom _ m.2)

omit [ArcTheory] in
lemma lift_ride : Lifts (Function.uncurry k.ride) := by
  unfold ride
  zmove [h.lift_ct, h.lift_τ, h.lift_cz, h.lift_cu, h.lift_dz]
  · zside

omit [ArcTheory] in
lemma lift_unride : Lifts (Function.uncurry k.unride) := by
  unfold unride
  zmove [h.lift_ct, h.lift_τ, h.lift_cz, h.lift_cu, h.lift_dz]
  · zside
  · exact fun z _ => (h.slope_valid z.1).drift.ct_ne
  · exact fun z _ => (h.slope_valid z.1).drift.cu_ne

lemma lift_inward : LiftsOn (Function.uncurry k.inward) (Set.univ ×ˢ k.zone) :=
  (LiftsOn.id.fst.pair h.lift_normal).post h.lift_unride

lemma lift_outward : LiftsOn (Function.uncurry k.outward) (Set.univ ×ˢ k.tube) :=
  (h.regular.gauss_reg.lifts.comp
    ((LiftsOn.id.fst.post h.lift_locus).pair (LiftsOn.id.post h.lift_ride))
      (fun _ m => h.tube_gdom _ m.2)).post (h.unpocket_reg _).lifts

section
omit [Request] [Design] [Forecast] h
omit [ArcTheory] in
lemma lift_dil (a : K) : Lifts (dil a) := by
  unfold dil
  zmove

omit [ArcTheory] in
lemma hol_dil (a : K) : Hol (dil a) Set.univ := by
  unfold dil
  zmove

lemma dil_reg {a} (p : Price 0 a) (U) : ShiftRate 0 U (dil a) := by
  apply ShiftRate.pi
  intro j
  have w : Price 0 (dilWeight a j) := by
    revert j
    apply byFour
    · exact p
    · change Price 0 (a ^ 2)
      dprice [p]
    · exact p
    · change Price 0 (1 : K)
      exact .one
  exact left le_rfl (by rwa [neg_zero]) (pick (by norm_num) j)
end

lemma lift_see : LiftsOn (Function.uncurry k.see) (Set.univ ×ˢ k.zone) :=
  h.lift_inward.post (lift_dil _)

lemma lift_read : LiftsOn (Function.uncurry k.read) (Set.univ ×ˢ k.shaft) :=
  h.lift_outward.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post (lift_dil _))) (fun _ m => m)

lemma hol_see (m : u ∈ k.zone) : Hol (k.see i) (disc (7 * γ) u) :=
  (hol_dil _).comp ((h.inward_reg i).hol u m) (Set.mapsTo_univ ..)

lemma read_reg : ShiftRate (4 * γ) k.shaft (k.read i) :=
  ((h.outward_reg i).comp (dil_reg ((Price.mon _).mono (by xpay budget [])) _)
    (fun _ m => m) (by xpay budget [])).mono (zero_add _).le

omit [ArcTheory] in
lemma near_zone (z : Price (0.01 * ω) (u 2)) : u ∈ k.zone :=
  (z.div (low_pos h.regular.a)).mono (by xpay budget [])

omit [ArcTheory] in
lemma disc_zone (m : u ∈ k.zone) : disc γ u ⊆ k.zone := by
  intro v d
  have z := ((mem_disc.mp d).apply 2).price.div (low_pos h.regular.a)
  rw [Pi.sub_apply, sub_div] at z
  show Price (3 * ε) (v 2 / _)
  simpa only [sub_add_cancel] using (z.mono (show 3 * ε ≤ _ by xpay budget [])).add m

omit [ArcTheory] h in
lemma disc_tube (m : v ∈ k.tube) : disc γ v ⊆ k.tube := by
  intro w d
  have z := ((mem_disc.mp d).apply 2).price
  rw [Pi.sub_apply] at z
  show Price (3 * ε) (w 2)
  simpa only [sub_add_cancel] using (z.mono (show 3 * ε ≤ _ by xpay budget [])).add m

omit h in
lemma disc_shaft (m : X ∈ k.shaft) : disc γ X ⊆ k.shaft := by
  have n : Price 0 α := (Price.mon _).mono (by xpay budget [])
  have d := (dil_reg n Set.univ).mapsTo_disc (Set.mem_univ X)
    (show 0 ≤ γ by xpay budget [])
  rw [zero_add] at d
  exact fun _ s => disc_tube m (d s)

omit [ArcTheory] in
lemma wide_zone : WideZ k.zone := ⟨_, fun _ => h.disc_zone⟩

omit [ArcTheory] h in
lemma wide_tube : WideZ k.tube := ⟨_, fun _ => disc_tube⟩

omit h in
lemma wide_shaft : WideZ k.shaft := ⟨_, fun _ => disc_shaft⟩

/-! ## Expansion in depth -/

omit [Request] [Design] [Forecast] h in
lemma shift_taylor {f : K4 → K} {U} {r p : ℝ} {v w : K4} (g : ShiftRate r U f)
    (m : v ∈ U) (lt : r < p) (d : Price p (w - v)) :
    Price (2 * (p - r)) (f w - f v - difZ f v (w - v)) := by
  have z := ((g.hol _ m).sub (.const (f v))).price_sub_difZ_disc
    (fun _ i => (g.diff _ m _ i).price) (d.high lt) d
  simpa only [sub_self, sub_zero, zero_add, (g.atZ m).difZ_sub (.const _), difZ_const] using z

omit [ArcTheory] h [Request] [Design] [Forecast] in
lemma price_single {x : K} {p} (m : Price p x) (j : Fin 4) :
    Price p (Pi.single j x : K4) := by
  intro l
  rw [Pi.single_apply]
  split
  · exact m
  · exact .zero

omit [ArcTheory] in
lemma gauss_zero_depth {z : K4} (m : z 2 = 0) : k.c.b.gauss (k.locus i) z 2 = k.locus i := by
  have t : z ∈ k.tube := by
    show Price _ (z 2)
    rw [m]
    exact .zero
  simpa [m, sub_eq_zero] using h.rg.gauss_n (h.tube_gdom i t)

omit [ArcTheory] in
lemma gauss_reg : ShiftRate γ k.tube (k.c.b.gauss (k.locus i)) :=
  h.rg.gauss_reg.slice (k.locus i) (fun _ => h.tube_gdom i)

lemma gauss_expansion {z : K4} {p} (m : Price p (z 2)) (lt : γ < p) :
    Price (2 * (p - γ))
      (k.c.b.gauss (k.locus i) z 2 - k.locus i + z 2 / (k.base i).ξ (z 3)) := by
  let y := z - Pi.single 2 (z 2)
  have y2 : y 2 = 0 := by simp [y]
  have ty : y ∈ k.tube := show Price _ (y 2) by rw [y2]; exact .zero
  have d : Price p (z - y) := by
    simpa only [y, sub_sub_cancel] using price_single m 2
  have s := (h.gauss_reg i).apply 2
  have t := shift_taylor s ty lt d
  have j := h.rg.gauss_ξ (h.tube_gdom i ty) y2
  change difZ _ y _ = -((k.base i).ξ (y 3))⁻¹ at j
  have step : z - y = z 2 • Pi.single 2 1 := by
    simp only [y, sub_sub_cancel]
    ext l
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split <;> simp
  rwa [h.gauss_zero_depth i y2, step,
    (s.atZ ty).difZ_dir_smul, j, show y 3 = z 3 by simp [y],
    smul_eq_mul, mul_neg, sub_neg_eq_add, ← div_eq_mul_inv] at t

omit h [ArcTheory] in
lemma ride_dil3 (X : K4) : k.ride i (dil α X) 3 = X 3 :=
  one_mul _

omit h [ArcTheory] in
lemma shaft_of (m : Price (-(ω * 0.105)) (X 2)) : X ∈ k.shaft :=
  ((Price.mon _).mul m).mono (by xpay budget [])

lemma read_expansion (m : Price (-(ω * 0.105)) (X 2)) :
    Price (ω * 0.28) (k.across i (k.read i X 2) + X 2 / (k.base i).ξ (X 3)) := by
  have p : Price (ω * 0.5 + -(ω * 0.105)) (k.ride i (dil α X) 2) :=
    (Price.mon _).mul m
  have q := (((ExactPrice.mon (ω * 0.5)).inv.price.mul
    (h.gauss_expansion i p (by xpay budget [])))).mono
      (show ω * 0.28 ≤ _ by xpay budget [])
  rw [mul_add, ← mul_div_assoc, ride_dil3, show k.ride i (dil α X) 2 = α * X 2 from rfl,
    inv_mul_cancel_left₀ (mon_pos _).ne'] at q
  rw [across, Kiosk.read, outward, h.rg.pocket_unpocket]
  exact q

omit [ArcTheory] in
lemma read_angle (m : X ∈ k.shaft) {p} (g : Price p (X 2)) :
    Price (ω * 0.5 + p) (k.read i X 3 / k.c.b.a - X 3) := by
  change Price _ (_ * k.c.b.a / k.c.b.a - _)
  rw [mul_div_cancel_right₀ _ h.rg.a.pos.ne']
  have t := h.rg.gauss_s (h.tube_gdom i (v := k.ride i (dil α X)) m)
  rw [ride_dil3] at t
  exact ((Price.mon _).mul g).of_abs_le t

omit [ArcTheory] in
lemma zone_of (m : Price (-(ω * 0.105)) (k.across i (u 2))) : u ∈ k.zone := by
  rw [across, scale_iff (ExactPrice.mon _).inv] at m
  exact (h.pocket_zone i _).mpr (m.mono (by xpay budget []))

omit [ArcTheory] in
lemma base_valid : (k.base i).Valid γ := h.fly.planes (h.quiet i)

variable [PlaneTheory]

lemma ξ_lip {s t : K} {p} (g : Price p (t - s)) (gp : 2 * γ ≤ p) :
    Price p ((k.base i).ξ t - (k.base i).ξ s) := by
  have ls := (h.bounds i).ξ
  have r := (h.base_valid i).ξ_reg
  have d := (r.hol s).price_sub_difZ_disc (fun _ _ => (ls.value _).price)
    (g.high ((show γ < 2 * γ by xpay budget []).trans_le gp)) g
  rw [show difZ (k.base i).ξ s (t - s) = (t - s) * difZ (k.base i).ξ s 1 by
    simpa only [smul_eq_mul, mul_one] using (r.holAt s).difZ_dir_smul (t - s) 1] at d
  have z := (d.mono (show p ≤ _ by linarith only [gp])).add
    ((g.mul (ls.dif s).price).mono (by rw [add_zero]))
  rwa [sub_add_cancel] at z

omit [ArcTheory] [PlaneTheory] in
lemma see_angle (m : u ∈ k.zone) {p} (g : Price p (k.across i (u 2))) :
    Price (ω * 0.5 + p) (u 3 / k.c.b.a - k.see i u 3) := by
  have z := h.read_angle i (h.see_mem i m) ((h.see_cost i m p).mpr g)
  rwa [h.read_see i m] at z

lemma see_expansion (g : Price (-(ω * 0.105)) (k.across i (u 2))) :
    Price (ω * 0.28) (k.see i u 2 + k.across i (u 2) * (k.base i).ξ (u 3 / k.c.b.a)) := by
  have m := h.zone_of i g
  have z := h.read_expansion i ((h.see_cost i m _).mpr g)
  rw [h.read_see i m] at z
  have xi := (h.bounds i).ξ_unit (k.see i u 3)
  have t := z.mul xi.price
  rw [add_mul, div_mul_cancel₀ _ xi.ne, add_zero, add_comm (_ * _)] at t
  have v := t.add ((g.mul (h.ξ_lip i (h.see_angle i m g) (by xpay budget []))).mono
    (by xpay budget []))
  rwa [add_assoc, mul_sub, add_sub_cancel] at v

end Glider.Planted

/-! ## Phase -/

namespace Glider

def toneOf (l : Label) (X : K4) : K :=
  l.b * X 0 + l.q * X 1 + l.ell * X 3

end Glider

namespace Kiosk
variable (k : Kiosk) (i : k.Stop)

/-- Phase in the pocket. -/
def song (l : Label) (u : K4) := Glider.toneOf l (k.see i u)

def clip (x : K) :=
  let r := mon (k.c.dfee / 2)
  min r (max (-r) x)

def apron (z : K × K) : K4 := ![0, 0, k.clip z.1, z.2]

/-- Clipped extension for glider space phases. -/
def verse (l : Label) (z : K × K) := k.song i l (k.apron z)

/-- Correction to time in the Gaussian coordinates, for temporal slides. -/
def refrain (z : K × K) : K := k.normal i (k.apron z) 0

def Joined (l : Label) (ν : Freq) : Prop :=
  l.1 = ((k.slope i).lab ν).1

def twist (l : Label) (ν : Freq) : K :=
  l.ell - ((k.slope i).lab ν).ell

end Kiosk

def Glider.Folio.needles {k : Kiosk} (f : Glider.Folio k) : k.Needles :=
  fun j => ⟨f.freq j, f.tone j, k.verse j.1 (f.lab j)⟩

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "ε" => geo k.c.y
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

include h

lemma see_normal (u : K4) :
    k.ride i (dil α (k.see i u)) = k.normal i u := by
  rw [see, dil_right, inward, h.ride_unride]

lemma song_joined {l ν} (j : k.Joined i l ν) (u : K4) :
    k.song i l u =
      ν.1 * k.normal i u 0 + ν.2 * k.normal i u 1 + k.twist i l ν * k.normal i u 3 := by
  rw [← h.see_normal]
  have a : (k.slope i).α = α := rfl
  unfold song toneOf Label.b Label.q twist
  rw [show l.1 = _ from j]
  simp only [J.Frame.lab, Label.ell, ride, dil, dilWeight, getFour, a]
  ring

lemma song_shift (l : Label) (d : K) (u : K4) :
    k.song i (shift (k.slope i) l d) u = k.song i l u + d * k.normal i u 0 := by
  rw [← h.see_normal]
  have a : (k.slope i).α = α := rfl
  simp only [song, toneOf, Label.b, Label.q, Label.ell, shift, J.Frame.lab, Prod.fst_add,
    Prod.snd_add, ride, dil, dilWeight, getFour, a]
  ring

lemma verse_shift (l : Label) (d : K) (z : K × K) :
    k.verse i (shift (k.slope i) l d) z = k.verse i l z + d * k.refrain i z :=
  h.song_shift i l d _

lemma apron_mem (z : K × K) : k.apron z ∈ k.zone := by
  have c : Price (γ / 2) (k.clip z.1) := by
    apply Price.of_mon
    exact abs_le.mpr ⟨le_min (neg_le_self (mon_pos _).le) (le_max_left ..), min_le_left ..⟩
  exact (c.div (low_pos h.regular.a)).mono (by xpay budget [])

omit h in
lemma clip_eq {x : K} (p : Price γ x) : k.clip x = x := by
  have b := abs_le.mp (p.high (show γ / 2 < _ by xpay budget [])).abs_lt_mon.le
  rw [clip, max_eq_right b.1, min_eq_right b.2]

lemma apron_normal_mem (z : K × K) : k.normal i (k.apron z) ∈ k.tube :=
  h.inward_mem i (h.apron_mem z)

lemma apron_gauss (z : K × K) :
    k.c.b.gauss (k.locus i) (k.normal i (k.apron z)) = k.c.b.pocket (k.apron z) :=
  h.rg.gauss_ungauss (h.zone_udom i (h.apron_mem z))

lemma normal_unique {u v : K4} (m : v ∈ k.tube)
    (e : k.c.b.gauss (k.locus i) v = k.c.b.pocket u) : k.normal i u = v := by
  rw [normal, ← e]
  exact h.rg.ungauss_gauss (h.tube_gdom i m)

lemma normal_tz (u : K4) (m : Price γ (u 2)) :
    k.normal i u = T.Glide.slide (k.c.b.pocket u 0) (k.c.b.pocket u 1)
      (k.normal i (k.apron (u 2, u 3))) := by
  have t := h.apron_normal_mem i (u 2, u 3)
  apply h.normal_unique
  · change Price (3 * ε) (_ + (0 : K))
    rw [add_zero]
    exact t
  rw [h.rg.gauss_slide (h.tube_gdom i t), h.apron_gauss]
  apply funext
  apply byFour <;> simp only [T.Glide.slide, Ann.pocket, apron, Pi.add_apply, getFour,
    zero_mul, zero_div, zero_add, add_zero, clip_eq m]

lemma song_verse {l ν} (j : k.Joined i l ν) (u : K4) (m : Price γ (u 2)) :
    k.song i l u = ν.1 * k.c.b.pocket u 0 + ν.2 * k.c.b.pocket u 1 + k.verse i l (u 2, u 3) := by
  rw [h.song_joined i j, h.normal_tz i u m, verse, h.song_joined i j]
  simp only [T.Glide.slide, Pi.add_apply, getFour]
  ring

lemma apron_deck {d} (hd : Turn d) (x y : K) :
    k.normal i (k.apron (x, y + k.c.b.a * d)) =
      k.normal i (k.apron (x, y)) + ![0, 0, 0, d] := by
  have b : Turn 0 := by rw [Turn, zero_div]; exact .zero
  have e : Deck ![0, 0, 0, d] := ⟨rfl, b, rfl, hd⟩
  have t := h.apron_normal_mem i (x, y)
  apply h.normal_unique
  · change Price (3 * ε) (_ + (0 : K))
    rw [add_zero]
    exact t
  rw [h.rg.gauss_deck (h.tube_gdom i t) e, h.apron_gauss]
  apply funext
  apply byFour <;> simp only [Ann.pocket, apron, Pi.add_apply, getFour, add_zero]
  rw [add_div, mul_div_cancel_left₀ _ h.rg.a.pos.ne']

lemma verse_deck {l ν d} (j : k.Joined i l ν) (hd : Turn d) (x y : K) :
    k.verse i l (x, y + k.c.b.a * d) = k.verse i l (x, y) + k.twist i l ν * d := by
  rw [verse, verse, h.song_joined i j, h.song_joined i j, h.apron_deck i hd]
  simp only [Pi.add_apply, getFour, add_zero, mul_add, add_assoc]

lemma refrain_price (z : K × K) : Price (-γ) (k.refrain i z) := by
  have s := h.rg.ungauss_shift (h.zone_udom i (h.apron_mem z)) 0
  change Price _ (k.refrain i z - 0 * _ * _) at s
  rwa [zero_mul, zero_mul, sub_zero] at s

omit h in
lemma lift_apron : Lifts k.apron := by
  unfold apron clip
  zmove [@LiftsOn.min, @LiftsOn.max]

lemma apron_reg : ShiftRate γ {z | Price γ z.1} k.apron := by
  have t := ShiftRate.id (U := {z : K × K | Price γ z.1}) h.rg.width
  apply ShiftRate.pi
  apply byFour
  · exact .const 0
  · exact .const 0
  · change ShiftRate _ _ (fun z : K × K => k.clip z.1)
    apply t.fst.congr
    intro x hx y hy
    refine (clip_eq ?_).symm
    have d : Price γ (y.1 - x.1) := (mem_disc.mp hy).fst.price
    simpa only [sub_add_cancel] using d.add hx
  · exact t.snd

variable [ArcTheory]

lemma lift_refrain : Lifts (Function.uncurry k.refrain) :=
  (h.lift_normal.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post lift_apron))
    (fun _ _ => ⟨trivial, h.apron_mem _⟩)).apply 0

lemma refrain_reg : ShiftRate (4 * γ) {z | Price γ z.1} (k.refrain i) :=
  (((h.normal_reg i).comp h.apron_reg (fun _ _ => h.apron_mem _)
    (by xpay budget [])).apply 0).mono (by xpay budget [])

lemma lift_song :
    LiftsOn (fun x : k.Stop × J.Label × K4 => k.song x.1 x.2.1 x.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ k.zone) := by
  unfold song toneOf Label.b Label.q Label.ell
  zmove [h.lift_see]
  zside

lemma lift_verse :
    Lifts (fun x : k.Stop × J.Label × K × K => k.verse x.1 x.2.1 x.2.2) :=
  h.lift_song.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
    (LiftsOn.id.snd.snd.post lift_apron))) (fun _ _ => ⟨trivial, trivial, h.apron_mem _⟩)

omit [ArcTheory] h in
lemma song_scaled (l : Label) (u : K4) :
    mon ω * k.song i l u = (α * l.b) * k.inward i u 0 + l.q * k.inward i u 1 +
      (α ^ 2 * l.ell) * k.inward i u 3 := by
  have t : α ≠ 0 := (mon_pos _).ne'
  rw [← α_sq]
  simp only [song, toneOf, see, dil, dilWeight, getFour, one_mul]
  field_simp

lemma song_reg {l : Label} (pb : Price 0 l.b) (pq : Price 0 l.q) (pe : Price 0 l.ell) :
    ShiftRate (7 * γ) k.zone (fun u => mon ω * k.song i l u) := by
  have a : Price 0 α := (Price.mon _).mono (by xpay budget [])
  have b : Price (-0) (α * l.b) := by simpa using a.mul pb
  have e : Price (-0) (α ^ 2 * l.ell) := by simpa [sq] using (a.mul a).mul pe
  have q : Price (-0) l.q := by rwa [neg_zero]
  simp only [song_scaled]
  have r := h.inward_reg i
  exact ((((r.apply 0).const_smul b le_rfl).add ((r.apply 1).const_smul q le_rfl)).add
    ((r.apply 3).const_smul e le_rfl)).mono (add_zero _).le

lemma verse_reg {l : Label} (pb : Price 0 l.b) (pq : Price 0 l.q) (pe : Price 0 l.ell) :
    ShiftRate (8 * γ) {z | Price γ z.1} (fun z => mon ω * k.verse i l z) :=
  ((h.song_reg i pb pq pe).comp h.apron_reg (fun _ _ => h.apron_mem _)
    (by xpay budget [])).mono (by xpay budget [])

lemma verse_est {l : Label} (t : Trial k i l) {z : K × K}
    (pz : Price (0.01 * ω) z.1) :
    Hol (k.verse i l) (disc (0.02 * ω) z) ∧
      ∀ v, Price 0 v → Price (-2 * ω) (difZ (k.verse i l) z v) := by
  have r := h.verse_reg i (l := l) t.ground.transverse t.ground.charge.price t.key
  have m : Price γ z.1 := pz.mono (by xpay budget [])
  have a : Hol (k.verse i l) (disc (0.02 * ω) z) :=
    (((Hol.const (mon ω)⁻¹).mul (r.hol z m)).mono (disc_anti (by xpay budget []))).congr
      (fun _ _ => inv_mul_cancel_left₀ (mon_pos _).ne' _)
  refine ⟨a, fun v pv => ?_⟩
  have g := r.price_difZ m pv
  have b : HolAt (k.verse i l) z := ⟨_, a⟩
  rw [(HolAt.const _).difZ_mul b, difZ_const, zero_mul, zero_add,
    scale_iff (ExactPrice.mon _)] at g
  exact g.mono (by xpay budget [])

variable {f : Folio k} (g : f.Vivid)
include g

omit [ArcTheory] in
lemma phase_song (j : k.Glider) (u : K4) (m : Price γ (u 2)) :
    (f.needles j).phase k.c 0 u = k.song j.1 (f.lab j) u := by
  have e : k.Joined j.1 (f.lab j) _ := (g.linked j).1
  rw [h.song_verse _ e u m, Chirp.phase, Pi.zero_apply, Pi.zero_apply, add_zero, add_zero]
  rfl

lemma nails : k.Nails f.needles := by
  refine
    { freq := g.freq
      tone := g.tone
      space := (LiftsOn.id.fst.fst.pair
        ((LiftsOn.id.fst.post g.lab).pair LiftsOn.id.snd)).post h.lift_verse
      mesh := g.mesh
      fine := g.fine
      block := g.block
      coarse := g.coarse
      pitch := g.cost
      hol j x y px := (h.verse_est _ (g.trial j) (z := (x, y)) px).1
      speed j x y v px := (h.verse_est _ (g.trial j) (z := (x, y)) px).2 v
      deck := ?_ }
  rintro j z ⟨d, hd, rfl⟩
  have e : k.Joined j.1 (f.lab j) _ := (g.linked j).1
  refine ⟨_, ?_, fun x y _ => h.verse_deck _ e hd x y⟩
  rw [Turn, mul_div_assoc]
  exact (g.linked j).2.mul hd

end Glider.Planted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
