module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Civic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Yard

/-!
# The polar locator

Through the working sites, solving for the shot label.
The chamber inversion in physical coordinates, and its estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VBrace ZoomCalc.Brace

open Ultra ZoomCalc Stage Silo ZoomCalc.Cart Set ZoomCalc.BigZ
open scoped Matrix

variable [Zoom]

/-! ## Locator and jump -/

namespace Kit
variable [Request] [Design] [Forecast]
variable (k : Kit K)

/-- Normalized shot coordinates at position `X`. -/
def loc (X : V4 K) := k.fan.decode (k.fan.bay.cap gloss X)

/-- From shot coordinates to position. -/
def jump (c : V4 K) := k.fan.guide.Z (k.coord c)

end Kit

theorem berth_mem {c} (hc : c ∈ berth) :
    |c 1| ≤ 0.93 ∧ |c 2| ≤ 1.9 ∧ |c 3| ≤ 1.9 := hc

theorem berth_cabin {c} (hc : c ∈ berth) : c ∈ cabin := by
  change (|c 1| ≤ 0.95 ∧ |c 2| ≤ 2) ∧ |c 3| ≤ 2
  brace [berth_mem hc]

theorem berth_disc [GenericTheory] {c} (hc : c ∈ berth) : disc 0 c ⊆ cabin := by
  intro d hd
  have e : size (d-c) ≤ 0.01 := small_by (mem_disc.mp hd) (by zprice []) (by brace)
  change (|d 1| ≤ 0.95 ∧ |d 2| ≤ 2) ∧ |d 3| ≤ 2
  vbrace [berth_mem hc, e]

theorem reach_berth {c : V4 K} (z : |c 1| ≤ 0.93)
    (r : Kit.reach c ≤ 1.8^2) : c ∈ berth := by
  rw [berth, mem_ofPred]
  vbrace expanding [Kit.reach] [z,r]

theorem Chamber.where_at {F : Fan K} (f : Chamber F) {c} (hc : c ∈ cabin) :
    F.Z c ∈ block := by
  rw [block, mem_ofPred]
  vbrace [cabin_box hc, f.inside hc, f.err hc, (show line c 1 = c 1 from rfl)]

theorem Chamber.reach {F : Fan K} (f : Chamber F) {c} (hc : c ∈ cabin) :
    |a (F.Z c)^2 - Kit.reach c| ≤ 1e-16 := by
  rw [Kit.reach, ← a_line, a, a, norm_sq, norm_sq]
  vbrace [f.err hc, f.inside hc]

theorem Chamber.berth [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
    {F : Fan K} (f : Chamber F) {x} (hx : x ∈ hold) :
    F.decode x ∈ berth := by
  have c := f.mem hx
  have r := f.reach c
  have d := f.err c
  rw [f.right hx] at r d
  exact reach_berth (by
    vbrace [hold_box hx,d,(show line (F.decode x) 1 = F.decode x 1 from rfl)])
    (by brace [hold_box hx,r, show 0 ≤ a x from norm_nn _])

variable [Grain]

theorem Site.on_deck {h : Hall K} {b : Bool} {X} (s : Site h b X) :
    (cape h b).cap gloss X ∈ deck := by
  rw [deck, mem_ofPred]; brace [s.mem]

variable [Request] [Design] [Forecast] [Yard]

namespace Unpacked
variable {y : Brochure} {b : Bool} {v : K} {β w : ℝ} {k : Kit K}
variable (r : Unpacked y b v β w k)
include r

theorem city : City y.hall b β := ⟨r.bay ▸ r.temper⟩

theorem loc (X) : k.loc X = k.fan.decode ((cape y.hall b).cap gloss X) := by
  rw [Kit.loc, r.bay]

theorem cap_jump (c) : (cape y.hall b).cap gloss (k.jump c) = k.fan.Z c := by
  rw [← r.bay]
  rfl

variable {c X : V4 K}

theorem jump (hc : c ∈ cabin) :
    k.jump c = (cape y.hall b).cart gloss (k.fan.Z c) := by
  rw [← r.bay]
  exact (r.temper.cart_cap _ (r.fires hc).north).symm

theorem reach_jump (hc : c ∈ cabin) :
    |Kit.reach c - Zinc.u (k.jump c)^2| ≤ 1e-14 := by
  rw [r.jump hc]
  have e := r.chamber.where_at hc
  have d : |Zinc.u ((cape y.hall b).cart gloss (k.fan.Z c))^2 - a (k.fan.Z c)^2| ≤ 1e-16 := by
    vbrace [mem_block e, r.city.cart_u e] r.city.p_small
  exact (abs_sub_le _ (a (k.fan.Z c)^2) _).trans (by brace [d, r.chamber.reach hc])

theorem jump_site (z : |c 1| ≤ 0.91) (e : Kit.reach c ≤ 1.43^2) :
    Site y.hall b (k.jump c) := by
  have hc := berth_cabin (reach_berth (c := c) (by brace [z]) (by brace [e]))
  rw [r.jump hc]
  exact r.city.cart_site (by
    vbrace [r.chamber.err hc, r.chamber.reach hc, z,e,(show line c 1 = c 1 from rfl)])

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem loc_jump (hc : c ∈ cabin) : k.loc (k.jump c) = c :=
  r.chamber.left hc

theorem inj : InjOn k.jump cabin :=
  fun _ ha _ hb e => (r.loc_jump ha).symm.trans ((congrArg k.loc e).trans (r.loc_jump hb))

variable (hx : Site y.hall b X)
include hx

theorem loc_berth : k.loc X ∈ berth := by
  rw [r.loc]; exact r.chamber.berth hx.holds

theorem loc_mem : k.loc X ∈ cabin := berth_cabin (r.loc_berth hx)

theorem pos_loc : k.fan.Z (k.loc X) = (cape y.hall b).cap gloss X := by
  rw [r.loc]; exact r.chamber.right hx.holds

theorem jump_loc : k.jump (k.loc X) = X := by
  rw [r.jump (r.loc_mem hx), r.pos_loc hx, hx.cart r.city]

theorem loc_close :
    size (k.loc X - unroll gloss ((cape y.hall b).cap gloss X)) ≤ 1/10^11 := by
  rw [r.loc]; exact r.chamber.close hx.holds

theorem loc_one : |k.loc X 1 - (cape y.hall b).cap gloss X 1| ≤ 1e-18 := by
  have e := r.chamber.err (r.loc_mem hx)
  rw [r.pos_loc hx] at e
  vbrace [e,(show line (k.loc X) 1 = k.loc X 1 from rfl)]

theorem loc_reach : |Kit.reach (k.loc X) - Zinc.u X ^ 2| ≤ 1e-14 := by
  have e := r.reach_jump (r.loc_mem hx)
  rwa [r.jump_loc hx] at e

theorem loc_tip (a) : Tip X a k.loc
    (difZ k.fan.decode ((cape y.hall b).cap gloss X)
      (difZ ((cape y.hall b).cap gloss) X a)) := by
  rw [funext r.loc]
  exact (Tip.ofHol (Bay.cap_hol _ _ hx.pos) a).through (r.chamber.hol_decode hx.on_deck)

theorem loc_dif_le (a) : size (difZ k.loc X a) ≤
    10^8 * size (difZ ((cape y.hall b).cap gloss) X a) := by
  rw [(r.loc_tip hx a).val]
  exact r.chamber.decode_dif hx.on_deck _

theorem loc_dif_one (a) :
    |difZ k.loc X a 1 - difZ ((cape y.hall b).cap gloss) X a 1| ≤
    (1/10^10) * size (difZ ((cape y.hall b).cap gloss) X a) := by
  rw [(r.loc_tip hx a).val]
  exact r.chamber.radial_decode hx.on_deck _

variable {Y : V4 K} (hy : Site y.hall b Y)
include hy

theorem loc_sub :
    size (k.loc X - k.loc Y) ≤
      10^8 * size ((cape y.hall b).cap gloss X - (cape y.hall b).cap gloss Y) := by
  rw [r.loc, r.loc]
  exact r.chamber.decode_lip _ hx.holds _ hy.holds

theorem loc_sub_one :
    |(k.loc X 1 - k.loc Y 1) -
      ((cape y.hall b).cap gloss X 1 - (cape y.hall b).cap gloss Y 1)| ≤
      (1/10^10) * size ((cape y.hall b).cap gloss X - (cape y.hall b).cap gloss Y) := by
  have e := r.chamber.fault_lip _ (r.loc_mem hx) _ (r.loc_mem hy)
  rw [Fan.fault,Fan.fault,r.pos_loc hx,r.pos_loc hy, sub_sub_sub_comm] at e
  rw [abs_sub_comm]
  refine (((Sizes.size_vec_le ..).mp e).2 1).trans ?_
  linear_combination (1/10^18) * r.loc_sub hx hy

end Unpacked

/-! ## Radial detection -/

open Room.Zones (ray)
open Zinc (p ep)

/-- Outer radial derivative of the normalized radial label. -/
def Kit.probe (k : Kit K) (X : V4 K) := difZ k.loc X (ray X) 1

/-- Corresponding normalized gradient. -/
def Kit.normal (k : Kit K) (X : V4 K) : V4 K :=
  fun i => difZ k.loc X (Pi.single i 1) 1 / k.probe X

namespace Site
omit [Request] [Design] [Forecast] [Yard]
variable {h : Hall K} {b : Bool} {β : ℝ} {X}
    (c : City h b β) (s : Site h b X)
include c s

theorem unit : ray X ⬝ᵥ ray X = 1 := by
  let v : V4 K := Fin.cons 0 fun i => X i.succ
  have dot : v ⬝ᵥ v = gloss.radius X ^ 2 := by
    rw [dot4, show v 0 = 0 from rfl, zero_mul, zero_add,
      Bay.radius_sq, sq,sq,sq]
    rfl
  have p : 0 < gloss.radius X := by brace [Bay.cone_radius (s.cone c)]
  change ((Hall.radius X)⁻¹ • v) ⬝ᵥ ((Hall.radius X)⁻¹ • v) = _
  rw [radius_hall, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot]
  field_simp

theorem ray_le : size (ray X) ≤ 1 := by vbrace [s.unit c]
end Site

namespace City
omit [Request] [Design] [Forecast] [Yard]
variable {h : Hall K} {b : Bool} {β : ℝ} (c : City h b β)
include c

/-- Useful hints for working with `brace`, alongside
`c.small_e c.small_axis`. -/
theorem keys :
    p = (cape h b).e^2 ∧ ep = (cape h b).e * p :=
  ⟨c.ee.symm,(cape_h h b).symm⟩

theorem small_axis : Brace.Below 200 (cape h b).e h.s := c.small_s

variable [ArcTheory] [ElemTheory] [GenericTheory] {X} (s : Site h b X)
include s

theorem cap_norm (v) :
    size (difZ ((cape h b).cap gloss) X v) ≤
      max |(ray X ⬝ᵥ v) / (h.s * ep)| (5 / p * size v) := by
  rw [leave_size, cap_one (s.cone c)]
  exact max_le_max le_rfl (c.dif_cap_leave (s.cone c) v)

theorem cap_transverse (v) (hv : ray X ⬝ᵥ v = 0) :
    size (difZ ((cape h b).cap gloss) X v) ≤ 5 / p * size v := by
  have e := c.cap_norm s v
  rwa [hv, zero_div, abs_zero, max_eq_right (mul_nonneg
    (div_nonneg (by brace) c.p_pos.le) (size_nonneg _))] at e

end City

namespace Unpacked
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable {y : Brochure} {b : Bool} {v : K} {β w : ℝ} {k : Kit K} {X}
variable (r : Unpacked y b v β w k) (s : Site y.hall b X)
include r s

theorem probe : k.probe X ∈ Icc
    (0.999 / (y.hall.s * ep)) (1.001 / (y.hall.s * ep)) := by
  have c := r.city
  have e := r.loc_dif_one s (ray X)
  rw [City.cap_one (s.cone c)] at e
  unfold Kit.probe
  brace [c.keys, c.cap_norm s (ray X), e, s.unit c, s.ray_le c] c.small_e c.small_axis

theorem probe_pos : 0 < k.probe X :=
  (div_pos (by brace) (mul_pos r.city.s r.city.ep_pos)).trans_le (r.probe s).1

theorem error {w : V4 K} (hw : size w ≤ 1) :
    |difZ k.loc X w 1 / k.probe X - (ray X ⬝ᵥ w)| ≤ y.hall.s := by
  have c := r.city
  let v := w - (ray X ⬝ᵥ w) • ray X
  have hv : ray X ⬝ᵥ v = 0 := by
    rw [dotProduct_sub, dotProduct_smul, s.unit c, smul_eq_mul, mul_one, sub_self]
  have n : size v ≤ 5 := by vbrace expanding [v] [hw,s.ray_le c]
  have d := ((Sizes.size_vec_le ..).mp (r.loc_dif_le s v)).2 1
  have e : difZ k.loc X v 1 = difZ k.loc X w 1 - (ray X ⬝ᵥ w) * k.probe X := by
    have h := (r.loc_tip s 0).hol
    rw [h.difZ_dir_sub, h.difZ_dir_smul]; rfl
  rw [div_sub' (r.probe_pos s).ne', mul_comm, ← e]
  brace [c.keys, n, d, c.cap_transverse s v hv, r.probe s] c.small_e c.small_axis

theorem normal :
    size (k.normal X - ray X) ≤ y.hall.s := by
  refine (Sizes.size_vec_le ..).mpr ⟨r.city.s.le, fun i => ?_⟩
  have hv : size (Pi.single i 1 : V4 K) ≤ 1 := by
    rw [size_single, Sizes.scalar, abs_one]
  have e := r.error s hv
  rw [dotProduct_single, mul_one] at e
  exact e

theorem normal_price : Price β (k.normal X - ray X) :=
  price_size.mp (r.city.cost.price.of_le (size_nonneg _) (r.normal s))

end Unpacked

/-! ## Time shifts -/

section
omit [Request] [Design] [Forecast] [Yard] [Grain]

theorem bitSign_twice (b : Bool) (t : K) :
    bitSign b * (bitSign b * t) = t := by cases b <;> simp [bitSign]

abbrev tvec (t : K) : V4 K := ![t,0,0,0]

theorem shift4 (x : V4 K) (t : K) :
    x + tvec t = ![x 0 + t,x 1,x 2,x 3] :=
  ext4 rfl (add_zero _) (add_zero _) (add_zero _)

theorem berth_shift (c) (t : K) : c + tvec t ∈ berth ↔ c ∈ berth := by
  rw [shift4]; rfl

namespace Bay
variable (B : Bay K)

theorem orient_time (t : K) :
    B.orient (tvec t) = tvec (bitSign B.south * t) := by
  unfold Bay.orient bitSign
  split
  · exact ext4 (neg_one_mul _).symm rfl (neg_zero) (neg_zero)
  · rw [one_mul]

theorem gno_shift (X : V4 K) (t : K) :
    B.gno (X + tvec t) = B.gno X := by
  rw [gno, orient_add, orient_time, shift4]; rfl

theorem cap_shift (X : V4 K) (t : K) :
    B.cap gloss (X + tvec t) = B.cap gloss X + tvec (bitSign B.south * t) := by
  rw [cap, gno_shift, orient_add, orient_time]
  rw [shift4, shift4, shift4]
  rfl

theorem cart_shift (x : V4 K) (t : K) :
    B.cart gloss (x + tvec t) = B.cart gloss x + tvec (bitSign B.south * t) := by
  rw [shift4]
  simp only [cart, cartesian]
  rw [← B.orient_time, ← orient_add, shift4]; rfl

end Bay
end

omit [Request] [Design] [Forecast] [Yard] in
theorem Site.shift {h : Hall K} {b : Bool} {X} (s : Site h b X) (t : K) :
    Site h b (X + tvec t) := by
  constructor
  · rw [shift4]; exact s.north
  · rw [Bay.cap_shift, shift4]; exact s.mem

variable [Block]
namespace OnBoard
variable {y : Brochure} {b : Bool} {β w : ℝ} (f : OnBoard y b β w)
    {v v' dt : K} (s : inTime (y.nom v) (y.nom v') (bitSign b * dt))
include f s

theorem echo_jump {c} (hc : c ∈ berth) :
    (kit y b v').jump (c + tvec dt) = (kit y b v).jump c + tvec (bitSign b * dt) := by
  rw [(f.pack _).jump (berth_cabin ((berth_shift ..).mpr hc)),
    (f.pack _).jump (berth_cabin hc), (f.echo s).pos hc, Bay.cart_shift]
  rfl

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem echo_loc {X} (hx : (cape y.hall b).cap gloss X ∈ hold) :
    (kit y b v').loc (X + tvec (bitSign b * dt)) = (kit y b v).loc X + tvec dt := by
  let c := (kit y b v).fan.decode ((cape y.hall b).cap gloss X)
  have hc : c ∈ berth := (f.pack v).chamber.berth hx
  have e : (kit y b v').fan.Z (c + tvec dt) =
      (cape y.hall b).cap gloss (X + tvec (bitSign b * dt)) := by
    rw [(f.echo s).pos hc, Bay.cap_shift, show (cape y.hall b).south = b from rfl,
      bitSign_twice, (f.pack v).chamber.right hx]
  rw [(f.pack _).loc, (f.pack _).loc, ← e]
  exact (f.pack v').chamber.left (berth_cabin ((berth_shift ..).mpr hc))

theorem echo_dif {X} (hx : Site y.hall b X) (u : V4 K) :
    difZ (kit y b v').loc (X + tvec (bitSign b * dt)) u =
      difZ (kit y b v).loc X u := by
  have g := (Tip.id X u).add (Tip.const (tvec (bitSign b * dt)))
  rw [add_zero] at g
  have i := g.through ((f.pack v').loc_tip (hx.shift _) u).hol
  have l := (Tip.ofHol ((f.pack v).loc_tip hx u).hol u).add (.const (tvec dt))
  rw [add_zero] at l
  refine (i.congr ?_).val.symm.trans l.val
  have ne := ((cape y.hall b).cap_hol _ hx.pos).contAtZ.tendsto.eventually
    (Filter.eventually_mem_set.mpr (disc_mem_nhdsZ 0))
  exact ne.mono fun _ hz => f.echo_loc s (deck_disc hx.on_deck hz)

end OnBoard

/-! ## Secular comparisons -/

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]

namespace OnBoard
variable {y : Brochure} {b : Bool} {β w : ℝ} (f : OnBoard y b β w)
include f

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem city : City y.hall b β := (f.pack 0).city

theorem decode_delta (v v' : K) {x z} (hx : x ∈ hold) (hz : z ∈ hold) :
    size ((kit y b v').fan.decode z - (kit y b v).fan.decode x) ≤
      10^8 * (size (z-x) + y.hall.d ^ s 610 * min 1 |v'-v|) := by
  have g := (f.pack v').chamber
  have h := (f.pack v).chamber
  have d := (size_fst_le _).trans (f.drift v v' (h.berth hx))
  change size ((kit y b v').fan.Z _ - (kit y b v).fan.Z _) ≤ _ at d
  rw [h.right hx, size_sub_rev] at d
  refine (g.lower (g.mem hz) (h.mem hx)).trans (mul_le_mul_of_nonneg_left ?_ (by brace))
  rw [g.right hz]
  exact (size_sub_le_size_sub_add_size_sub _ x _).trans (add_le_add le_rfl d)

theorem delta (v v' : K) {X Y} (hx : Site y.hall b X) (hy : Site y.hall b Y) :
    size ((kit y b v').loc Y - (kit y b v).loc X) ≤
      10^8 * (size ((cape y.hall b).cap gloss Y - (cape y.hall b).cap gloss X) +
        y.hall.d ^ s 610 * min 1 |v'-v|) := by
  rw [(f.pack _).loc, (f.pack _).loc]
  exact f.decode_delta _ _ hx.holds hy.holds

variable (coin : Price 0 (y.hall.d ^ s 610)) {v v' : K} {t : ℝ}
include coin

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem Z_high (hv : High t (v'-v)) {c} (hc : c ∈ berth) :
    High t ((kit y b v').fan.Z c - (kit y b v).fan.Z c) := by
  have d := (size_fst_le _).trans (f.drift v v' hc)
  apply high_by hv (show Price 0 |y.hall.d ^ s 610| by zprice [coin])
  rw [Sizes.scalar]
  exact d.trans (mul_le_mul (le_abs_self _) (min_le_right ..)
    (le_min (by brace) (abs_nonneg _)) (abs_nonneg _))

theorem decode_high {x z} (hx : x ∈ hold) (hz : z ∈ hold)
    (hv : High t (v'-v)) (d : High t (z-x)) :
    High t ((kit y b v').fan.decode z - (kit y b v).fan.decode x) := by
  have g := (f.pack v').chamber
  have h := (f.pack v).chamber
  apply (g.high_iff (g.mem hz) (h.mem hx)).mp
  rw [g.right hz]
  refine d.sub_trans ?_
  have e := (f.Z_high coin hv (h.berth hx)).sub_symm
  rwa [h.right hx] at e

theorem loc_high {X Y} (hx : Site y.hall b X) (hy : Site y.hall b Y)
    (hv : High t (v'-v)) (d : High t (Y-X)) (r : High t (y.hall.R Y - y.hall.R X)) :
    High t ((kit y b v').loc Y - (kit y b v).loc X) := by
  rw [(f.pack _).loc,(f.pack _).loc]
  exact f.decode_high coin hx.holds hy.holds hv (f.city.cap_high
    (hy.cone f.city) (hx.cone f.city) d r)

end OnBoard

theorem DriftYear.loc_price {y z : Brochure} {b : Bool} {β t u : ℝ}
    (d : DriftYear y z b) (fy : OnBoard y b β t) (fz : OnBoard z b β u)
    (e : z.hall = y.hall) (v) {X} (hx : Site y.hall b X) :
    Price (y.slip.x * y.slip.page.v 210)
      ((kit z b v).loc X - (kit y b v).loc X) := by
  have g := fz.pack v
  have h := fy.pack v
  have hz : Site z.hall b X := e.symm ▸ hx
  apply (g.chamber.price_iff (g.loc_mem hz) (h.loc_mem hx)).mp
  rw [g.pos_loc hz,e, ← h.pos_loc hx]
  exact (d.price v (h.loc_berth hx)).fst.sub_symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
