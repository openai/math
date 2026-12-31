module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallMeter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Emission periods and widths: the tapered box

Kinematics of the slightly anisotropic neighborhoods used in envelope control.
For example `Chance.Valid` and the layout guarantee stable widths and a neighborhood
of every point through which the exact same labels stay active. Also: at any actual
nonzero-frequency activity, the taper does *not* interfere with the designated radial
width. We include the maps between place and box coordinates.

Used in ADS demit (wave solver).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

namespace Chance
/-- The taper cost, part of the radial width. -/
abbrev taperPrice (c : Chance) (x y : K) := c.floorPrice c.boxEnd x y

theorem zeta_gt (c : Chance) : 0 < c.zeta := by xpay c.y.pos []

namespace Valid
variable {c : Chance} (v : c.Valid) {x x' y y' : K} {u : KV 4}
include v

theorem tip_pos (y) : 0 < c.emitFloor y := c.emit.floor_pos v y

theorem taper_exact (x y : K) : ExactPrice (c.taperPrice x y) (max x (c.emitFloor y)) :=
  price_floorPrice c ((v.tip_pos y).trans_le (le_max_right _ _)).ne'

theorem taper_le (x y) : c.taperPrice x y ≤ c.f * 10 :=
  ((v.taper_exact x y).price.of_le (v.tip_pos y).le (le_max_right _ _)).le
    (c.emit.floor_low v y)

theorem taper_ge (h : Price (c.ω * 0.270) x) (y) :
    c.ω * 0.270 ≤ c.taperPrice x y := by
  apply Price.le _ (v.taper_exact x y).low
  rcases le_total x (c.emitFloor y) with hc|hc
  · rw [max_eq_right hc]; exact c.emit.floor_price v y
  · rwa [max_eq_left hc]

theorem window_iff : u ∈ c.window ↔ c.emit.wake (u 2) (u 3) ∧ Fuzzy (u 2) (2 * c.d.Ldiam) := by
  rw [Frame.wake_iff _ v, ← Fuzzy.neg_iff, neg_neg, Frame.base, ← neg_mul]
  rfl

theorem box_iff : u ∈ c.box ↔ Price (c.ω * 0.270) (u 2) ∧ c.emit.wake (u 2) (u 3) := by
  refine ⟨fun h => ⟨h.2, (v.window_iff.mp h.1).1⟩, fun ⟨r, b⟩ => ⟨v.window_iff.mpr ⟨b, ?_⟩, r⟩⟩
  apply Fuzzy.of_le
  have e := (r.high (by xpay c.y.pos [])).abs_lt c.L_exact.low
  rw [abs_of_pos c.L_pos] at e
  exact (le_abs_self _).trans (e.le.trans (le_mul_of_one_le_left c.L_pos.le (by norm_num)))

theorem wake_nonneg (h : 0 ≤ x) (y) : c.emit.wake x y :=
  (Frame.wake_iff _ v).mpr (Fuzzy.of_le ((neg_nonpos.mpr h).trans (c.emit.base_pos v y).le))

theorem box_pocket (hu : u ∈ c.box) : u ∈ c.b.pocketBand :=
  v.band_depth (hu.2.high (by xpay c.y.pos []))

theorem box_bed (h : c.Bed (u 2)) (a : c.d.Ap c.b 510 (u 3)) : u ∈ c.box := by
  rw [v.box_iff, Frame.wake_iff _ v, Frame.base, Frame.floor_inner _ v a]
  refine ⟨h.price, ?_⟩
  rw [← Fuzzy.neg_iff, neg_neg, ← neg_mul]
  exact Fuzzy.trans_left h.1 (mul_le_mul_of_nonneg_right (by norm_num) c.boxEnd_pos.le)

variable [ArcTheory] [ElemTheory]

theorem taper_anti (dx : Fuzzy x (max x' (c.emitFloor y'))) (dy : y' ∈ disc c.dfee y) :
    c.taperPrice x' y' ≤ c.taperPrice x y := by
  apply Price.le _ (v.taper_exact x y).low
  apply Fuzzy.price _ ((v.tip_pos y).le.trans (le_max_right _ _)) (v.taper_exact x' y').price
  rcases le_total x (c.emitFloor y) with h|h
  · rw [max_eq_right h]
    exact (c.emit.floor_fuzzy v (High.sub_symm dy)).trans_right (le_max_right _ _)
  · rwa [max_eq_left h]

theorem wake_perturb (h : c.emit.wake x y) (dx : x' ∈ disc (c.taperPrice x y) x)
    (dy : y' ∈ disc c.dfee y) : c.emit.wake x' y' := by
  have t := (v.taper_exact x y).low
  rcases le_total x (c.emitFloor y) with e|e
  · rw [max_eq_right e] at t
    have b : Low (c.taperPrice x y) (c.emit.base y) := by
      change Low _ (1e-6 * c.emitFloor y); zprice [t]
    exact c.emit.wake_perturb v h dx b dy
  · rw [max_eq_left e] at t
    apply v.wake_nonneg
    have hx := High.abs_lt dx t
    rw [abs_of_pos ((v.tip_pos _).trans_le e), abs_lt] at hx
    simpa using (lt_sub_iff_add_lt.mp hx.1).le

theorem taper_eq (dx : x' ∈ disc (c.taperPrice x y) x) (dy : y' ∈ disc c.dfee y) :
    c.taperPrice x' y' = c.taperPrice x y := by
  have t := (v.taper_exact x y).low
  apply le_antisymm (v.taper_anti _ dy) (v.taper_anti
    ((Fuzzy.of_le (le_max_left _ _)).perturb t dx) (High.sub_symm dy))
  rcases le_total x (c.emitFloor y) with e|e
  · exact ((c.emit.floor_fuzzy v (High.sub_symm dy)).trans_left e).trans_right (le_max_right _ _)
  · rw [max_eq_left e] at t
    exact ((Fuzzy.refl _).perturb_right t dx).trans_right (le_max_left _ _)

theorem box_perturb {u' : KV 4} (h : u ∈ c.box)
    (dx : u' 2 ∈ disc (c.taperPrice (u 2) (u 3)) (u 2))
    (dy : u' 3 ∈ disc c.dfee (u 3)) : u' ∈ c.box := by
  rw [v.box_iff] at h ⊢
  refine ⟨?_, v.wake_perturb h.2 dx dy⟩
  simpa using ((High.price dx).mono (v.taper_ge h.1 _)).add h.1

end Valid
end Chance

omit [Request] [Design] [Forecast] in
section
namespace ApertWidth

variable {w : ApertWidth} {u v : KV 4} {a b : KV 3} {p : ℝ}

theorem cart_self : u ∈ w.cart u :=
  ⟨mem_disc_self, mem_disc_self, mem_disc_self, mem_disc_self⟩

theorem slab_self : (a, u) ∈ w.slab a u :=
  ⟨mem_disc_self, cart_self⟩

theorem cart_eq (h : v ∈ w.cart u) : w.cart v = w.cart u := by
  unfold cart
  rw [disc_eq h.1, disc_eq h.2.1, disc_eq h.2.2.1, disc_eq h.2.2.2]

theorem slab_eq (h : (b, v) ∈ w.slab a u) : w.slab b v = w.slab a u := by
  rw [slab, disc_eq h.1, cart_eq h.2]
  rfl

theorem disc_sub_cart (t : w.tz ≤ p) (x : w.radial ≤ p) (y : w.angular ≤ p) :
    disc p u ⊆ w.cart u := fun _ h =>
  ⟨(High.apply h 0).mono t, (High.apply h 1).mono t, (High.apply h 2).mono x,
    (High.apply h 3).mono y⟩

theorem disc_sub_slab (s : w.sky ≤ p) (t : w.tz ≤ p) (x : w.radial ≤ p)
    (y : w.angular ≤ p) : disc p (a, u) ⊆ w.slab a u := fun _ h =>
  ⟨(High.fst h).mono s, disc_sub_cart t x y (High.snd h)⟩

theorem cart_sub_disc (t : p ≤ w.tz) (x : p ≤ w.radial) (y : p ≤ w.angular) :
    w.cart u ⊆ disc p u := by
  intro v h
  apply high_pi_iff.mpr
  intro i
  fin_cases i
  · exact High.mono h.1 t
  · exact High.mono h.2.1 t
  · exact High.mono h.2.2.1 x
  · exact High.mono h.2.2.2 y

theorem slab_sub_disc (s : p ≤ w.sky) (t : p ≤ w.tz) (x : p ≤ w.radial)
    (y : p ≤ w.angular) : w.slab a u ⊆ disc p (a, u) := fun _ h =>
  (High.mono h.1 s).pair (cart_sub_disc t x y h.2)

theorem wide_cart : WideZ (w.cart u) := by
  refine ⟨_, fun v h => (disc_sub_cart (le_max_left ..)
    ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))).trans (cart_eq h).subset⟩

theorem wide_slab : WideZ (w.slab a u) := .prod (.disc ..) wide_cart

end ApertWidth
end

namespace Chance
theorem yWidth_anti (c : Chance) (X) {x z} (h : x ≤ z) :
    c.yWidth X z ≤ c.yWidth X x := sub_le_sub_left (c.turn_mono _ (.inl h)) _

namespace Valid
variable {c : Chance} (v : c.Valid)
include v

theorem normal_ge (X w x) : 0.4 * c.ω ≤ c.normalWidth X w x :=
  v.room.beam_lo.le.trans (v.room.normal_ge ..)

theorem normal_le (X w x) : c.normalWidth X w x ≤ 0.601 * c.ω :=
  (v.room.normal_le ..).trans (by xpay c.y.pos [And.intro v.room.1 v.room.2])

theorem radial_ge (X w x y) : 0.4 * c.ω ≤ (c.width X w x y).radial :=
  (v.normal_ge ..).trans (le_max_left ..)

theorem radial_le (X w x y) : (c.width X w x y).radial ≤ c.f * 11 :=
  max_le ((v.normal_le ..).trans (by xpay c.y.pos []))
    ((add_le_add_left (v.taper_le ..) _).trans (by xpay c.y.pos []))

theorem angular_ge (X x) : 0.2 * c.ω ≤ c.yWidth X x :=
  le_trans (by xpay c.y.pos [And.intro v.room.1 v.room.2]) (c.yCore_le ..)

theorem angular_le {X x} (hc : Price (c.ω * 0.270) X) (hx : Price (c.ω * 0.270) x) :
    c.yWidth X x ≤ 0.266 * c.ω := by
  rw [yWidth, sub_le_comm, c.le_turn_iff]
  exact ⟨by xpay c.y.pos [And.intro v.room.1 v.room.2],
    .inr ((hc.sub hx).mono (by xpay c.y.pos [And.intro v.room.1 v.room.2]))⟩

theorem cart_disc (X w) (u : KV 4) :
    (c.width X w (u 2) (u 3)).cart u ⊆ disc (2 * c.η) u :=
  ApertWidth.cart_sub_disc le_rfl
    (le_trans (by xpay c.y.pos []) (v.radial_ge ..))
    (le_trans (by xpay c.y.pos []) (v.angular_ge ..))

theorem disc_cart {X} {u : KV 4} (hc : Price (c.ω * 0.270) X)
    (hx : Price (c.ω * 0.270) (u 2)) (w) :
    disc (c.f * 11) u ⊆ (c.width X w (u 2) (u 3)).cart u :=
  ApertWidth.disc_sub_cart (show 2 * c.η ≤ _ by xpay c.y.pos [])
    (v.radial_le ..) ((v.angular_le hc hx).trans (by xpay c.y.pos []))

theorem disc_slab {X} {u : KV 4} (hc : Price (c.ω * 0.270) X)
    (hx : Price (c.ω * 0.270) (u 2)) (w a) :
    disc (c.f * 11) (a, u) ⊆ (c.width X w (u 2) (u 3)).slab a u :=
  fun _ h => ⟨(High.fst h).mono (show c.η ≤ _ by xpay c.y.pos []),
    v.disc_cart hc hx _ (High.snd h)⟩

variable {X : K} {w : GaugeWidth} {u u' : KV 4}

theorem angle_fee (h : u' ∈ (c.width X w (u 2) (u 3)).cart u) : u' 3 ∈ disc c.dfee (u 3) :=
  disc_anti (le_trans (by xpay c.y.pos []) (v.angular_ge ..)) h.2.2.2

omit v in
theorem taper_disc (h : u' ∈ (c.width X w (u 2) (u 3)).cart u) :
    u' 2 ∈ disc (c.taperPrice (u 2) (u 3)) (u 2) :=
  disc_anti ((le_add_of_nonneg_right c.zeta_gt.le).trans (le_max_right ..)) h.2.2.1

variable [ArcTheory] [ElemTheory]

theorem width_eq (h : u' ∈ (c.width X w (u 2) (u 3)).cart u) :
    c.width X w (u' 2) (u' 3) = c.width X w (u 2) (u 3) := by
  have t := v.taper_eq (taper_disc h) (v.angle_fee h)
  have r : c.Radial X w (u 2) (u' 2) := (High.price h.2.2.1).mono (le_max_left ..)
  unfold width; unfold taperPrice at t
  rw [t, r.normal_eq v.room, r.y_eq v.room]

theorem cart_box (hu : u ∈ c.box) (h : u' ∈ (c.width X w (u 2) (u 3)).cart u) :
    u' ∈ c.box :=
  v.box_perturb hu (taper_disc h) (v.angle_fee h)

theorem disc_box (hu : u ∈ c.box) : disc (c.f * 11) u ⊆ c.box :=
  fun _ h => v.cart_box hu (v.disc_cart .zero hu.2 .glow h)

theorem wide_box : WideZ c.box := ⟨_, fun _ => v.disc_box⟩

end Valid
end Chance

namespace Road
variable {R : Road} {w : GaugeWidth} {u v : KV 4} {a b : KV 3}
variable (cv : R.c.Valid)
include cv

section
variable [ArcTheory] [ElemTheory]

theorem width_eq (h : v ∈ (R.width w u).cart u) : R.width w v = R.width w u :=
  cv.width_eq h

theorem slab_eq (h : (b, v) ∈ (R.width w u).slab a u) :
    (R.width w v).slab b v = (R.width w u).slab a u := by
  rw [width_eq cv h.2, ApertWidth.slab_eq h]

theorem slab_box (hu : u ∈ R.c.box) {z} (h : z ∈ (R.width w u).slab a u) :
    z.2 ∈ R.c.box := cv.cart_box hu h.2

end

theorem slab_place {z} (h : z ∈ (R.width w u).slab a u) :
    R.c.place z.1 z.2 ∈ R.hood w (R.c.place a u) := by
  refine ⟨High.pair ?_ (High.apply h.1 2), tail_cell h.2⟩
  simp only [Chance.place, Ann.pocket, Matrix.cons_val_zero]
  rw [add_sub_add_comm]
  refine High.add ?_ (High.apply h.1 0)
  rw [← sub_mul, ← sub_mul]
  have g : High (2 * R.c.η) _ := h.2.1
  exact ((g.mul_price cv.unit_price).mul_price cv.red_exact.price).mono
    (by xpay R.c.y.pos [])

theorem slab_z {z} (h : z ∈ (R.width w u).slab a u) :
    (R.c.b.pocket z.2 1 + z.1 1) ∈ disc R.c.η (R.c.b.pocket u 1 + a 1) := by
  change High R.c.η
    (z.2 1 * R.c.b.pocketUnit / 3 + z.1 1 - (u 1 * R.c.b.pocketUnit / 3 + a 1))
  rw [add_sub_add_comm, ← sub_div, ← sub_mul]
  refine High.add ?_ (High.apply h.1 1)
  have g : High (2 * R.c.η) _ := h.2.2.1
  exact ((g.mul_price cv.unit_price).div (show Low 0 _ by zprice [])).mono
    (by xpay R.c.y.pos [])

omit cv in
theorem section_slab {p q : Place}
    (e : (R.width w (mid p)).radial = R.c.normalWidth R.center w p.2.1)
    (h : q ∈ R.hood w p) :
    (sky (origin q), mid q) ∈ (R.width w (mid p)).slab (sky (origin p)) (mid p) := by
  refine ⟨high_pi_iff.mpr ?_, mem_disc_self, mem_disc_self, ?_, h.2.2⟩
  · intro i
    fin_cases i
    · exact High.fst h.1
    · exact mem_disc_self
    · exact High.snd h.1
  · rw [e]
    exact h.2.1

end Road

theorem Kiosk.center270 (k : Kiosk) : Price (k.c.ω * 0.270) k.center :=
  (Kiosk.Middle.center k).bed.price

namespace Gateway
variable {f : Gateway} {u : KV 4}

theorem box_of_act (v : f.c.Valid) (h : f.road.Act (u 2)) : u ∈ f.c.box :=
  v.box_iff.mpr ⟨h.1.price, v.wake_nonneg (Fuzzy.nonneg h.2 (half_pos (mon_pos _)).le) _⟩

theorem taper_of_zone (v : f.c.Valid) {x y}
    (h : f.road.Act x ∨ f.c.d.Ap f.c.b 510 y) :
    f.c.taperPrice x y ≤ f.c.ω * 0.275 := by
  have p := (v.taper_exact x y).price
  rcases h with h|h
  · have a : Low (f.c.ω * 0.275) (f.road.center / 2) := by
      change Low _ (mon (f.c.ω * 0.275) / 2)
      zprice []
    exact p.le ((Fuzzy.trans_right h.2 (le_max_left ..)).low (half_pos (mon_pos _)).le a)
  · have r : Price _ (f.c.emitFloor y) := p.of_le (v.tip_pos _).le (le_max_right ..)
    have e : f.c.emitFloor y = f.c.boxEnd := f.c.emit.floor_inner v h
    rw [e] at r
    exact (r.le f.c.boxEnd_exact.low).trans (by xpay f.c.y.pos [])

theorem radial_of_zone (v : f.c.Valid) (h : f.road.Act (u 2) ∨ f.c.d.Ap f.c.b 510 (u 3)) (w) :
    (f.road.width w u).radial = f.c.normalWidth f.center w (u 2) :=
  max_eq_left (le_trans ((add_le_add_left (taper_of_zone v h) _).trans (by xpay f.c.y.pos []))
    (v.normal_ge ..))

namespace Won
variable (g : f.Won) (v : f.c.Valid) {ℓ : f.register.Label} {t x y : K} {n : ℕ}
include g

theorem ap_live (hn : n ≤ f.c.wall) (h : f.road.LiveAt n ℓ t x y)
    (hne : ℓ.D ≠ 0 ∨ ℓ.E ≠ 0) : f.c.d.Ap f.c.b 520 y := by
  rcases hne with hd|he
  · obtain ⟨l, hne⟩ := Finsupp.ne_iff.mp hd
    exact ((g.rays l).here hn (h.tube hne)).ap
  · obtain ⟨i, hne⟩ := Finsupp.ne_iff.mp he
    have r := g.orchestra.valid i
    exact r.aperture (r.footprint (h.outer hne) .zero)

include v

theorem middle_live (h : f.road.LiveAt n ℓ t x y) (hne : ℓ.G ≠ 0) : f.Middle x := by
  obtain ⟨_, hj⟩ := Finsupp.ne_iff.mp hne
  exact g.good.halo_middle v.room (h.halo hj)

theorem zone_live (hn : n ≤ f.c.wall) (h : f.road.LiveAt n ℓ t x y) (hne : ℓ ≠ 0) :
    f.road.Act x ∨ f.c.d.Ap f.c.b 510 y := by
  by_cases de : ℓ.D ≠ 0 ∨ ℓ.E ≠ 0
  · exact .inr ((g.ap_live hn h de).mono f.c.Δ_pos.le (by norm_num))
  · push Not at de
    have m := g.middle_live v h (fun e => hne (Register.Label.ext de.1 de.2 e))
    exact .inl ⟨m.bed, m.range⟩

theorem radial_live (hn : n ≤ f.c.wall) (h : f.road.LiveAt n ℓ t (u 2) (u 3)) (hne : ℓ ≠ 0) (w) :
    (f.road.width w u).radial = f.c.normalWidth f.center w (u 2) :=
  radial_of_zone v (g.zone_live v hn h hne) w

theorem box_live (hn : n ≤ f.c.wall) (h : f.road.LiveAt n ℓ t (u 2) (u 3)) (hne : ℓ ≠ 0)
    (bed : f.c.Bed (u 2)) : u ∈ f.c.box :=
  (g.zone_live v hn h hne).elim (box_of_act v) (v.box_bed bed)

theorem slab_active (hn : n ≤ f.c.wall) {w a z} (hz : z ∈ (f.road.width w u).slab a u) :
    f.road.Active n ℓ z.1 z.2 ↔ f.road.Active n ℓ a u := by
  have h := Road.slab_place v hz
  exact ⟨g.live_hood v.room hn ((Road.hood_eq v.room h).symm.subset Road.hood_self),
    g.live_hood v.room hn h⟩

end Won
end Gateway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
