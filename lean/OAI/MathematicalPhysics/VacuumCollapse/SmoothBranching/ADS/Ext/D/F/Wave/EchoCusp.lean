module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Receiver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Nonempty wave on a short chord

At any gap where an input label is active, we analyze the phase on the
ride through this gap. Its speed exceeds the inverse ear scale by a
power, giving nonstationarity. The rider persists through much larger
gaps than this scale, giving quadratic control automatically.

When the echo gap itself is tiny (at least ear price), we show variation
of the phase increment is small across packet width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

open Clip Geo.Echo

structure Zone (f : Gateway) (n : ℕ) (ℓ : f.register.Label) (a : KV 3) (u : K4) : Prop where
  box : u ∈ f.c.box
  active : f.road.Active n ℓ a u
  ne : ℓ ≠ 0
  cost : n ≤ f.c.wall

namespace Zone
variable {f : Gateway} (g : f.Usable) {n} {ℓ} {a} {u v}
variable (z : Zone f n ℓ a u)
include g z

theorem rig : f.RigStage ℓ (f.c.place a u) := stage g z.cost z.box z.active

theorem hol : Hol (f.road.phase ℓ a) (neighborhood f u) :=
  phase_hol g z.cost z.box z.active _

theorem cart : disc (0.61 * f.c.ω) u ⊆ neighborhood f u :=
  active_cart g.won g.valid z.cost z.active z.box z.ne _

variable [ArcTheory]

theorem gradient (v) :
    difZ (f.road.phase ℓ a) u v = f.road.momentum ℓ (f.c.place a u) ⬝ᵥ v := by
  have h : HolAt (f.road.chirp ℓ).space (f.c.place a u).2 :=
    (g.rig.here (z.rig g)).space.atZ Gateway.Won.near_dCell
  have p : f.road.phase ℓ a = (f.road.chirp ℓ).phase f.c a :=
    funext fun _ => (f.road.chirp_phase ..).symm
  have e : f.road.momentum ℓ (f.c.place a u) = (f.road.chirp ℓ).momentum f.c u :=
    Chirp.momentum_bridge (u := u) h rfl f.c
  simp only [p, e]
  exact (Chirp.momentum_dot (u := u) h f.c v a).symm

theorem move [ElemTheory] (hv : v ∈ neighborhood f u) : Zone f n ℓ a v :=
  ⟨g.valid.cart_box z.box hv,
    (g.won.slab_active g.valid z.cost (z := (a,v)) ⟨mem_disc_self, hv⟩).mpr z.active,
    z.ne, z.cost⟩

end Zone

theorem neighborhood_eq [ArcTheory] [ElemTheory] {f : Gateway} (g : f.Usable) {u v}
    (hv : v ∈ neighborhood f u) : neighborhood f v = neighborhood f u := by
  unfold neighborhood
  rw [Road.width_eq (R := f.road) g.valid hv, ApertWidth.cart_eq hv]

namespace Receiver
open scoped XPay
variable {f : Gateway} {s : Slip} {B : Type} {E : Move B}
variable (L : Receiver f s E) (g : f.Usable) (S : Step f.c s)
variable {u : K4} {h : K}

variable {n : ℕ} {ℓ : f.register.Label} {a : KV 3}

/-- Test at a gap. We do *not* require the observation in the box. -/
structure Cusp (n : ℕ) (ℓ : f.register.Label) (a : KV 3) (u : K4) (h : K) : Prop where
  awake : L.On
  row : u ∈ L.p.rows
  price : Price (span s) h
  zone : Zone f n ℓ a (L.m.child u h)

theorem zero_cusp (awake : L.On) (r : u ∈ L.p.rows) (z : Zone f n ℓ a u) :
    L.Cusp n ℓ a u 0 :=
  ⟨awake, r, .zero, by rw [(L.info.ride awake).start r]; exact z⟩

def bend (ℓ : f.register.Label) (a u) (h : K) :=
  f.road.phase ℓ a (L.m.child u h)

def broad (f : Gateway) := 0.666 * f.c.ω

def edge (f : Gateway) (ℓ) := f.ear ℓ + 0.006 * f.c.ω

include S in
theorem span_broad : span s ≤ broad f := by
  rw [S.span, broad]; xpay f.c.y.pos []

theorem broad_ear (f : Gateway) (ℓ) : broad f < f.ear ℓ :=
  lt_of_lt_of_le (by rw [broad]; xpay f.c.y.pos []) (f.ear_lo ℓ)

theorem broad_edge (f : Gateway) (ℓ) : broad f ≤ edge f ℓ :=
  (broad_ear f ℓ).le.trans (le_add_of_nonneg_right (by xpay f.c.y.pos []))

namespace Cusp
variable {L} (c : L.Cusp n ℓ a u h)
include c S

theorem child_hol : Hol (L.m.child u) (disc (broad f) h) :=
  (((L.info.ride c.awake).flight L.rates).hol_fix (L.rates.wide c.row) c.price).mono
    (disc_anti (span_broad S))

include g
variable [ArcTheory]

theorem maps : Set.MapsTo (L.m.child u) (disc (broad f) h)
    (neighborhood f (L.m.child u h)) :=
  fun _ hx => c.zone.cart g
    ((((L.info.ride c.awake).flight L.rates).step
      (L.rates.wide c.row) c.price (span_broad S) hx).mono
      (by rw [broad]; xpay f.c.y.pos []))

theorem bend_hol : Hol (L.bend ℓ a u) (disc (broad f) h) :=
  (c.zone.hol g).comp (c.child_hol S) (c.maps g S)

theorem move [ElemTheory] {x} (hx : x ∈ disc (broad f) h) : L.Cusp n ℓ a u x :=
  ⟨c.awake, c.row, price_of_mem c.price (disc_anti (span_broad S) hx),
    c.zone.move g (c.maps g S hx)⟩

theorem derivative :
    difZ (L.bend ℓ a u) h 1 =
      f.road.momentum ℓ (f.c.place a (L.m.child u h)) ⬝ᵥ L.m.velocity u h :=
  (((c.zone.hol g).atZ (ApertWidth.wide_cart.near ApertWidth.cart_self)).difZ_comp
    ((c.child_hol S).at_disc mem_disc_self) 1).trans (c.zone.gradient g _)

omit g S in
theorem velocity : Price 0 (L.m.velocity u h) :=
  ((L.info.ride c.awake).flight L.rates).velocity (L.rates.wide c.row) c.price

theorem test :
    f.c.VectorTest (f.c.place a (L.m.child u h)) (L.m.velocity u h) := by
  have e := g.rig.rock.pocket (c.zone.rig g).rock (u := L.m.child u h) rfl
  have t := (L.info.ride c.awake).valid c.row c.price
  rw [CheckL, ← e, S.span] at t
  obtain ⟨y, b, ax, nu, p⟩ := t
  exact ⟨c.velocity, b.1, y, ax, nu, p⟩

variable [MeridianTheory]

theorem fast : Low (-f.ear ℓ - 0.015 * f.c.ω) (difZ (L.bend ℓ a u) h 1) := by
  rw [c.derivative g S]
  exact g.sturdy.speed (c.zone.rig g) (c.test g S) c.zone.ne

theorem bound : Price (-f.ear ℓ - 0.1 * f.c.ω) (difZ (L.bend ℓ a u) h 1) := by
  rw [c.derivative g S]
  simpa using (g.sturdy.strength (c.zone.rig g)).dotZ c.velocity

omit c g S [MeridianTheory] [Request] [Design] [Forecast] in
private theorem osc {p q r : ℝ} {F : K → K} {x}
    (hol : Hol F (disc r h)) (bound : ∀ z ∈ disc r h, Price p (difZ F z 1))
    (hx : x ∈ disc r h) (d : Price q (x-h)) : Price (p + q) (F x - F h) := by
  refine hol.price_sub_of_difZ (fun z hz v hv => ?_) hx mem_disc_self d
  have t := hv.smul (bound z hz)
  rwa [← (hol.at_disc hz).difZ_dir_smul, smul_eq_mul, mul_one, zero_add] at t

variable [ElemTheory]

theorem kill [OscTheory] {F : K → KC}
    (hol : Hol (fun x => KC.phase (-L.bend ℓ a u x) * F x) (disc (edge f ℓ) h)) :
    NonstationaryZ (edge f ℓ) F h := by
  have x := c.fast g S
  have y := c.bend_hol g S
  refine (nonstationaryZ_of_phase (broad_edge f ℓ) ?_ y (fun _ hz =>
    osc y (fun _ hx => (c.move g S hx).bound g S) hz (High.price hz))
    hol .one (fun e => ?_)).congr ?_
  · rw [edge, broad]
    linarith only [f.ear_lo ℓ, show 0 < f.c.ω by xpay f.c.y.pos []]
  · refine x (e.high ?_)
    rw [edge]
    linarith only [show 0 < f.c.ω by xpay f.c.y.pos []]
  · intro z _
    dsimp only
    rw [smul_eq_mul, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]

omit [ElemTheory] [MeridianTheory] in
theorem velocity_change {v} (hv : v ∈ neighborhood f u) :
    Price (0.18 * f.c.ω) (L.m.velocity v h - L.m.velocity u h) := by
  have t := (L.info.ride c.awake).flight L.rates
  rw [← zero_add (0.18 * _)]
  refine price_sub_rows
    (t.hol_velocity.comp (Hol.id.pair (.const h))
      (fun _ hx => ⟨L.rates.wide hx, L.rates.mem c.price⟩))
    (fun _ hx => t.velocity (L.rates.wide hx) c.price) c.row (L.rows g S c.row hv)
    ((High.price hv.2.2.1).mono ?_) ((High.price hv.2.2.2).mono ?_)
  · exact (add_le_add_left (L.r_fee S).le _).trans
      (le_trans (by xpay f.c.y.pos []) (g.valid.radial_ge ..))
  · exact (add_le_add_left (L.s_fee S).le _).trans
      (le_trans (by xpay f.c.y.pos []) (g.valid.angular_ge ..))

omit [ElemTheory] in
theorem variation {v} (hv : v ∈ neighborhood f u) (d : L.Cusp n ℓ a v h)
    (t : L.m.child v h ∈ neighborhood f (L.m.child u h)) :
    Price (-f.ear ℓ) (difZ (L.bend ℓ a v) h 1 - difZ (L.bend ℓ a u) h 1) := by
  have b := c.zone.rig g
  have p := g.sturdy.strength_change b (x := f.c.place a (L.m.child v h))
    (Road.cell_anti (Road.tail_cell t))
  have pos : 0 < f.c.ω := by xpay f.c.y.pos []
  have x := p.dotZ d.velocity
  have y := (g.sturdy.strength b).dotZ (c.velocity_change g S hv)
  rw [sub_dotProduct] at x
  rw [dotProduct_sub] at y
  rw [d.derivative g S, c.derivative g S]
  exact (x.mono (by linarith only [pos])).sub_trans (y.mono (by linarith only [pos]))

end Cusp

variable [ArcTheory] [ElemTheory] (z : Zone f n ℓ a u) (w : L.On) (r : u ∈ L.p.rows)
include g S z w r

omit [ElemTheory] in
theorem close (k : h ∈ disc (broad f) 0) : L.m.child u h ∈ neighborhood f u := by
  have e := (L.zero_cusp w r z).maps g S k
  rwa [(L.info.ride w).start r] at e

theorem across {v} (hv : v ∈ neighborhood f u) (k : h ∈ disc (broad f) 0) :
    L.m.child v h ∈ neighborhood f (L.m.child u h) := by
  rw [neighborhood_eq g (L.close g S z w r k), ← neighborhood_eq g hv]
  exact L.close g S (z.move g hv) w (L.rows g S r hv) k

theorem trace [MeridianTheory] (p : Price (f.ear ℓ) h) :
    Trace f n ℓ a u (L.m.child · h) := by
  have k : h ∈ disc (broad f) 0 := by
    rw [mem_disc, sub_zero]; exact p.high (broad_ear f ℓ)
  have t := z.move g (L.close g S z w r k)
  refine ⟨t.box, t.active, fun _ hv => L.across g S z w r hv k, fun v hv => ?_⟩
  have rv := L.rows g S r hv
  have c := L.zero_cusp w r z
  have d := L.zero_cusp w rv (z.move g hv)
  have a' := c.bend_hol g S
  have b := d.bend_hol g S
  have x := Cusp.osc (p := -f.ear ℓ) (b.sub a') (fun x hx => by
    rw [(b.at_disc hx).difZ_sub (a'.at_disc hx)]
    exact (c.move g S hx).variation g S hv (d.move g S hx) (L.across g S z w r hv hx))
    k (q := f.ear ℓ) (by rwa [sub_zero])
  unfold bend at x
  rw [neg_add_cancel, (L.info.ride w).start r, (L.info.ride w).start rv] at x
  rw [leap_eq _ a, leap_eq _ a, sub_sub_sub_comm]
  exact x

end Receiver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
