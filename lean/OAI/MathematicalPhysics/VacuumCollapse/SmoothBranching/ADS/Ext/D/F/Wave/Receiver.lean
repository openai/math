module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.EchoAerial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Ride
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Short-chord echoes

For empty labels use a radial change of variables to preserve
even very expensive (depth-tapered) widths.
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

structure Receiver (f : Gateway) (s : Slip) {B : Type} (E : Move B) where
  m : Ping
  x : K
  y : K
  H : ℝ
  info : m.Short f.c.b.pocketChart (short s x y) (ζL s) H (span s) s.dial.Ldiam
    (legL s) (CheckL f.c.b s) E

namespace Receiver
open scoped XPay

variable {f : Gateway} {s : Slip} {B : Type} {E : Move B}
variable (L : Receiver f s E) (g : f.Usable) (S : Step f.c s)
variable {u : K4} {h : K}

abbrev p := short s L.x L.y

abbrev mic : Mic f.road E := ⟨_, _, _, _, _, L.info.toSpec⟩

theorem choose (good : LGood f.c.b s E) (hu : InRange s (u 2)) :
    ∃ L : Receiver f s E, u ∈ L.p.rows := by
  obtain ⟨_, _, e⟩ := good
  obtain ⟨_, r⟩ := e _ (u 3) hu
  exact ⟨⟨_, _, _, _, r⟩, short_center ..⟩

theorem rates : Rates L.p (ζL s) (span s) := rates_short ..

abbrev On := L.m.Awake L.p

theorem rides [FlowTheory] (w : L.On) :
    L.m.RidesWell f.c.b.pocketChart L.p (ζL s) L.H (span s) E :=
  FlowTheory.rides L.info L.rates w

theorem moves (w : L.On) (r : u ∈ L.p.rows) {q} (hq : span s ≤ q) (k : Price q h) :
    Price q (L.m.child u h - u) :=
  (L.info.ride w).drift (L.rates.wide r) hq k

theorem movesH (r : u ∈ L.p.rows) (k : L.m.weight u h ≠ 0) :
    Price L.H (L.m.child u h - u) :=
  L.moves (Ping.awake r k) r L.info.le_gap (L.info.exact_price r k).price

include S

theorem r_fee : L.p.r < 0.001 * f.c.ω := by
  change 2 * span s + ζ s < _
  rw [S.span, ζ, S.fee, S.menu]
  xpay f.c.y.pos []

theorem s_fee : L.p.s < 0.001 * f.c.ω := by
  change span s + ζ s < _
  rw [S.span, ζ, S.fee, S.menu]
  xpay f.c.y.pos []

include g in
theorem rows (r : u ∈ L.p.rows) : neighborhood f u ⊆ L.p.rows :=
  fun _ hv => Stool.keep r
    (High.mono hv.2.2.1 ((L.r_fee S).le.trans (le_trans (by xpay f.c.y.pos [])
      (g.valid.radial_ge ..))))
    (High.mono hv.2.2.2 ((L.s_fee S).le.trans (le_trans (by xpay f.c.y.pos [])
      (g.valid.angular_ge ..))))

private theorem foothold {x : K} (a : 0 ≤ x → Price (f.c.ω * 0.270) x) :
    x ≤ 1e-8 * s.dial.Ldiam := by
  have p : 0 < (1e-8 : K) * s.dial.Ldiam := mul_pos (by norm_num) (ld_pos s)
  rcases le_total x 0 with h|h
  · exact h.trans p.le
  have l : Low (2 * span s) (1e-8 * s.dial.Ldiam) := by zprice [ld_price s]
  simpa only [abs_of_pos p, abs_of_nonneg h] using
    (((a h).high (by rw [S.span]; xpay f.c.y.pos [])).abs_lt l).le

theorem gap (hu : u ∈ f.c.box) (r : u ∈ L.p.rows) (k : L.m.weight u h ≠ 0) :
    u 2 < L.m.child u h 2 ∧ ExactPrice (L.H + span s) (L.m.child u h 2 - u 2) :=
  L.info.gap r k (.inl (foothold S fun _ => hu.2))

variable {F : Road.Song} (e : Early f.c s F) (hu : u ∈ f.c.box)
variable (r : u ∈ L.p.rows) (k : L.m.weight u h ≠ 0) (see : Seen f.road F (L.m.child u h))

section
open scoped DPrice
include e r k see

omit S in
theorem early_at : Fuzzy (L.m.child u h 2) (2 * f.c.emit.width) := by
  obtain ⟨_, _, t⟩ := see
  exact e (L.info.legal r k).1 t

omit S in
theorem early_depth (a : 0 ≤ L.m.child u h 2) :
    Price (f.c.ω * 0.270) (L.m.child u h 2) :=
  (L.early_at e r k see).price a (by
    have w : Price (f.c.ω * 0.272) f.c.emit.width := f.c.emit.width_exact.price
    dprice (menu := f.c.m) f.c.y.pos [w])

theorem early : Fuzzy (u 2) (2 * f.c.emit.width) :=
  (L.early_at e r k see).trans_left
    (L.info.gap r k (.inr (foothold S (L.early_depth e r k see)))).1.le

end

/-- The gap is small enough that a contribution inside the tap
can originate in early support. -/
def Reaches := f.c.ω * 0.270 ≤ L.H + span s

include e hu r k see in
theorem reaches : L.Reaches := by
  have d := L.gap S hu r k
  exact Price.le (Price.sub (by
    rcases le_total 0 (L.m.child u h 2) with t|t
    · exact L.early_depth e r k see t
    · refine hu.2.of_abs_le ?_
      rw [abs_of_nonpos t]
      exact (neg_le_neg d.1.le).trans (neg_le_abs _)) hu.2) d.2.low

theorem travels (a : L.Reaches) : 0.269 * f.c.ω < L.H := by
  apply lt_of_lt_of_le _ (sub_le_iff_le_add.mpr a)
  rw [S.span]; xpay f.c.y.pos []

/-- Elementary forward step. -/
structure Entry (f : Gateway) (u v : K4) : Prop where
  x : u 2 ≤ v 2
  gap : Price (f.c.ω * 0.270) (v 2 - u 2)
  y : v 3 ∈ disc f.c.dfee (u 3)

include hu r k in
theorem entry (a : L.Reaches) : Entry f u (L.m.child u h) :=
  ⟨(L.gap S hu r k).1.le, (L.gap S hu r k).2.price.mono a,
    ((L.movesH r k).apply 3).high (lt_trans (by xpay f.c.y.pos []) (L.travels S a))⟩

variable [ArcTheory] [ElemTheory]

include g

omit S in
include hu in
theorem Entry.box {v} (b : Entry f u v) : v ∈ f.c.box := by
  rw [g.valid.box_iff] at hu ⊢
  have wake := g.valid.wake_perturb hu.2 mem_disc_self b.y
  rw [Frame.wake_iff _ g.valid] at wake ⊢
  exact ⟨by simpa using b.gap.add hu.1, wake.trans_left (neg_le_neg b.x)⟩

omit S in
theorem Entry.width {v} (b : Entry f u v) :
    (f.road.width .regular v).radial ≤ (f.road.width .regular u).radial := by
  apply max_le_max
  · by_cases t : f.c.Transverse f.center (v 2)
    · rw [t.regular, (t.trans (.inl b.x)).regular]
    · rw [Chance.normal_tangent _ t]; exact g.valid.room.normal_ge ..
  · exact add_le_add_left (g.valid.taper_anti (Fuzzy.of_le (b.x.trans (le_max_left ..))) b.y) _

include e hu r in
theorem receives : L.mic.Receives F u :=
  fun _ k see => (L.entry S hu r k (L.reaches S e hu r k see)).box g hu

/-! ## Empty mode test -/

variable (a : L.Reaches)

abbrev Radial := L.m.Radial f.c.b.pocketChart L.p (ζL s) L.H (span s) (legL s) E

include a

omit g [ArcTheory] [ElemTheory] in
include hu r in
theorem radial [FlowTheory] : ∃ m ang, L.Radial m ang := by
  refine FlowTheory.radial L.info L.rates ?_
    (lt_trans (by rw [S.span]; xpay f.c.y.pos []) (L.travels S a))
  simpa using ((High.sub_symm r.1).mono L.rates.r₀).add
    (hu.2.high (by rw [S.span]; xpay f.c.y.pos []))

variable {m ang} (d : L.Radial m ang)
include r d
variable (hw : m.weight u h ≠ 0) {v : K4}

omit g [ArcTheory] [ElemTheory] in
include hw in
theorem radial_move (rv : v ∈ L.p.rows) :
    High (0.269 * f.c.ω) (m.child v h - v) := by
  rw [d.child rv (Ping.near r hw)]
  exact (L.moves ((d.near rv (Ping.near r hw)).awake) rv L.info.le_gap
    (L.info.price_near (ζL_pos _).le (d.near rv (Ping.near r hw))).price).high (L.travels S a)

include hu

include hw in
theorem radial_maps :
    m.child u h ∈ f.c.box ∧
      Set.MapsTo (m.child · h) (neighborhood f u) (neighborhood f (m.child u h)) := by
  have t := L.entry S hu r (d.link r hw) a
  rw [← d.child r (Ping.near r hw)] at t
  have b := t.box g hu
  refine ⟨b, fun v hv => ?_⟩
  dsimp only
  have rv := L.rows g S r hv
  have z := (L.radial_move S r a d hw rv).sub (L.radial_move S r a d hw r)
  rw [sub_sub_sub_comm] at z
  have tz := (z.mono (by xpay f.c.y.pos [])).add (g.valid.cart_disc _ _ _ hv)
  rw [sub_add_cancel] at tz
  refine ⟨tz.apply 0, tz.apply 1, ?_, ?_⟩
  · rw [mem_disc, d.x rv (Ping.near r hw), d.x r (Ping.near r hw),
      add_sub_add_right_eq_sub]
    exact High.mono hv.2.2.1 (t.width g)
  · have p := z.apply 3
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply] at p
    have bound := g.valid.angular_le f.center270 b.2
    have y := (p.mono (bound.trans (by xpay f.c.y.pos []))).add
      (High.mono hv.2.2.2 (f.c.yWidth_anti _ t.x))
    rw [sub_add_cancel] at y
    exact y

omit d

theorem empty_hol [FlowTheory] [FourierTheory] [IntegrationTheory] [GenericTheory] {n}
    (l : Lifts F) (w : f.road.Sings n F) (ok : f.road.pay.Allowed f.c.wall 0)
    (b θ z) :
    Hol (f.road.env (xfer E b F) 0 θ) ((f.road.width .regular u).slab z u) := by
  obtain ⟨_, _, D⟩ := L.radial S hu r a
  let M : Mic f.road E := ⟨_, _, _, _, _, D.spec⟩
  refine M.hol_fixed l (L.rows g S r) (fun x hx h hw => ?_)
  have bx := Road.slab_box (R := f.road) g.valid hu hx
  have rx := L.rows g S r hx.2
  have t := L.radial_maps g S bx rx a D hw
  rw [← Road.slab_eq (R := f.road) g.valid hx]
  refine M.article_hol w ok (L.rows g S rx) hw t.1 t.2 ?_ _
  simp only [leap, Road.phase_zero]
  exact .const _

end Receiver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
