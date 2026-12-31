module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Preliminary angular localization: site windows

A calculus of widths. In addition to a uniform fine scale we test at
a coarse window. This includes both an angular and an anisotropic
position constraint. In particular we swing very cheaply along a
site from the plane-wave geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay

open ZoomCalc Set Filter T.Glide
open scoped Matrix
local notation "Jac" => T.Glide.jac
variable [Zoom] [Request] [Design] [Forecast]

section
omit [Request] [Design] [Forecast]

theorem holDil (a : K) {U} : Hol (dil a) U :=
  (Hol.const (dilWeight a)).mul Hol.id

theorem liftsDil (a : K) : LiftsOn (dil a) univ :=
  (LiftsOn.const (dilWeight a)).mul LiftsOn.id

theorem difDil [ArcTheory] (a : K) (x v : X4) :
    difZ (dil a) x v = dil a v := by
  change difZ (fun u => dilWeight a * u) x v = _
  rw [(HolAt.const _).difZ_mul HolAt.id, difZ_id, difZ_const, zero_mul, zero_add]
  rfl

end

namespace Base

variable (s : Base)

def u (q : X4) : X4 := dil s.α⁻¹ (s.y q)
def tip (q : X4) : K := s.off q / s.α

theorem dil_price : Price 0 (dilWeight s.α) := by
  refine price_pi_iff.mpr (Plane.byFour ?_ ?_ ?_ Price.one)
  · exact s.α_exact.price.mono (by xpay s.wt [])
  · exact (s.α_exact.price.pow 2).mono (by norm_num; xpay s.wt [])
  · exact s.α_exact.price.mono (by xpay s.wt [])

theorem dil_diff {x y : X4} {p} (hd : Price p (y-x)) :
    Price p (dil s.α y - dil s.α x) := by
  have h := s.dil_price.mul hd
  rw [zero_add, mul_sub] at h
  exact h

theorem dil_cancel (x : X4) : dil s.α (dil s.α⁻¹ x) = x := by
  apply funext
  apply Plane.byFour <;>
    simp [dil, dilWeight, Plane.getFour, mul_inv_cancel_left₀ s.α_ne,
      mul_inv_cancel_left₀ (pow_ne_zero _ s.α_ne)]

theorem cancel_dil (x : X4) : dil s.α⁻¹ (dil s.α x) = x := by
  apply funext
  apply Plane.byFour <;>
    simp [dil, dilWeight, Plane.getFour, inv_mul_cancel_left₀ s.α_ne,
      inv_mul_cancel_left₀ (pow_ne_zero _ s.α_ne)]

theorem back_diff {x y : X4} {p} (hd : Price p (y-x)) :
    Price (p - s.fy 2) (dil s.α⁻¹ y - dil s.α⁻¹ x) := by
  have a := s.α_exact.low.inv
  have h : Price (-s.fy 2) (dilWeight s.α⁻¹) := by
    have k := a.mono (show -s.fy 2 ≤ -s.A₀ by xpay s.wt [])
    exact price_pi_iff.mpr (Plane.byFour k
      ((a.pow 2).mono (by norm_num; xpay s.wt [])) k
      (Price.one.mono (by xpay s.wt [])))
  have m := h.mul hd
  rw [mul_sub] at m
  exact m.mono (by linarith only)

theorem tip_eq (q : X4) : s.tip q = s.u q 2 / s.ξ (s.u q 3) := by
  simp only [tip, off, u, dil, dilWeight, Plane.getFour, one_mul]; ring

variable {s} {q : X4} {z : Point}

theorem Belt.u_two (hq : s.Belt q) : High (-s.B₀) (s.u q 2) :=
  (s.α_exact.low.inv.mul_high hq.y).mono (by linarith only)

theorem Band.region (hz : s.Band z) : (s.u z.1, z.2) ∈ s.region :=
  ⟨hz.belt.u_two.price.mono (by xpay s.wt []), hz.band⟩

theorem Band.probe (hz : s.Band z) : s.probe (s.u z.1, z.2) = z := by
  suffices s.move (dil s.α (s.u z.1)) = z.1 from Prod.ext this rfl
  rw [u, dil_cancel, hz.belt.merge]

theorem Band.paid (hz : s.Band z) : Price s.T.toScene.fund (s.H z - pil s.spine z) := by
  rw [← hz.probe]
  exact s.input.paid _ hz.region

theorem Band.allowed (hz : s.Band z) {f} (hf : s.t.Active s.H z f) :
    s.small () (s.m.v 241.42) (s.tip z.1) f := by
  rw [s.tip_eq]
  exact s.loft.allowed (s.input.spectrum _ hz.region _ (by rwa [hz.probe]))

theorem lifts_input [ArcTheory] (s : Base) : LiftsOn s.H s.zone := by
  have y : LiftsOn (fun z => s.y z.1) s.zone := s.highway.back_rate.lifts.comp
    LiftsOn.id.fst (fun _ (hz : s.Band _) => hz.belt.strip)
  exact (s.input.lifts.comp (((liftsDil _).comp y (mapsTo_univ ..)).pair LiftsOn.id.snd)
    (fun _ hz => Band.region hz)).congr (fun _ hz => congrArg s.H (Band.probe hz))

variable [PlaneTheory]

theorem Belt.tip_high (hq : s.Belt q) : High (-s.B₀) (s.tip q) := by
  rw [s.tip_eq]
  ezprice [hq.u_two, s.ξ_exact (s.u q 3)]

variable (s)

/-! ## Moving along a site -/

theorem site_jac_price {x : X4} {d : K} {p : ℝ} (hp : p ≤ 0)
    (hd : Price p d) (hx : Price p (x 2)) :
    Price (2*p) (Jac (s.site d) x) := by
  change Price _ (Cal.Jac (s.site d) x)
  rw [s.plane.geometry.site_jac]
  refine price_matrix_iff.mpr ?_
  have one : Price (2*p) (1:K) := Price.one.mono (by linarith only [hp])
  simp only [Plane.siteMatrix, Matrix.of_apply]
  rw [← s.plane.calculus.W_dif]
  have ξ := s.ξ_dif (x 3)
  apply Plane.byFour <;> apply Plane.byFour <;> simp only [Plane.getFour]
  all_goals first | exact .zero | exact one | skip
  · exact (hd.mul (s.W_dif _)).mono (by linarith only [hp])
  · exact hd.neg.mono (by linarith only [hp])
  · exact (hd.neg.mul ξ).mono (by linarith only [hp])
  · ezprice [s.ξ_exact (x 3), ξ, hd, hx, (s.plane.bounds.f.value (x 3)).price,
      (s.plane.bounds.k.value (x 3)).price, s.W_dif (x 3)]
  · exact (hd.mul ξ).mono (by linarith only [hp])

theorem site_diff [ArcTheory] {x y : X4} {d : K} {p r : ℝ} (hp : p ≤ 0)
    (hd : Price p d) (hx : Price p (x 2)) (hy : Price r (y-x)) (hr : s.h < r) :
    Price (2*p + r) (s.site d y - s.site d x) := by
  have un := s.plane.geometry.site_uniform d
  refine (un.hol x).price_sub_of_difZ ?_ (hy.high hr) mem_disc_self hy
  intro u hu v hv
  rw [← jac_mulVec ⟨_, un.hol u⟩]
  refine ((s.site_jac_price hp hd ?_).mulVec hv).mono (add_zero _).ge
  rw [← sub_add_cancel (u 2) (x 2)]
  exact (((High.price hu).apply 2).mono (hp.trans s.h_nonneg)).add hx

/-- Relative position with respect to the central plane site of q. -/
def view (q r : X4) := dil s.α⁻¹ (s.site (-s.off q) (s.y r))

def seat (q : X4) := s.view q q

abbrev stride := s.ny 1

section
omit [PlaneTheory]

theorem dil_seat (q : X4) : dil s.α (s.seat q) = s.hub q := s.dil_cancel _

theorem view_eq (q r : X4) : s.view q r = s.site (-s.tip q) (s.u r) := by
  rw [view, ← Plane.site_dil, mul_neg, tip, u, div_eq_inv_mul]

theorem site_view (q r : X4) : s.site (s.tip q) (s.view q r) = s.u r := by
  rw [s.view_eq, Plane.site_site, add_neg_cancel, Plane.site_zero]

end

theorem seat_two (q : X4) : s.seat q 2 = 0 := by
  change s.α⁻¹ * s.hub q 2 = _
  rw [hub_two, mul_zero]

theorem tip_sub (q r : X4) (hx : s.view q r ∈ disc s.stride (s.seat q)) :
    Price 0 (s.tip r - s.tip q) := by
  have h : Price 0 (s.view q r 2 - s.seat q 2) :=
    ((High.price hx).apply 2).mono (by xpay s.wt [])
  rw [seat_two, sub_zero, s.view_eq] at h
  rw [s.tip_eq r, div_sub' (s.ξ_exact _).ne_zero, mul_comm _ (s.tip q), sub_eq_add_neg,
    ← neg_mul]
  exact (h.div (s.ξ_exact _).low).mono (sub_zero _).ge

variable {s} [ArcTheory]

theorem Belt.view_hol (hq : s.Belt q) : Hol (s.view q) (disc s.rough q) := by
  have y := s.highway.back_rate
  have a : Hol s.y (disc s.rough q) :=
    (y.hol _ hq.strip).mono (disc_anti (by xpay s.wt []))
  refine (holDil _).comp
    (((s.plane.geometry.site_uniform _).hol (s.y q)).comp a ?_) (mapsTo_univ ..)
  exact fun _ hx =>
    (y.price_diff hq.strip (High.price hx) (by xpay s.wt [])).high (by xpay s.wt [])

theorem Belt.view_fine (hq : s.Belt q) {r t} (hr : s.Belt r) (ht : t ∈ disc s.fine r) :
    s.view q t ∈ disc s.stride (s.view q r) := by
  have d : Price 0 (-s.off q) := hq.off_small.neg.mono (by xpay s.wt [])
  have he := s.highway.back_rate.price_diff hr.strip (High.price ht) (by xpay s.wt [])
  exact (s.back_diff (s.site_diff le_rfl d
    (hr.y.price.mono (by xpay s.wt [])) he (by xpay s.wt []))).high (by xpay s.wt [])

variable (s)

/-- Window neighborhood of z. -/
structure Window (z x : Point) : Prop where
  ok : s.Band x
  close : High s.rough (x-z)
  shear : High s.rough (s.shear x - s.shear z)
  seat : s.view z.1 x.1 ∈ disc s.stride (s.seat z.1)

def win (z : Point) : Set Point := {x | s.Window z x}

variable {s}

omit [ArcTheory] [PlaneTheory] in
theorem Band.self (hz : s.Band z) : s.Window z z :=
  ⟨hz, by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero, mem_disc_self⟩

theorem Band.around_win (hz : s.Band z) {x} (hx : s.Window z x) :
    disc s.fine x ⊆ s.win z := by
  intro y hy
  have hc : y ∈ disc s.rough z :=
    disc_subset hx.close (disc_anti (by xpay s.wt []) hy)
  have hd := ((hx.ok.air.shear_fine (High.price hy)).mono
    (show s.rough ≤ s.fy 8 by xpay s.wt [])).add hx.shear
  rw [sub_add_sub_cancel] at hd
  exact ⟨hx.ok.around hy, hc, hd, disc_subset hx.seat
    (hz.belt.view_fine hx.ok.belt (High.fst hy))⟩

theorem Band.win_fine (hz : s.Band z) : disc s.fine z ⊆ s.win z :=
  hz.around_win hz.self

theorem Band.wide (hz : s.Band z) : WideZ (s.win z) :=
  ⟨s.fine, fun _ => hz.around_win⟩

omit [ArcTheory] [PlaneTheory] in
theorem win_subset (s : Base) (z : Point) : s.win z ⊆ disc s.rough z :=
  fun _ hx => Window.close hx

theorem Band.input_hol (hz : s.Band z) : Hol s.H (s.win z) := by
  have r : (s.site (s.tip z.1) (s.seat z.1), z.2) ∈ s.region := by
    rw [seat, site_view]; exact hz.region
  have v : Hol (fun x => (s.view z.1 x.1, x.2)) (s.win z) :=
    (hz.belt.view_hol.comp Hol.id.fst (fun _ hx => (Window.close hx).fst)).pair Hol.id.snd
  have h := s.input.hol _ _ _ r (by rw [seat_two]; exact .zero)
  refine (h.comp v (fun x (hx : s.Window z x) =>
    ⟨hx.seat, hx.close.snd.mono (by xpay s.wt [])⟩)).congr ?_
  exact fun x (hx : s.Window z x) => by
    dsimp only
    rw [site_view, hx.ok.probe]

/-! ### Translation -/

section
omit [PlaneTheory] [ArcTheory]

variable {r : X4}

theorem Band.shift (hz : s.Band z) (hr : r 2 = 0) :
    s.Band (z.1+r, z.2) := ⟨hz.belt.shift hr, hz.band⟩

theorem Belt.y_shift (hq : s.Belt q) (hr : r 2 = 0) (hs : r 3 = 0) :
    s.y (q+r) = s.y q + s.spine.unmove s.p r := by
  let d := s.spine.unmove s.p r
  have h₂ : d 2 = 0 := hr
  have h₃ : Turn (d 3) := by change Turn (r 3); rw [hs]; exact zero_turn
  have h : s.y q + d ∈ J.sleeve s.h := by
    change High _ (s.y q 2 + d 2)
    rw [h₂, add_zero]
    exact hq.sleeve
  have e : s.move (s.y q + d) = q+r :=
    (s.highway.shift_eq hq.sleeve h₂ h₃).trans
      (congrArg₂ (· + ·) hq.merge (s.highway.moving_unmove _))
  rw [← e]
  exact s.highway.back_into h

theorem Belt.off_shift (hq : s.Belt q) (hr : r 2 = 0) (hs : r 3 = 0) :
    s.off (q+r) = s.off q := by
  rw [off, hq.y_shift hr hs]
  change (s.y q 2 + r 2) / s.ξ (s.y q 3 + r 3) = _
  rw [hr, hs, add_zero, add_zero]; rfl

theorem Belt.tip_shift (hq : s.Belt q) (hr : r 2 = 0) (hs : r 3 = 0) :
    s.tip (q+r) = s.tip q := by rw [tip, hq.off_shift hr hs]; rfl

private theorem view_shift (s : Base) (q : X4) (hr : r 2 = 0) (hs : r 3 = 0) (hq : s.Belt q) :
    ∃ t, ∀ x, s.Belt x → s.view (q+r) (x+r) = s.view q x + t := by
  let d := s.spine.unmove s.p r
  have h₂ : d 2 = 0 := hr
  have h₃ : d 3 = 0 := hs
  refine ⟨dil s.α⁻¹ ![d 0, d 1 + s.off q * d 0, 0, 0], fun x hx => ?_⟩
  have y : s.y (x+r) = s.y x + d := hx.y_shift hr hs
  rw [view, y, hq.off_shift hr hs, view]
  apply funext
  simp only [dil, Plane.site, Pi.add_apply, h₂, h₃, add_zero]
  apply Plane.byFour <;> simp only [Plane.getFour] <;> ring

theorem Window.shift (hz : s.Band z) {x} (hx : s.Window z x) (hr : r 2 = 0) (hs : r 3 = 0) :
    s.Window (z.1+r, z.2) (x.1+r, x.2) where
  ok := hx.ok.shift hr
  close := by rw [Prod.mk_sub_mk, add_sub_add_right_eq_sub]; exact hx.close
  shear := by
    have ht : Turn (r 3) := by rw [hs]; exact zero_turn
    rw [hz.air.shear_shift hr ht, hx.ok.air.shear_shift hr ht]
    exact hx.shear
  seat := by
    obtain ⟨_, e⟩ := s.view_shift _ hr hs hz.belt
    change High _ (s.view _ _ - s.view _ _)
    rw [e _ hx.ok.belt, e _ hz.belt, add_sub_add_right_eq_sub]; exact hx.seat

end

/-! ### Swing -/

variable (s)
def liftSite (q x : X4) := s.site (s.off q) (dil s.α x)
def swing (q : X4) := s.move ∘ s.liftSite q
variable {s} {x : X4}

section
omit [ArcTheory] [PlaneTheory]

theorem lift_seat (s : Base) (q : X4) : s.liftSite q (s.seat q) = s.y q := by
  rw [liftSite, dil_seat, hub, Plane.site_site, add_neg_cancel, Plane.site_zero]

theorem Belt.swing_seat (hq : s.Belt q) : s.swing q (s.seat q) = q := by
  rw [swing, Function.comp_apply, lift_seat, hq.merge]

end

section
omit [ArcTheory]

theorem Belt.lift_mem (hq : s.Belt q) (hx : x ∈ disc s.stride (s.seat q)) :
    s.liftSite q x ∈ J.sleeve (s.A₀-s.B₀) := by
  change High _ (s.α * x 2 + s.off q * s.ξ (1 * x 3))
  rw [one_mul, off]
  have d : High s.stride (x 2 - s.seat q 2) := High.apply hx 2
  rw [seat_two, sub_zero] at d
  ezprice [s.wt, s.α_exact, d, hq.y, s.ξ_exact (s.y q 3), s.ξ_exact (x 3)]

theorem Belt.swing_belt (hq : s.Belt q) (hx : x ∈ disc s.stride (s.seat q)) :
    s.Belt (s.swing q x) :=
  s.way.into (hq.lift_mem hx)

theorem Belt.swing_view (hq : s.Belt q) (hx : x ∈ disc s.stride (s.seat q)) :
    s.view q (s.swing q x) = x := by
  have h : s.y (s.swing q x) = s.liftSite q x := s.way.back_into (hq.lift_mem hx)
  rw [view, h, liftSite, Plane.site_site, neg_add_cancel, Plane.site_zero, cancel_dil]

theorem lift_hol (s : Base) (q : X4) : Hol (s.liftSite q) (disc s.stride (s.seat q)) :=
  ((s.plane.geometry.site_uniform _).hol (dil s.α (s.seat q))).comp
    (holDil _) (fun _ hx => (s.dil_diff (High.price hx)).high (by xpay s.wt []))

end

theorem Belt.lift_diff (hq : s.Belt q) (hx : x ∈ disc s.stride (s.seat q)) :
    Price s.stride (s.liftSite q x - s.y q) := by
  rw [← lift_seat]
  have k := s.dil_diff (High.price hx)
  exact (s.site_diff le_rfl (hq.off_small.mono (by xpay s.wt []))
    (by rw [dil_seat, hub_two]; exact .zero) k (by xpay s.wt [])).mono (by simp)

theorem Belt.swing_hol (hq : s.Belt q) :
    Hol (s.swing q) (disc s.stride (s.seat q)) :=
  (s.highway.rate.hol _ hq.sleeve).comp (s.lift_hol q)
    (fun _ hx => (hq.lift_diff hx).high (by xpay s.wt []))

theorem Belt.swing_diff (hq : s.Belt q) (hx : x ∈ disc s.stride (s.seat q)) :
    Price (s.ny 0.99) (s.swing q x - q) := by
  have d : Price _ (s.swing q x - s.move (s.y q)) :=
    s.highway.rate.price_diff hq.sleeve (hq.lift_diff hx) (by xpay s.wt [])
  rw [hq.merge] at d
  exact d.mono (by xpay s.wt [])

theorem lift_dif (s : Base) (q v : X4) : difZ (s.liftSite q) (s.seat q) v =
    s.basis q *ᵥ dil s.α v := by
  have h : HolAt (s.site (s.off q)) (dil s.α (s.seat q)) :=
    ⟨_, (s.plane.geometry.site_uniform _).hol _⟩
  have k : HolAt (dil s.α) (s.seat q) := ⟨0, holDil _⟩
  refine (h.difZ_comp k v).trans ?_
  rw [difDil, ← jac_mulVec h, dil_seat]
  have e : Jac (s.site (s.off q)) (s.hub q) = s.basis q :=
    s.plane.geometry.site_jac _ _
  rw [e]

theorem Belt.swing_dif (hq : s.Belt q) (v : X4) : difZ (s.swing q) (s.seat q) v =
    s.JacM q *ᵥ (s.basis q *ᵥ dil s.α v) := by
  have h : HolAt s.move (s.liftSite q (s.seat q)) := by
    rw [lift_seat]; exact s.highway.rate.atZ hq.sleeve
  refine (h.difZ_comp ⟨_, s.lift_hol q⟩ v).trans ?_
  rw [lift_dif, ← jac_mulVec h, lift_seat]
  rfl

end Base

/-! ## Transfer from the incoming course portal

In particular, the prescribed position-box is small enough in relative
position, even on sites far out.
-/

namespace Base

variable (s : Base)
abbrev den := s.ny (s.v 230.32 + 12)
abbrev tinyBox := s.ny (s.v 230.36)
def Deep (x : Tour.Coord) : Prop := Price (-s.den) (x.1 2, x.2)
def pin (x : Tour.Coord) := s.move (dil s.α x.1)
def pinK (x : Tour.Coord) : KV 3 := Fin.cons 0 x.2

def swirl (x : Tour.Coord) : Point :=
  (s.pin x, gl s.spine (s.pin x) + s.α • pinK x)

variable {s} {x y : Tour.Coord}

theorem Deep.dil (hx : s.Deep x) : dil s.α x.1 ∈ sleeve (s.A₀-s.B₀) :=
  (s.α_exact.price.mul (Price.fst hx)).high (by xpay s.wt [])

theorem Deep.sleeve (hx : s.Deep x) : J.dil s.α x.1 ∈ J.sleeve s.h :=
  High.mono hx.dil (by xpay s.wt [])

theorem Deep.belt (hx : s.Deep x) : s.Belt (s.pin x) := s.way.into hx.dil

theorem Deep.unpin (hx : s.Deep x) : s.u (s.pin x) = x.1 := by
  have h : s.y (s.pin x) = J.dil s.α x.1 := s.way.back_into hx.dil
  rw [u, h, cancel_dil]

theorem Deep.axial (hx : s.Deep x) : (s.swirl x).2 0 = 1 := by
  change gl s.spine (s.pin x) 0 + _ = _
  rw [hx.belt.heading.axial, Pi.smul_apply, show pinK x 0 = 0 from rfl, smul_zero, add_zero]

theorem Deep.slit (hx : s.Deep x) : (s.swirl x).2 ≠ 0 := by
  intro h; exact zero_ne_one ((congrFun h 0).symm.trans hx.axial)

theorem Deep.optical (hx : s.Deep x) : s.T.Optical (s.swirl x) :=
  s.heading_geo.optical hx.belt.near hx.slit

theorem Deep.k_price (hx : s.Deep x) : Price (-s.den) (pinK x) := by
  refine price_pi_iff.mpr (fun i => ?_)
  cases i using Fin.cases with
  | zero => exact Price.zero
  | succ j =>
    rw [pinK, Fin.cons_succ]
    exact (Price.snd hx).apply j

theorem Deep.price (hx : s.Deep x) : Price (-s.gas) (s.swirl x).2 :=
  (s.gl_rate.price hx.belt.fog).add ((s.α_exact.price.smul hx.k_price).mono (by xpay s.wt []))

theorem Deep.shear (hx : s.Deep x) (m : K) :
    s.shear (Plate.zoom m (s.swirl x)) = m • pinK x := by
  rw [Base.shear]
  dsimp only [Plate.zoom]
  rw [Pi.smul_apply, hx.axial, smul_eq_mul, mul_one]
  dsimp only [swirl]
  rw [smul_add, add_sub_cancel_left, smul_comm m, inv_smul_smul₀ s.α_ne]

theorem Deep.normalizes (hx : s.Deep x) :
    ∃ m : K, 0 < m ∧ s.Band (Plate.zoom m (s.swirl x)) ∧ Price 0 m ∧ Low s.gas m := by
  obtain ⟨m, hm, k⟩ := Plate.exists_zoom_mem_band hx.slit
  have h : ExactPrice 0 (m • (s.swirl x).2) := k
  have a := h.price.apply 0
  rw [Pi.smul_apply, hx.axial, smul_eq_mul, mul_one] at a
  exact ⟨m, hm, ⟨hx.belt, h⟩, a, by zprice [h, hx.price]⟩

theorem window_small (hy : y ∈ s.T.window x) : Price s.tinyBox (y-x) := by
  have pos : s.tinyBox ≤ s.den + s.tinyBox := by xpay s.wt []
  have a := hy.1
  exact (price_pi_iff.mpr (Plane.byFour
    (a 0).price (a 1).price ((a 2).price.mono pos)
    ((a 3).price.mono (show _ ≤ s.T.fare 3 by xpay s.wt [])))).pair
      ((High.price hy.2).mono pos)

theorem Deep.within (hx : s.Deep x) (hy : y ∈ s.T.window x) : s.Deep y := by
  have d := (window_small hy).mono (show -s.den ≤ s.tinyBox by xpay s.wt [])
  rw [Deep, ← sub_add_cancel (y.1 2, y.2) (x.1 2, x.2)]
  exact ((d.fst.apply 2).pair d.snd).add hx

theorem window_k (hy : y ∈ s.T.window x) : Price s.tinyBox (pinK y - pinK x) := by
  refine price_pi_iff.mpr (fun i => ?_)
  rw [Pi.sub_apply, pinK, pinK]
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero, Fin.cons_zero, sub_self]; exact .zero
  | succ j =>
    rw [Fin.cons_succ, Fin.cons_succ]
    exact (window_small hy).snd.apply j

omit [Request] [Design] [Forecast] in
theorem liftsK : LiftsOn pinK univ := by
  refine LiftsOn.pi fun i => ?_
  fin_cases i
  · exact LiftsOn.const 0
  · exact LiftsOn.id.snd.apply 0
  · exact LiftsOn.id.snd.apply 1

omit [Request] [Design] [Forecast] in
theorem holK {U} : Hol pinK U := by
  refine hol_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact Hol.const 0
  · exact Hol.id.snd.apply 0
  · exact Hol.id.snd.apply 1

variable [ArcTheory]

theorem lifts_swirl (s : Base) : LiftsOn s.swirl s.T.deep := by
  have h : LiftsOn s.pin s.T.deep :=
    s.highway.rate.lifts.comp ((liftsDil _).comp LiftsOn.id.fst (mapsTo_univ ..))
      (fun _ hx => Deep.sleeve hx)
  exact h.pair ((s.gl_rate.lifts.comp h (fun _ hx => (Deep.belt hx).fog)).add
    ((LiftsOn.const _).smul (liftsK.mono (subset_univ _))))

theorem Deep.pin_diff (hx : s.Deep x) (hy : y ∈ s.T.window x) :
    Price s.stride (s.pin y - s.pin x) :=
  (s.highway.rate.price_diff hx.sleeve (s.dil_diff (window_small hy).fst)
    (by xpay s.wt [])).mono (by xpay s.wt [])

theorem Deep.swirl_hol (hx : s.Deep x) : Hol s.swirl (s.T.window x) := by
  have h : Hol s.pin (s.T.window x) :=
    (s.highway.rate.hol _ hx.sleeve).comp ((holDil _).comp Hol.id.fst (mapsTo_univ ..))
      (fun _ hy => (s.dil_diff (window_small hy).fst).high (by xpay s.wt []))
  exact h.pair (((s.gl_rate.hol _ hx.belt.fog).comp h
    (fun _ hy => (hx.pin_diff hy).high (by xpay s.wt []))).add ((Hol.const _).smul holK))

theorem Deep.swirl_diff (hx : s.Deep x) (hy : y ∈ s.T.window x) {m : K} (hm : Price 0 m) :
    High s.rough (Plate.zoom m (s.swirl y) - Plate.zoom m (s.swirl x)) := by
  dsimp only [Plate.zoom, swirl]
  rw [Prod.mk_sub_mk, ← smul_sub, add_sub_add_comm, ← smul_sub]
  have pin := hx.pin_diff hy
  have g := s.gl_rate.price_diff hx.belt.fog pin (by xpay s.wt [])
  exact (pin.high (by xpay s.wt [])).pair
    ((hm.smul (g.add ((s.α_exact.price.smul (window_k hy)).mono
      (by xpay s.wt [])))).high (by xpay s.wt []))

theorem Deep.swirl_window [PlaneTheory] (hx : s.Deep x)
    {m : K} (hm : Price 0 m) (h : s.Band (Plate.zoom m (s.swirl x)))
    (hy : y ∈ s.T.window x) :
    s.Window (Plate.zoom m (s.swirl x)) (Plate.zoom m (s.swirl y)) := by
  have k := hx.within hy
  have d := hx.swirl_diff hy hm
  refine ⟨⟨k.belt, Plate.disc_subset_band h.band (by xpay s.wt []) d⟩, d, ?_, ?_⟩
  · rw [hx.shear, k.shear, ← smul_sub]
    exact (hm.smul (window_k hy)).high (by xpay s.wt [])
  · change High _ (s.view (s.pin x) (s.pin y) - s.view (s.pin x) (s.pin x))
    rw [s.view_eq, s.view_eq, hx.unpin, k.unpin]
    exact (s.site_diff (by xpay s.wt []) hx.belt.tip_high.price.neg
      ((Price.fst hx).mono (by xpay s.wt [])) (window_small hy).fst
      (by xpay s.wt [])).high (by xpay s.wt [])

end Base

/-!
# Preliminary angular localization: sharp transport

Single-point estimate of the directional derivative. Test along a
trial trajectory built from constant-speed motion in the centered
site chart and linearly varying momentum shear. This stays in
the window. The velocity is the carrier velocity corrected by a
fast axial motion; Sky's angular estimate makes the price sharp.
-/

namespace Base

variable (s : Base)

/-- Translation step in axial Penrose units. -/
def strideU := s.α^2 * s.ulen

def pole : X4 := Pi.single 1 s.strideU
def axisDir : Point := (s.pole, 0)

def pullDir (z : Point) : Point :=
  s.tick z.1 • Plate.charVec (pil s.spine) z - s.jet z • s.axisDir

def sail (z : Point) := s.w₀ z - s.jet z • s.pole
def push (z : Point) := s.ρ' z • force s.spine z.1 (wind s.spine z)

def keel (z : Point) : KV 3 :=
  s.α⁻¹ • (s.push z - z.2 0 • difZ (gl s.spine) z.1 (s.sail z))

variable {s} {z : Point}

theorem Band.dir (hz : s.Band z) : s.pullDir z = (s.sail z, s.push z) := by
  rw [pullDir, ← hz.air.w₀_tick, w₀, Pi.smul_apply, smul_eq_mul, mul_smul, hz.optical.char]
  refine Prod.ext rfl ?_
  change s.push z - s.jet z • (0 : KV 3) = _
  rw [smul_zero, sub_zero]

theorem Belt.dif_gl_pole {q : X4} (hq : s.Belt q) : difZ (gl s.spine) q s.pole = 0 := by
  apply HasDifZ.difZ
  intro p; refine ⟨0, fun t _ _ => ?_⟩
  have d (i : Fin 4) (hi : i ≠ 1) : (t • s.pole) i = 0 := by simp [pole, hi]
  have h : Turn ((t • s.pole) 3) := by rw [d _ (by decide)]; exact zero_turn
  rw [hq.heading.periodic _ (d _ (by decide)) h, sub_self, smul_zero, sub_self]
  exact .zero

variable [ArcTheory]

theorem Band.sail_eq (hz : s.Band z) :
    s.JacM z.1 *ᵥ (s.vsky z - (s.jet z * s.α^2) • E 1) = s.sail z := by
  rw [Matrix.mulVec_sub, hz.J_sky, Matrix.mulVec_smul, hz.belt.JU, mul_smul, sail]
  have h : s.α^2 • (Pi.single 1 s.ulen : X4) = s.pole := by
    ext i; simp only [Pi.smul_apply, pole, Pi.single_apply]; split
    · rfl
    · exact smul_zero _
  rw [h]

theorem Band.keel_zero (hz : s.Band z) : s.keel z 0 = 0 := by
  have c : (fun q => gl s.spine q 0) =ᶠ[nhdsZ z.1] (fun _ => 1) :=
    ⟨_, fun _ hx => (hz.belt.around hx).heading.axial⟩
  rw [keel, push, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    hz.belt.heading.force_zero,
    ← (s.gl_rate.atZ hz.air.fog).difZ_apply, difZ_congr c, difZ_const,
    smul_zero, smul_zero, sub_self, smul_zero]

theorem Band.keel_eq (hz : s.Band z) :
    s.keel z = s.α⁻¹ • s.ρ' z •
     ((force s.spine z.1 (wind s.spine z) -
        force s.spine z.1 (z.2 0 • wind s.spine (z.1, gl s.spine z.1))) -
      z.2 0 • difZ (gl s.spine) z.1 (s.slip z)) := by
  have smul (m : K) (v : X4) :
      force s.spine z.1 (m • v) = m • m • force s.spine z.1 v := by
    funext i
    simp only [force, pair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  let g := s.gl_rate.atZ hz.air.fog
  rw [smul, slip, g.difZ_dir_sub, g.difZ_dir_smul, hz.belt.heading.geo,
    smul_sub (z.2 0), sub_sub_sub_cancel_right, smul_sub, smul_comm (s.ρ' z) (z.2 0),
    keel, sail, w₀, g.difZ_dir_sub, g.difZ_dir_smul, g.difZ_dir_smul,
    hz.belt.dif_gl_pole, smul_zero, sub_zero]
  rfl

private theorem Belt.force_diff {q v w : X4} {r} (hq : s.Belt q)
    (v₁ : Price (-s.gas) v) (w₁ : Price (-s.gas) w) (d : Price r (v-w)) :
    Price (r-2*s.gas) (force s.spine q v - force s.spine q w) := by
  refine price_pi_iff.mpr (fun i => ?_)
  rw [Pi.sub_apply, force, force, ← sub_div]
  have g := s.g_rate.price_difZ hq.fog (price_single i.succ Price.one)
  have e (a : KMat 4 4) :
      pair a v v - pair a w w = pair a (v-w) v + pair a w (v-w) := by
    simp only [pair, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, sub_add_sub_cancel]
  rw [e]
  have t : Low 0 (2:K) := by zprice []
  exact ((((price_pair g d v₁).mono
      (show (-s.gas + (0-2*s.h+r)) ≤ _ by linarith only)).add
    (price_pair g w₁ d)).div t).mono (by eprice [s.wt])

theorem Band.keel_price (hz : s.Band z) {r} (he : Price (s.A₀+r) (s.gapVec z)) :
    Price (r - s.ny 0.01) (s.keel z) := by
  rw [hz.keel_eq]
  have d := hz.slip_price he
  have m := hz.band.price.apply 0
  have w := m.smul (hz.air.fog.optical.wind_price hz.belt.heading.price)
  have f := hz.belt.force_diff (s.wind_rate.price hz.air) (w.mono (by xpay s.wt [])) d
  exact (s.α_exact.low.inv.smul ((s.ρ'_rate.price hz.air).smul
    (f.sub ((m.smul (s.gl_rate.price_difZ hz.air.fog d)).mono
      (zero_add _).ge)))).mono (by eprice [s.wt])

/-! ## Trial trajectory -/

variable (s)

structure Trial (z : Point) (r : ℝ) (v : X4) : Prop where
  price : Price r v
  sail : difZ (s.swing z.1) (s.seat z.1) v = s.sail z
  keel : Price (r-s.ny 0.01) (s.keel z)

def lineQ (z : Point) (v : X4) (t : K) := s.swing z.1 (s.seat z.1 + t • v)

def lineK (z : Point) (t : K) := s.shear z + t • s.keel z

def loopInput (z : Point) (v : X4) (t : K) : Knot := (s.lineQ z v t, z.2 0, s.lineK z t)

def loop (z : Point) (v : X4) (t : K) := s.lay (s.loopInput z v t)

variable {s} {v : X4} {r : ℝ} {t : K}

section
omit [ArcTheory]

theorem Band.start_q (hz : s.Band z) (v) : s.lineQ z v 0 = z.1 := by
  rw [lineQ, zero_smul, add_zero, hz.belt.swing_seat]

theorem Band.start (hz : s.Band z) (v) : s.loop z v 0 = z := by
  rw [loop, loopInput, hz.start_q, lineK, zero_smul, add_zero]
  exact s.lay_knot z

theorem Trial.step (h : s.Trial z r v) (ht : t ∈ disc (s.stride - r) 0) :
    s.seat z.1 + t • v ∈ disc s.stride (s.seat z.1) := by
  rw [mem_disc, sub_zero] at ht
  rw [mem_disc, add_sub_cancel_left]
  exact (ht.smul_price h.price).mono (sub_add_cancel _ _).ge

theorem Trial.next (h : s.Trial z r v) (ht : t ∈ disc (s.stride - r) 0) :
    Price (s.ny 0.99) (s.lineK z t - s.shear z) := by
  rw [mem_disc, sub_zero] at ht
  rw [lineK, add_sub_cancel_left]
  exact (ht.price.smul h.keel).mono (by eprice [s.wt])

end

variable [PlaneTheory]

theorem Trial.advance (h : s.Trial z r v) (hz : s.Band z) (ht : t ∈ disc (s.stride - r) 0) :
    Price (s.ny 0.99) (s.loopInput z v t - s.knot z) := by
  rw [loopInput, knot, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self]
  exact (hz.belt.swing_diff (h.step ht)).pair (Price.zero.pair (h.next ht))

theorem Trial.window (h : s.Trial z r v) (hz : s.Band z) (ht : t ∈ disc (s.stride - r) 0) :
    s.Window z (s.loop z v t) := by
  have a := h.step ht
  have b : s.Belt (s.lineQ z v t) := hz.belt.swing_belt a
  have k : s.lineK z t 0 = 0 := by
    rw [lineK, Pi.add_apply, Pi.smul_apply, hz.air.shear_zero, hz.keel_zero, smul_zero, add_zero]
  have d : High s.rough (s.loop z v t - z) :=
    (hz.air.lay_lip (h.advance hz ht) (by xpay s.wt [])).high (by xpay s.wt [])
  refine ⟨⟨b, Plate.disc_subset_band hz.band (by xpay s.wt []) d⟩, d, ?_, ?_⟩
  · rw [loop, shear_lay (x := s.loopInput z v t) b.fog k]
    exact (h.next ht).high (by xpay s.wt [])
  · have e : s.view z.1 (s.loop z v t).1 = _ := hz.belt.swing_view a
    rw [e]
    exact a

theorem Trial.hol (h : s.Trial z r v) (hz : s.Band z) :
    Hol (s.loop z v) (disc (s.stride - r) 0) :=
  hz.air.lay_hol.comp (f := s.loopInput z v)
    ((hz.belt.swing_hol.comp ((Hol.const _).add (Hol.id.smul (Hol.const v)))
      (fun _ => h.step)).pair ((Hol.const _).pair
        ((Hol.const _).add (Hol.id.smul (Hol.const _)))))
    (fun _ ht => (h.advance hz ht).high (by xpay s.wt []))

omit [ArcTheory] [PlaneTheory] [Request] [Design] [Forecast] in
theorem hasLine {n : ℕ} (x v : KV n) : HasDifZ (fun t : K => x + t • v) 0 1 v := by
  intro p; refine ⟨0, fun t _ ht => ?_⟩
  dsimp only
  rw [zero_add, smul_eq_mul, mul_one, zero_smul, add_zero, add_sub_cancel_left,
    inv_smul_smul₀ ht, sub_self]
  exact .zero

theorem Trial.vel (h : s.Trial z r v) (hz : s.Band z) :
    HasDifZ (s.loop z v) 0 1 (s.pullDir z) := by
  have f : HolAt (s.swing z.1) (s.seat z.1 + (0:K) • v) := by
    rw [zero_smul, add_zero]; exact ⟨_, hz.belt.swing_hol⟩
  have q : HasDifZ (s.lineQ z v) 0 1 (s.sail z) := by
    have d := (hasLine _ v).comp f
    rw [zero_smul, add_zero, h.sail] at d
    exact d
  have g : HolAt (gl s.spine) (s.lineQ z v 0) := by
    rw [hz.start_q]; exact s.gl_rate.atZ hz.air.fog
  have p := ((q.comp g).const_smul (z.2 0)).add
    ((show HasDifZ (s.lineK z) 0 1 (s.keel z) from hasLine _ _).const_smul s.α)
  rw [hz.start_q, Base.keel, smul_inv_smul₀ s.α_ne, add_sub_cancel] at p
  rw [hz.dir]
  exact q.pair p

theorem Band.trial (hz : s.Band z) {b p : ℝ} (nn : 0 ≤ b) (small : b ≤ s.ny 4)
    (hp : p ≤ -2*b) (hj : Price p (s.jet z)) :
    ∃ v, s.Trial z (p+b) v := by
  obtain ⟨he, v, hv, e⟩ := hz.match_speed nn small hp hj
  exact ⟨v, hv, by rw [hz.belt.swing_dif, e, hz.sail_eq], hz.keel_price he⟩

/-- After removing axial transport, differentiation loses a single stride
plus the price of the tested velocity (p+b). There is **no further charge**,
allowing arbitrarily small positive angular exponent. -/
theorem Band.sharp (hz : s.Band z) {b p q : ℝ} (nn : 0 ≤ b) (small : b ≤ s.ny 4)
    (hp : p ≤ -2*b) (hj : Price p (s.jet z))
    {f : Graph} (hf : Hol f (s.win z)) (bound : ∀ x, s.Window z x → Price q (f x)) :
    Price (q+p+b-s.stride)
      (s.tick z.1 * Plate.drift (pil s.spine) f z - s.jet z * difZ f z s.axisDir) := by
  obtain ⟨v, h⟩ := hz.trial nn small hp hj
  have k := hf.comp (h.hol hz) (fun _ => h.window hz)
  have m := k.price_difZ_disc (fun _ ht => bound _ (h.window hz ht)) mem_disc_self Price.one
  have a : HolAt f z := ⟨s.fine, hf.mono hz.win_fine⟩
  have d : HolAt f (s.loop z v 0) := by rw [hz.start]; exact a
  rw [((h.vel hz).comp d).difZ, hz.start, pullDir, a.difZ_dir_sub,
    a.difZ_dir_smul, a.difZ_dir_smul] at m
  exact m.mono (by linarith only)

end Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer
