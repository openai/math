module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerMovement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Preliminary angular localization: setup and place

One junction. The preliminary Picard solve will take place entirely on a
priced, clopen belt and momentum band. Here we record geometric data of
the undilated moving chart on the belt, slightly wider margins for
the pilot, and a sharp jet-difference estimate.

The normalization: take the speed at the tick rate `tick` of the local
glider in moving units of velocity. Then in belt coordinates there
is a very fast axial motion `jet` (defined by a metric pairing);
the rest of the motion will be shown to cost, roughly, the square root
of that speed. The separation makes sense without any further conditioning
of the pilot background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped DPrice XPay

open ZoomCalc Set Filter T.Glide
open scoped Matrix
local notation "Jac" => T.Glide.jac
variable [Zoom] [Request] [Design] [Forecast]

/-- Fixed preliminary localization problem. -/
structure Base extends Junction where
  setup : toJunction.Setup
  bookOK : book.Valid toStage
  ready : toJunction.tour.Ready
  geo : toJunction.tour.Geometry
  δ : ℝ
  small : toJunction.tour.Gate
  gate : toJunction.tour.Gate
  loft : toJunction.Loft δ small gate
  t : Tempo
  H : Graph
  input : toJunction.Input t H

namespace Base

variable (s : Base)

-- Syntactic route to s.tour keeping the same weight/menu.

abbrev T : Tour :=
  ⟨⟨s.toParams, s.spine, s.ann, s.ann.x s.p⟩, true, .of Unit, fun _ => s.p⟩

abbrev h := s.T.geo
abbrev A₀ := s.fy ((1 - s.β) / 2)
abbrev B₀ := s.ny (s.v 230.35)
abbrev C₀ := s.ny (s.v 230.31 + 1)
abbrev fine := s.fy 10
abbrev rough := s.ny 0.72
abbrev wt := s.weight_pos

theorem heading_geo : s.T.Geometry := s.geo

theorem α_exact : ExactPrice s.A₀ s.α := ExactPrice.mon _

theorem α_ne : s.α ≠ 0 := s.α_exact.ne_zero

theorem h_nonneg : 0 ≤ s.h := by xpay s.wt []

theorem quiet : s.spine.Quiet s.p := s.ready.quiet ()

theorem reg : s.spine.Regular s.h := s.ready.scene.regular
theorem flown : s.spine.Flown s.h := s.ready.scene.flown

theorem highway : s.spine.Glideway s.p s.h :=
  ⟨s.reg, s.flown, s.reg.quiet_near s.quiet⟩

theorem plane_eq : s.toPlane = s.spine.plane s.p :=
  congrArg Frame.toPlane s.setup.frame_eq
theorem plane : s.toPlane.Valid s.h := s.plane_eq.symm ▸ s.flown.planes s.quiet

/-! ## Location -/

def Belt (q : X4) : Prop := High (s.A₀ - s.B₀) (q 2 - s.p)

def Core (q : X4) : Prop := High (s.A₀ - s.C₀) (q 2 - s.p)

structure Band (z : Point) : Prop where
  belt : s.Belt z.1
  band : ExactPrice 0 z.2

def zone : Set Point := {z | s.Band z}

variable {s} {q r : X4} {z : Point}

theorem Core.belt (hq : s.Core q) : s.Belt q := High.mono hq (by xpay s.wt [])

theorem Belt.shift (hq : s.Belt q) (h : r 2 = 0) : s.Belt (q + r) := by
  unfold Belt; rw [Pi.add_apply, h, add_zero]; exact hq

theorem Core.shift (hq : s.Core q) (h : r 2 = 0) : s.Core (q + r) := by
  unfold Core; rw [Pi.add_apply, h, add_zero]; exact hq

theorem Belt.strip (hq : s.Belt q) : q ∈ Spine.strip s.p s.h :=
  High.mono hq (by xpay s.wt [])

theorem Belt.near (hq : s.Belt q) : s.T.Near q :=
  ⟨(), High.mono hq (by xpay s.wt [])⟩

theorem Belt.heading (hq : s.Belt q) : s.T.Heading q := s.heading_geo.heading hq.near

theorem Band.optical (hz : s.Band z) : s.T.Optical z :=
  s.heading_geo.optical hz.belt.near hz.band.ne_zero

theorem Belt.around (hq : s.Belt q) (hr : r ∈ disc s.fine q) : s.Belt r := by
  have e : High (s.A₀ - s.B₀) (r 2 - q 2) := (High.apply hr 2).mono (by xpay s.wt [])
  simpa only [Belt, sub_add_sub_cancel] using e.add hq

theorem Core.around (hq : s.Core q) (hr : r ∈ disc s.fine q) : s.Core r := by
  have e : High (s.A₀ - s.C₀) (r 2 - q 2) := (High.apply hr 2).mono (by xpay s.wt [])
  simpa only [Core, sub_add_sub_cancel] using e.add hq

theorem Band.around (hz : s.Band z) {x} (hx : x ∈ disc s.fine z) : s.Band x := by
  refine ⟨hz.belt.around (High.fst hx), ?_⟩
  have d : High s.fine (x.2 - z.2) := High.snd hx
  dprice s.wt [hz.band, d]

theorem core_of_hard (he : s.scene.On z) (hz : z.2 ≠ 0)
    (hard : Hard s.H z) : s.Core z.1 := by
  unfold Core
  rw [← div_mul_cancel₀ (z.1 2 - s.p) s.α_ne]
  exact ((s.input.support z he hz hard).mul s.α_exact.price).high (by xpay s.wt [])

theorem Belt.center (hq : s.Belt q) :
    |s.ann.x (q 2) - s.scene.center| ≤ 0.001 * s.scene.center := by
  have e : High (s.fy s.w) (s.ann.x (q 2) - s.scene.center) := by
    change High _ (s.ann.x (q 2) - s.ann.x s.p)
    unfold Ann.x
    rw [← mul_sub, sub_sub_sub_cancel_right]
    have g : Price (-s.h) s.ann.a := s.ready.scene.scale.val
    exact (g.mul (High.price hq)).high (by xpay s.wt [])
  apply le_of_lt
  rw [← abs_of_pos (mul_pos (show (0:K) < 0.001 by norm_num) s.setup.scene.center_pos)]
  apply e.abs_lt
  rw [show (0.001:K) = (1000:K)⁻¹ by norm_num]
  dprice s.wt [s.setup.center]

theorem Band.on (hz : s.Band z) : s.scene.On z :=
  hz.belt.center.trans (mul_le_mul_of_nonneg_right (by norm_num) s.setup.scene.center_pos.le)

/-! ## Unmoved charts -/

variable (s)

def y : X4 → X4 := s.spine.unmoveChart s.p
def move : X4 → X4 := s.spine.moveChart s.p

theorem way : s.spine.Glideway s.p (s.A₀ - s.B₀) :=
  s.highway.mono (by xpay s.wt [])

variable {s}

theorem Belt.y (hq : s.Belt q) : High (s.A₀ - s.B₀) (s.y q 2) := s.way.back hq
theorem Belt.sleeve (hq : s.Belt q) : s.y q ∈ sleeve s.h := s.highway.back hq.strip

theorem Belt.merge (hq : s.Belt q) : s.move (s.y q) = q := s.highway.into_back hq.strip

/-! ## Air: wider pilot band -/

end Base

omit [Request] [Design] [Forecast] in
theorem price_pair {a b c : ℝ} {g : KMat 4 4} {x y : X4}
    (hg : Price a g) (hx : Price b x) (hy : Price c y) :
    Price (b + (a+c)) (pair g x y) := by
  unfold pair dotProduct
  exact .sum (fun i _ => (hx.apply i).mul ((hg.mulVec hy).apply i))

omit [Request] [Design] [Forecast] in
theorem price_single {n : ℕ} (i : Fin n) {p : ℝ} {k : K} (hk : Price p k) :
    Price p (Pi.single i k : KV n) := by
  refine price_pi_iff.mpr fun j => ?_
  rw [Pi.single_apply]
  split
  · exact hk
  · exact .zero

namespace Base

variable (s : Base)

/-- Comfortable fixed geometric cost. Many multiples of this are
still much smaller than the n-unit. -/
abbrev gas := s.T.cost3

def Fog (q : X4) : Prop := High s.gas (q 2 - s.p)

structure Air (z : Point) : Prop where
  fog : s.Fog z.1
  band : ExactPrice 0 z.2

def foggy : Set X4 := {q | s.Fog q}
def airy : Set Point := {z | s.Air z}

abbrev ulen := s.spine.cu s.p
abbrev tick (q : X4) := s.spine.vel q 0

def σ (q : X4) := s.ulen * ((s.spine.g q *ᵥ s.spine.vel q) 1)

/-- Positive scaling to glider tick speed. -/
def ρ' (z : Point) := s.tick z.1 * (wind s.spine z 0)⁻¹

def w₀ (z : Point) := s.ρ' z • wind s.spine z

def beam (z : Point) :=
  (s.σ z.1)⁻¹ * pair (s.spine.g z.1) (s.w₀ z) (s.spine.vel z.1)

/-- Speed in U after separating out the slow transverse motion.
Crucially this costs the square of the angle. -/
def jet (z : Point) := s.beam z / s.α^2

theorem gas_nonneg : 0 ≤ s.gas := by xpay s.wt []

theorem ulen_ne : s.ulen ≠ 0 := s.highway.flight.cu_ne
theorem ulen_price : Price (-s.h) s.ulen := s.highway.flight.cu_price
theorem ulen_low : Low s.h s.ulen := by
  have : Price (-s.h) s.ulen⁻¹ := s.highway.flight.cu_inv_price
  dprice s.wt [this, s.ulen_ne]

variable {s} {q r : X4} {z : Point}

theorem Fog.near (hq : s.Fog q) : s.T.Near q :=
  ⟨(), High.mono hq (by xpay s.wt [])⟩
theorem Fog.heading (hq : s.Fog q) : s.T.Heading q := s.heading_geo.heading hq.near
theorem Air.optical (hz : s.Air z) : s.T.Optical z :=
  s.heading_geo.optical hz.fog.near hz.band.ne_zero

theorem Belt.fog (hq : s.Belt q) : s.Fog q := High.mono hq (by xpay s.wt [])
theorem Band.air (hz : s.Band z) : s.Air z := ⟨hz.belt.fog, hz.band⟩

theorem Fog.shift (hq : s.Fog q) (h : r 2 = 0) : s.Fog (q+r) := by
  unfold Fog; rw [Pi.add_apply, h, add_zero]; exact hq

theorem Fog.around (hq : s.Fog q) (hr : r ∈ disc s.gas q) : s.Fog r := by
  have e : High s.gas (r 2 - q 2) := High.apply hr 2
  simpa only [Fog, sub_add_sub_cancel] using e.add hq

theorem Air.around (hz : s.Air z) {x} (hx : x ∈ disc s.gas z) : s.Air x := by
  refine ⟨hz.fog.around (High.fst hx), ?_⟩
  have d : High s.gas (x.2 - z.2) := High.snd hx
  dprice s.wt [hz.band, d]

theorem Fog.tick (hq : s.Fog q) : Pos s.h (s.tick q) :=
  s.reg.vel_t hq.heading.band

theorem Air.wind_low (hz : s.Air z) : Low s.gas (wind s.spine z 0) :=
  (hz.optical.wind_low hz.band.low).mono (by xpay s.wt [])

theorem Air.low (hz : s.Air z) : Low s.T.cost2 z.2 :=
  hz.band.low.mono (by xpay s.wt [])

theorem Air.ρ'_pos (hz : s.Air z) : 0 < s.ρ' z :=
  mul_pos hz.fog.tick.pos (inv_pos_of_pos hz.optical.pos)

theorem Air.w₀_tick (hz : s.Air z) : s.w₀ z 0 = s.tick z.1 := by
  change s.tick z.1 * (wind s.spine z 0)⁻¹ * wind s.spine z 0 = _
  rw [mul_assoc, inv_mul_cancel₀ hz.optical.pos.ne', mul_one]

variable (s)

theorem gl_rate : Rate s.gas s.foggy (gl s.spine) where
  lifts := s.heading_geo.lifts_gl.mono (fun _ h => Fog.near h)
  hol _ h := (Fog.heading h).hol.mono (disc_anti (by xpay s.wt []))
  val _ h _ hy := (Fog.around h hy).heading.price.mono (by xpay s.wt [])

theorem g_rate : Rate s.h s.foggy s.spine.g :=
  s.reg.g_reg.restrict (fun _ h => (Fog.heading h).band)

theorem pil_rate : Rate s.gas s.airy (pil s.spine) where
  lifts := s.heading_geo.lifts_pil.mono
    (fun _ (h : s.Air _) => ⟨h.fog.near, h.band.ne_zero⟩)
  hol _ h := (Air.optical h).hol (Air.low h)
  val _ h _ hy :=
    let k := Air.around h hy
    (k.optical.price k.band.price).mono (by xpay s.wt [])

theorem wind_rate : Rate s.gas s.airy (wind s.spine) where
  lifts := s.heading_geo.lifts_wind.mono
    (fun _ (h : s.Air _) => ⟨h.fog.near, h.band.ne_zero⟩)
  hol _ h := (Air.optical h).wind_hol (Air.low h)
  val _ h _ hy :=
    let k := Air.around h hy
    (k.optical.wind_price k.band.price).mono (by xpay s.wt [])

variable [ArcTheory]

theorem vel_rate : Rate s.h s.foggy s.spine.vel :=
  let id : ShiftRate 0 s.foggy (fun x => x) := .id le_rfl
  (s.reg.k_reg.comp_shift ((id.apply 2).pair (id.apply 3))
    (fun _ h => (Fog.heading h).band) le_rfl s.h_nonneg).mono (zero_add _).le

theorem tick_rate : Rate s.h s.foggy s.tick := s.vel_rate.apply 0

theorem flux_rate : Rate (s.h + s.h) s.foggy (fun q => s.spine.g q *ᵥ s.spine.vel q) :=
  s.g_rate.mulVec s.vel_rate s.h_nonneg s.h_nonneg

theorem σ_rate : Rate (3*s.h) s.foggy s.σ :=
  ((Rate.const s.ulen_price).mul (s.flux_rate.apply 1) s.h_nonneg (by xpay s.wt [])).mono
    (by xpay s.wt [])

variable {s}

omit [ArcTheory] in
theorem Fog.σ_one (hq : s.Fog q) (he : q 2 = s.p) : s.σ q = 1 := by
  have d : s.spine.dirU s.p = Pi.single 1 s.ulen := by
    ext i; fin_cases i <;> rfl
  have m := (s.reg.momenta hq.heading.band).2
  rw [Jacobian.pair_swap hq.heading.symm, he, d, pair, single_dotProduct] at m
  exact m

theorem σ_diff {a : ℝ} (ha : Price a (q 2 - s.p)) (hw : 3*s.h < a) :
    Price (a - 2*(3*s.h)) (s.σ q - 1) := by
  let q' := q - Pi.single 2 (q 2 - s.p)
  have he : q' 2 = s.p := by simp [q']
  have hk : s.Fog q' := by unfold Fog; rw [he, sub_self]; exact .zero
  rw [← hk.σ_one he]
  have e : Price a (q - q') := by
    dsimp only [q']; rw [sub_sub_cancel]; exact price_single 2 ha
  exact s.σ_rate.price_diff hk e hw

theorem Fog.σ_high (hq : s.Fog q) : High 0 (s.σ q - 1) :=
  (σ_diff (High.price hq) (by xpay s.wt [])).high (by xpay s.wt [])

theorem Fog.σ_exact (hq : s.Fog q) : ExactPrice 0 (s.σ q) := by
  ezprice [hq.σ_high]

theorem Fog.σ_pos (hq : s.Fog q) : 0 < s.σ q := by
  have h := hq.σ_high.abs_lt (show Low 0 (1:K) by ezprice [])
  simpa only [abs_one, lt_sub_iff_add_lt, neg_add_cancel] using (abs_lt.mp h).1

variable (s)

theorem tick_rate' : Rate s.h s.airy (fun z => s.tick z.1) :=
  (s.tick_rate.comp_shift (ShiftRate.id le_rfl).fst
    (fun _ (h : s.Air _) => h.fog) le_rfl s.h_nonneg).mono (zero_add _).le

theorem ρ'_rate : Rate (4*s.gas) s.airy s.ρ' :=
  (s.tick_rate'.mul ((s.wind_rate.apply 0).inv (fun _ h => Air.wind_low h)
    s.gas_nonneg s.gas_nonneg) s.h_nonneg (by xpay s.wt [])).mono (by xpay s.wt [])

theorem w₀_rate : Rate (5*s.gas) s.airy s.w₀ :=
  (s.ρ'_rate.smul s.wind_rate (by xpay s.wt []) s.gas_nonneg).mono (by xpay s.wt [])

theorem beam_rate : Rate (10*s.gas) s.airy s.beam := by
  have m : MapsTo Prod.fst s.airy s.foggy := fun _ (h : s.Air _) => h.fog
  have f := s.flux_rate.comp_shift (ShiftRate.id le_rfl).fst m le_rfl (by xpay s.wt [])
  have t := s.σ_rate.inv (fun _ h => (Fog.σ_exact h).low) (by xpay s.wt []) le_rfl
  refine ((t.comp_shift (ShiftRate.id le_rfl).fst m le_rfl ?_).mul
    (s.w₀_rate.dotProduct f ?_ ?_) ?_ ?_).mono ?_
  all_goals xpay s.wt []

variable {s}

section
omit [ArcTheory]

theorem Air.ρ'_low (hz : s.Air z) : Low (2*s.gas) (s.ρ' z) := by
  unfold ρ'
  dprice s.wt [hz.fog.tick.priceLow, (s.wind_rate.price hz).apply 0, hz.wind_low]

theorem Fog.optical (hq : s.Fog q) : s.T.Optical (q, gl s.spine q) := by
  refine s.heading_geo.optical hq.near (fun h => ?_)
  have : (0:K) = 1 := (congrFun h 0).symm.trans hq.heading.axial
  exact zero_ne_one this

theorem Fog.cu_pos (hq : s.Fog q) : 0 < s.spine.cu (q 2) := by
  have h := hq.optical.pos
  rw [hq.heading.wind_eq] at h
  exact pos_of_mul_pos_left h hq.tick.pos.le

theorem ulen_pos (s : Base) : 0 < s.ulen := by
  have k : s.Fog (fun _ => s.p) := by unfold Fog; rw [sub_self]; exact .zero
  exact k.cu_pos

theorem Fog.σ_mul_cu (hq : s.Fog q) : s.σ q * s.spine.cu (q 2) = s.ulen := by
  have mul := hq.optical.mul
  rw [hq.heading.wind_eq, Matrix.mulVec_smul] at mul
  have e : s.spine.cu (q 2) * (s.spine.g q *ᵥ s.spine.vel q) 1 = 1 :=
    (congrFun mul 1).trans hq.heading.axial
  rw [σ, mul_assoc, mul_comm _ (s.spine.cu _), e, mul_one]

theorem Fog.w₀ (hq : s.Fog q) {m : K} (hm : 0 < m) :
    s.w₀ (q, m • gl s.spine q) = s.spine.vel q := by
  have e := hq.optical.wind_conic m hm
  rw [hq.heading.wind_eq, smul_smul] at e
  set a := m * s.spine.cu (q 2)
  have : wind s.spine (q, m • gl s.spine q) = a • s.spine.vel q := e
  rw [Base.w₀, ρ', this, smul_smul]
  change (s.tick q * (a * s.tick q)⁻¹ * a) • _ = _
  rw [mul_inv_rev, ← mul_assoc _ _ a⁻¹, mul_inv_cancel₀ hq.tick.pos.ne', one_mul,
    inv_mul_cancel₀ (mul_ne_zero hm.ne' hq.cu_pos.ne'), one_smul]

theorem Air.null (hz : s.Air z) : pair (s.spine.g z.1) (s.w₀ z) (s.w₀ z) = 0 := by
  rw [pair, w₀, Matrix.mulVec_smul, hz.optical.mul, smul_dotProduct, dotProduct_smul,
    dotProduct_comm, hz.optical.null, smul_zero, smul_zero]

theorem Air.quadratic (hz : s.Air z) :
    s.beam z = -(s.σ z.1)⁻¹ / 2 *
      pair (s.spine.g z.1) (s.w₀ z - s.spine.vel z.1) (s.w₀ z - s.spine.vel z.1) := by
  rw [beam]
  have h := Jacobian.pair_swap hz.fog.heading.symm (s.spine.vel z.1) (s.w₀ z)
  have e := s.reg.null hz.fog.heading.band
  have n := hz.null
  unfold pair at *
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, n, e, h]
  ring

/-! ## Symmetries -/

omit [Request] [Design] [Forecast] in
theorem zero_turn : Turn (0 : K) := by unfold Turn; rw [zero_div]; exact IntK.zero

theorem Fog.shift_gv (hq : s.Fog q) (hr : r 2 = 0) (hs : Turn (r 3)) :
    s.spine.g (q+r) = s.spine.g q ∧ s.spine.vel (q+r) = s.spine.vel q := by
  let d : X4 := ![0, 0, 0, r 3]
  have hd : Deck d := ⟨rfl, zero_turn, rfl, hs⟩
  have e : q+r = slide (r 0) (r 1) (q+d) := by
    ext i; fin_cases i <;> simp [slide, d, hr] <;> rfl
  have v (x : X4) : s.spine.vel (slide (r 0) (r 1) x) = s.spine.vel x := by
    simp [Spine.vel, slide]
  rw [e, s.reg.g_slide (hq.shift hd.2.2.1).heading.band,
    v, s.reg.g_deck hq.heading.band hd, s.reg.vel_deck hq.heading.band hd]
  exact ⟨rfl, rfl⟩

theorem Fog.tick_shift (hq : s.Fog q) (hr : r 2 = 0) (hs : Turn (r 3)) :
    s.tick (q+r) = s.tick q :=
  congrFun (hq.shift_gv hr hs).2 _

theorem Air.jet_shift (hz : s.Air z) (hr : r 2 = 0) (hs : Turn (r 3)) :
    s.jet (z.1+r, z.2) = s.jet z := by
  obtain ⟨g, v⟩ := hz.fog.shift_gv hr hs
  have e : wind s.spine (z.1+r, z.2) = wind s.spine z := by
    dsimp only [wind, down]
    rw [hz.optical.periodic r hr hs, g]
  dsimp only [jet, beam, w₀, ρ', σ, tick]
  rw [e, g, v]

theorem Air.jet_scale (hz : s.Air z) {m : K} (hm : 0 < m) :
    s.jet (z.1, m • z.2) = s.jet z := by
  have e := hz.optical.wind_conic m hm
  dsimp only [jet, beam, w₀, ρ']
  rw [e, Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev, mul_assoc,
    mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]

end

theorem Air.jet_hol (hz : s.Air z) : Hol s.jet (disc (10*s.gas) z) := by
  unfold jet; simp_rw [div_eq_mul_inv]; exact (s.beam_rate.hol _ hz).mul (.const _)

theorem jet_lifts (s : Base) : LiftsOn s.jet s.airy := by
  unfold jet; simp_rw [div_eq_mul_inv]; exact s.beam_rate.lifts.mul (.const _)

/-! ## Transverse momenta and stability

Measure distance in momenta from the glider with matching axial
momentum, in Penrose units. We don't merely divide a crude error
in `jet` by α²: we have the quadratic identity and analytic
width in the new variables. This is what permits analytic
angular masks *without shrinking the later transport test*.
-/

variable (s)

abbrev Knot := X4 × K × KV 3

def shear (z : Point) : KV 3 := s.α⁻¹ • (z.2 - z.2 0 • gl s.spine z.1)

def knot (z : Point) : Knot := (z.1, z.2 0, s.shear z)

def lay (x : Knot) : Point := (x.1, x.2.1 • gl s.spine x.1 + s.α • x.2.2)

variable {s}

section
omit [ArcTheory]

theorem lay_knot (s : Base) (z : Point) : s.lay (s.knot z) = z := by
  dsimp only [lay, knot, shear]
  rw [smul_smul, mul_inv_cancel₀ s.α_ne, one_smul, add_sub_cancel]

theorem Air.shear_zero (hz : s.Air z) : s.shear z 0 = 0 := by
  rw [shear, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, hz.fog.heading.axial,
    smul_eq_mul (z.2 0), mul_one, sub_self, smul_zero]

theorem shear_lay {x : Knot} (h : s.Fog x.1) (h₀ : x.2.2 0 = 0) :
    s.shear (s.lay x) = x.2.2 := by
  dsimp only [shear, lay]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h.heading.axial, h₀,
    smul_zero, add_zero, smul_eq_mul, mul_one, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ s.α_ne, one_smul]

theorem Air.lay_hol (hz : s.Air z) : Hol s.lay (disc s.gas (s.knot z)) := by
  refine Hol.id.fst.pair ((Hol.id.snd.fst.smul ?_).add ((Hol.const _).smul Hol.id.snd.snd))
  exact (s.gl_rate.hol _ hz.fog).comp Hol.id.fst (fun _ hx => High.fst hx)

theorem Air.shear_shift (hz : s.Air z) (hr : r 2 = 0) (hs : Turn (r 3)) :
    s.shear (z.1+r, z.2) = s.shear z := by
  dsimp only [shear]
  rw [hz.fog.heading.periodic r hr hs]

end

theorem Air.mk_sub (hz : s.Air z) {q : X4} {m : K} {p : ℝ}
    (hq : Price p (q - z.1)) (hm : Price p (m - z.2 0)) (hp : s.gas < p) :
    Price (p - 2*s.gas) (m • gl s.spine q - z.2 0 • gl s.spine z.1) := by
  rw [← sub_add_sub_cancel _ (z.2 0 • gl s.spine q), ← sub_smul, ← smul_sub]
  exact ((hm.smul (s.gl_rate.val _ hz.fog _ (hq.high hp))).mono
      (by linarith only [s.gas_nonneg])).add
    (((hz.band.price.apply 0).smul (s.gl_rate.price_diff hz.fog hq hp)).mono (zero_add _).ge)

theorem Air.lay_lip (hz : s.Air z) {x} {p} (hx : Price p (x - s.knot z)) (hp : s.gas < p) :
    Price (p - 2*s.gas) (s.lay x - z) := by
  let e := s.lay_knot z
  have h : Price (p - 2*s.gas) (s.lay x - s.lay (s.knot z)) := by
    dsimp only [lay]
    rw [Prod.mk_sub_mk, add_sub_add_comm, ← smul_sub]
    exact (hx.fst.mono (by linarith only [s.gas_nonneg])).pair
      ((hz.mk_sub hx.fst hx.snd.fst hp).add
        ((s.α_exact.price.smul hx.snd.snd).mono
          (by linarith only [show -(2*s.gas) ≤ s.A₀ by xpay s.wt []])))
  rwa [e] at h

theorem Air.shear_fine (hz : s.Air z) {x} (hx : Price s.fine (x-z)) :
    High (s.fy 8) (s.shear x - s.shear z) := by
  rw [shear, shear, ← smul_sub, sub_sub_sub_comm]
  have hm : Price (s.fine - 2*s.gas) (x.2 0 • gl s.spine x.1 - z.2 0 • gl s.spine z.1) :=
    hz.mk_sub hx.fst (hx.snd.apply 0) (by xpay s.wt [])
  exact (s.α_exact.low.inv.smul ((hx.snd.mono (by xpay s.wt [])).sub hm)).high (by xpay s.wt [])

variable (s)

/-- Abstract transverse radius, used for the near jet estimate. -/
structure Aim (z : Point) (r : ℝ) : Prop where
  pos : 0 < z.2 0
  low : Low (s.ny 0.005) (z.2 0)
  nonneg : 0 ≤ r
  le : r ≤ s.A₀ - s.ny 0.15
  shear : Price (-r - s.ny 0.005) (s.shear z)

abbrev tiny := s.ny 0.02

variable {s} {u : Point} {R : ℝ}

theorem Air.jet_disc (hz : s.Air z) :
    Hol (s.jet ∘ s.lay) (disc s.tiny (s.knot z)) :=
  hz.jet_hol.comp (hz.lay_hol.mono (disc_anti (by xpay s.wt []))) fun _ hx =>
    (hz.lay_lip (High.price hx) (by xpay s.wt [])).high (by xpay s.wt [])

theorem Air.jet_disc_price (hz : s.Air z) (hr : s.Aim z R)
    {x} (hx : x ∈ disc s.tiny (s.knot z)) :
    Price (-2*R - s.ny 0.1) (s.jet (s.lay x)) := by
  have k : s.Air (s.lay x) :=
    hz.around ((hz.lay_lip (High.price hx) (by xpay s.wt [])).high (by xpay s.wt []))
  have pos : 0 < x.2.1 := by
    have d : High (s.ny 0.005) (x.2.1-z.2 0) :=
      ((High.snd hx).fst).mono (by xpay s.wt [])
    have a := d.abs_lt hr.low
    rw [abs_of_pos hr.pos] at a
    simpa only [lt_sub_iff_add_lt, neg_add_cancel] using (abs_lt.mp a).1
  have dx : Price (-R - s.ny 0.005) x.2.2 := by
    rw [← sub_add_cancel x.2.2 (s.shear z)]
    exact ((High.snd hx).snd.price.mono
      (by xpay s.wt [And.intro hr.nonneg hr.le])).add hr.shear
  have d : Price (s.A₀ + (-R - s.ny 0.005))
      ((x.1, x.2.1 • gl s.spine x.1) - s.lay x) := by
    rw [lay, Prod.mk_sub_mk, sub_self, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact Price.zero.pair (s.α_exact.price.smul dx).neg
  have h := (s.w₀_rate.price_diff k d
    (by xpay s.wt [And.intro hr.nonneg hr.le])).sub_symm
  have f : s.Fog x.1 := k.fog
  rw [f.w₀ pos] at h
  have m := k.fog.σ_exact.low.inv.neg
  rw [jet, k.quadratic]
  have two : Low 0 (2:K) := by dprice []
  exact (((m.div two).mul (price_pair (s.g_rate.price k.fog) h h)).div
    (s.α_exact.low.pow 2)).mono (by eprice [s.wt])

/-- In the near case: the jet (typically of valuation `-2*R`) changes
little, at the scale of interest. -/
theorem Air.jet_diff (hz : s.Air z) (hr : s.Aim z R)
    (hd : Price s.rough (u-z)) (hk : Price s.rough (s.shear u - s.shear z)) :
    High (-2*R) (s.jet u - s.jet z) := by
  have h : Price s.rough (s.knot u - s.knot z) :=
    hd.fst.pair ((hd.snd.apply 0).pair hk)
  have d := hz.jet_disc.price_sub_disc (fun _ => hz.jet_disc_price hr)
    (h.high (by xpay s.wt [])) mem_disc_self h
  simp only [Function.comp_apply, lay_knot] at d
  exact d.high (by eprice [s.wt])

/-- In the far case: analogous, used when `R ≥ A₀ - s.ny 0.15`. -/
theorem Air.jet_diff_crude (hz : s.Air z) (hd : Price s.rough (u-z)) :
    High (-2*(s.A₀ - s.ny 0.15)) (s.jet u - s.jet z) := by
  rw [jet, jet, ← sub_div]
  exact ((s.beam_rate.price_diff hz hd (by xpay s.wt [])).div
    (s.α_exact.low.pow 2)).high (by xpay s.wt [])

end Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer
