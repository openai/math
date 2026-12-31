module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Angle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Base

/-!
# Comparing scanner and glider directions

Geometry on a narrow pitch sleeve, for the averager of ADS emission.

Guide to `Yard`.

* `zone` (spine chart), `turf` (Cartesian), `site` (pocket chart):
  preimages of one thin pitch sleeve near depth zero, thick enough
  compared to both station and fan lengths.
* `kc` glider Cartesian velocity; `paint` spacetime momentum;
  `pale` spatial. Functions of spine coordinates, repeated
  upstairs in pocket coordinates as needed (`ghost`).
  We compute its normalization as future characteristic and
  exact scanner advection, from the glider geodesic equation.
* `roll`, `setDown`: inverse spatial momentum conversions between
  Cartesian and annular ray conventions. Up to a positive cheap
  factor `notch`, `roll` takes `pale` to `Ray.gl`. Thus
  sufficiently tiny angular mismatch against `pale` implies
  quantitative support against `Ray.gl`, with positive longitude
  component. Conversely probes looking in a cone of width `r`
  around `Ray.gl` still have almost that angular price against
  `pale`. Importantly, the *variation* price takes an extra gain
  proportional to probe width (`sway_high`), by analytic estimates.
* Also treat shifts and deck transformations.
* Change to pocket units. Active probes live upstairs in the pocket
  chart with *Cartesian* momentum. Here we get `Advects`. And we
  express the apex pairing on scanner drift by our quadratic Lorentz
  gap, giving the glider divisor and yielding the cheapened error
  estimate for an actual almost-glider phase gradient (`project_price`).

All in the K calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide
open scoped Matrix

variable [Zoom]

/-- Cheap sleeve; covers all depths of interest. -/
structure Yard (b : Ann K) (w : ℝ) : Prop extends regular : b.Regular w where
  base {X} : b.level X = 0 → Healthy (b.gCart X)

namespace Yard

variable (b : Ann K) (w : ℝ)
def zone := Spine.strip b.pdag (10*w)
def turf := b.cinch b.pdag (10*w)

def kc (q : Posn) := T.Glide.jac b.chart q *ᵥ b.vel q
def paint (q : Posn) := b.gCart (b.chart q) *ᵥ kc b q
def pale (q : Posn) := ksp (paint b q)
def axis (q : Posn) := b.vel q 0

variable {b w} (y : Yard b w) {q X : Posn}
include y

theorem collar : b.Collar b.pdag (10*w) w :=
  ⟨y.toRegular, by linarith only [y.width],
    y.pdag.trans (by linarith only [y.quiet.pos])⟩

theorem band : zone b w ⊆ b.band := y.collar.band
theorem tube : turf b w ⊆ b.tube := y.collar.tube
theorem turf_mem (hq : q ∈ zone b w) : b.chart q ∈ turf b w := y.collar.chart_mem hq

omit y in
theorem disc_zone (hq : q ∈ zone b w) : disc (10*w) q ⊆ zone b w := Spine.disc_strip hq
theorem disc_turf (hx : X ∈ turf b w) : disc (11*w) X ⊆ turf b w := by
  rw [show 11*w = 10*w+w by ring]
  exact y.collar.disc_cinch hx

omit y in
theorem wide_zone : WideZ (zone b w) := ⟨_,fun _ h => disc_zone h⟩
theorem wide_turf : WideZ (turf b w) := ⟨_,fun _ h => y.disc_turf h⟩

theorem chart_rate : ShiftRate w (zone b w) b.chart :=
  y.chart_reg.restrict y.band

theorem vel_rate : Rate w (zone b w) b.vel :=
  y.k_reg.comp_of_disc (f := fun q : Posn => (q 2,q 3))
    (Adapted.id.apply 2 |>.pair (Adapted.id.apply 3)) (fun _ h => y.band h)
    (fun _ _ _ h => high_prod_iff.mpr ⟨High.apply h 2,High.apply h 3⟩) le_rfl

variable [ArcTheory]

theorem healthy [Silo.Warden.LowTheory] (hx : X ∈ turf b w) : Healthy (b.gCart X) := by
  obtain ⟨q,hq,rfl⟩ := y.collar.onto hx
  let r := q - (q 2 - b.pdag) • (Pi.single 2 1 : Posn)
  have r₂ : r 2 = b.pdag := by simp [r]
  have d : High (10*w) (q-r) := by simpa [r] using High.smul_price hq (Well.price_single 2)
  have hr := disc_zone hq d.sub_symm
  have p := y.cart_reg.high_diff (y.tube (y.turf_mem hr))
    (y.chart_high_sub (y.band hq) (y.band hr) d) (by linarith only [y.width])
  have h := y.base (X := b.chart r) (by rw [Ann.level,y.pitch_chart (y.band hr),r₂,Ann.x,sub_self,mul_zero])
  exact h.transfer (y.cart_symm (y.tube hx)) (p.mono (by linarith only [y.width]))

theorem world [Silo.Warden.LowTheory] {t} (hx : X ∈ turf b w) (ht : 11*w ≤ t) :
    Well b.gCart X t :=
  have h : w ≤ t := by linarith only [ht,y.width]
  ⟨y.width.trans h, (y.cart_reg.hol X (y.tube hx)).mono (disc_anti h),
    (y.cart_inv_reg.hol X (y.tube hx)).mono (disc_anti h),
    fun hz => y.healthy (y.disc_turf hx (disc_anti ht hz))⟩

theorem chart_metric : Rate (w+w) (zone b w) (b.gCart ∘ b.chart) :=
  y.cart_reg.comp_shift y.chart_rate (fun _ h => y.tube (y.turf_mem h)) y.width y.width

theorem chart_inv : Rate (w+w) (zone b w) (fun q => (b.gCart (b.chart q))⁻¹) :=
  y.cart_inv_reg.comp_shift y.chart_rate (fun _ h => y.tube (y.turf_mem h)) y.width y.width

section
variable [TransferTheory] [FilterTheory]

theorem kc_rate : Rate (w+w) (zone b w) (kc b) :=
  (y.chart_rate.jac wide_zone).mulVec y.vel_rate y.width y.width

theorem paint_rate : Rate (4*w) (zone b w) (paint b) :=
  (y.chart_metric.mulVec y.kc_rate (add_nonneg y.width y.width)
    (add_nonneg y.width y.width)).mono (by linarith only)

theorem pale_rate : Rate (4*w) (zone b w) (pale b) :=
  Rate.pi fun i => y.paint_rate.apply i.succ

end

local notation "Jc" => T.Glide.jac b.chart q
variable (hq : q ∈ zone b w)
include hq

open T.Glide.Jacobian Filter

omit [ArcTheory] in
theorem axis_pos : T.Glide.Pos w (axis b q) := y.vel_t (y.band hq)

omit y [ArcTheory] in
theorem zone_eventually : ∀ᶠ r in nhdsZ q, r ∈ zone b w :=
  eventually_nhdsZ_iff.mpr ⟨_,fun _ h => disc_zone hq (h.high (lt_add_one _))⟩

theorem chart_time (v) : (Jc *ᵥ v) 0 = v 0 := by
  have h := y.chart_rate.atZ hq
  rw [jac_mulVec h v]
  exact (((h.hasDifZ v).apply 0).congr
    ((zone_eventually hq).mono fun _ hr => y.time (y.band hr))).uniq (HasDifZ.id.apply 0)

theorem kc_time : kc b q 0 = axis b q := y.chart_time hq _

omit [ArcTheory] in
theorem kc_null : pair (b.gCart (b.chart q)) (kc b q) (kc b q) = 0 := by
  have a := y.null (y.band hq)
  rw [Spine.g,pair_scale,T.Glide.pull,pair_conj] at a
  exact (mul_eq_zero.mp a).resolve_left (inv_ne_zero (pow_ne_zero _ y.len.pos.ne'))

theorem kc_dif : HasDifZ (kc b) q (b.vel q)
    (-connection b.gCart (b.chart q) (kc b q)) := by
  have f := y.chart_rate.atZ hq
  have g := y.cart_reg.atZ (y.tube (y.turf_mem hq))
  have j := y.chart_det (y.band hq)
  have d := (y.cart_det (y.tube (y.turf_mem hq))).ne
  have k : (T.Glide.pull b.gCart b.chart q).det ≠ 0 := by
    rw [T.Glide.pull,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero j d) j
  have gm : b.g = fun r => (b.len^2)⁻¹ • T.Glide.pull b.gCart b.chart r := rfl
  have eq : difZ (T.Glide.jac b.chart) q (b.vel q) *ᵥ b.vel q +
      Jc *ᵥ difZ b.vel q (b.vel q) =
      -connection b.gCart (b.chart q) (kc b q) := by
    rw [difZ_jac f,eq_neg_of_add_eq_zero_left (y.geo (y.band hq)), Matrix.mulVec_neg,gm,
      connection_scale (pull_holAt g f) k (inv_ne_zero (pow_ne_zero _ y.len.pos.ne')),
      jac_mulVec f, connection_pull g f (y.cart_symm (y.tube (y.turf_mem hq))) d j,
      kc,jac_mulVec f]
    abel
  rw [←eq]
  exact ((jac_holAt f).hasDifZ _).bilinear ((y.vel_rate.atZ hq).hasDifZ _)
    (Matrix.mulVecBilin K K)

theorem pale_dif : HasDifZ (pale b) q (b.vel q)
    (force b.gCart (b.chart q) (kc b q)) := by
  have f := y.chart_rate.atZ hq
  have g := y.cart_reg.atZ (y.tube (y.turf_mem hq))
  have d := (y.cart_det (y.tube (y.turf_mem hq))).ne
  have a : HasDifZ (paint b) q (b.vel q) (difZ b.gCart (b.chart q) (kc b q) *ᵥ kc b q +
      b.gCart (b.chart q) *ᵥ (-connection b.gCart (b.chart q) (kc b q))) := by
    have c : HasDifZ b.chart q (b.vel q) (kc b q) := by
      rw [kc,jac_mulVec f]; exact f.hasDifZ _
    exact (c.comp g).bilinear (y.kc_dif hq) (Matrix.mulVecBilin K K)
  rw [Matrix.mulVec_neg,connection, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ d.isUnit, Matrix.one_mulVec, ←sub_eq_add_neg, sub_sub_cancel] at a
  exact hasDifZ_pi_iff.mpr fun i => a.apply i.succ

variable [low : Silo.Warden.LowTheory]
local notation "Gq" => b.gCart (b.chart q)
local notation "Pq" => pale b q

theorem normalize : Pq ≠ 0 ∧ Shell.ν Gq Pq = paint b q ∧ Shell.raised Gq Pq = kc b q :=
  Shell.ray_normalize (y.healthy (y.turf_mem hq)) (y.kc_null hq)
    ((y.kc_time hq).symm ▸ (y.axis_pos hq).pos)

theorem speed : Shell.speed Gq Pq = axis b q := by
  rw [Shell.speed,(y.normalize hq).2.2,y.kc_time hq]

theorem pale_cost {s} (h : ExactPrice s Pq) : -w ≤ s ∧ s ≤ w := by
  have a := Shell.exact_speed (y.healthy (y.turf_mem hq)) h
  rw [y.speed hq] at a
  zprice [a,(y.axis_pos hq).val,(y.axis_pos hq).priceLow]

theorem pale_low : Low w Pq := by
  obtain ⟨_,h⟩ := exists_exact (y.normalize hq).1
  exact h.low.mono (y.pale_cost hq h).2

theorem pale_price : Price (-w) Pq := by
  obtain ⟨_,h⟩ := exists_exact (y.normalize hq).1
  exact h.price.mono (y.pale_cost hq h).1

theorem pale_exact [TransferTheory] [FilterTheory] {s} (h : ExactPrice s Pq)
    {r} (hr : r ∈ disc (10*w) q) : ExactPrice s (pale b r) :=
  J.Eye.exact_disc h ((y.pale_rate.high_diff hq hr (by linarith only [y.width])).mono
    (by linarith only [y.width,(y.pale_cost hq h).2]))

theorem char : Plate.charVec (pilot b.gCart) (b.chart q, Pq) =
    ((axis b q)⁻¹ • kc b q, (axis b q)⁻¹ • difZ (pale b) q (b.vel q)) := by
  rw [(y.world (y.turf_mem hq) le_rfl).charVec (y.normalize hq).1,
    Shell.vel,y.speed hq,(y.normalize hq).2.2,(y.pale_dif hq).difZ]

omit hq [Silo.Warden.LowTheory]

/-! ## Annulus ray coordinates -/

theorem inv_jac [TransferTheory] [FilterTheory] :
    Rate (10*w) (zone b w) (fun q => (T.Glide.jac b.chart q)⁻¹) := by
  have W := y.width
  have len : Price (-(2*w)) (b.len^2)⁻¹ := by zprice [y.len.priceLow]
  have f := (y.g_inv_reg.restrict y.band).matMul (y.chart_rate.jac wide_zone).transpose W W
  have g := f.matMul y.chart_metric (by positivity) (by positivity)
  refine (((Rate.const len).smul g (by positivity) (by positivity)).mono ?_).congr ?_
  · linarith only [W]
  intro _ h r hr
  have hb := y.band (disc_zone h hr)
  have d := y.chart_det hb
  have e : (b.g r).det ≠ 0 := by
    rw [Spine.g,T.Glide.pull,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ y.len.pos.ne')))
      (mul_ne_zero (mul_ne_zero d (y.cart_det (y.toCharted.into hb)).ne) d)
  symm
  apply Matrix.inv_eq_left_inv
  have t := Matrix.nonsing_inv_mul (b.g r) e.isUnit
  rw [Spine.g,T.Glide.pull] at t
  simpa only [Spine.g,T.Glide.pull,Function.comp_apply,smul_mul_assoc,mul_smul_comm,mul_assoc] using t

/-- Spatial covector pullback. -/
def side (A : G) : Mom →ₗ[K] Mom where
  toFun p := ksp (Aᵀ *ᵥ ktx 0 p)
  map_add' p q := by rw [←ksp_add,←Matrix.mulVec_add, ←ktx_add,zero_add]
  map_smul' c p := by rw [RingHom.id_apply,←ksp_smul,←Matrix.mulVec_smul, ←ktx_smul,mul_zero]

abbrev roll (b : Ann K) (q : Posn) := side (T.Glide.jac b.chart q)
abbrev setDown (b : Ann K) (q : Posn) := side (T.Glide.jac b.chart q)⁻¹

include hq

theorem roll_sp (v : Posn) : roll b q (ksp v) = ksp (Jcᵀ *ᵥ v) := by
  change ksp (Jcᵀ *ᵥ ktx 0 (ksp v)) = _
  funext i
  have e (p : Posn) : ksp (Jcᵀ *ᵥ p) i = p ⬝ᵥ (Jc *ᵥ Pi.single i.succ 1) := by
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,dotProduct_single,mul_one]; rfl
  rw [e,e]
  conv => rhs; rw [←ktx_ksp v]
  simp only [mul_zero,dot_ktx,y.chart_time hq,Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero i))]

theorem roll_set (n) : roll b q (setDown b q n) = n := by
  change roll b q (ksp (Jc⁻¹ᵀ *ᵥ ktx 0 n)) = n
  rw [y.roll_sp hq, Matrix.mulVec_mulVec,←Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (y.chart_det (y.band hq)).isUnit,
    Matrix.transpose_one,Matrix.one_mulVec,ksp_ktx]

theorem roll_inj : Function.Injective (roll b q) :=
  LinearMap.injective_iff_surjective.mpr (fun n => ⟨_,y.roll_set hq n⟩)

theorem set_roll (p) : setDown b q (roll b q p) = p :=
  y.roll_inj hq (y.roll_set hq _)

theorem roll_price {r p} (hp : Price r p) : Price (r-w) (roll b q p) := by
  have a := y.chart_rate.price_jac hq
  change Price _ (ksp (Jcᵀ *ᵥ ktx 0 p))
  apply Price.ksp
  zprice [a, Price.zero.ktx hp]

theorem set_price [TransferTheory] [FilterTheory] {r n} (hn : Price r n) :
    Price (r-10*w) (setDown b q n) := by
  change Price _ (ksp (Jc⁻¹ᵀ *ᵥ ktx 0 n))
  apply Price.ksp
  zprice [y.inv_jac.price hq, Price.zero.ktx hn]

/-- Longitude component in the spine chart normalization. -/
def tooth (b : Ann K) (q : Posn) := (b.g q *ᵥ b.vel q) 1

omit [ArcTheory] in
theorem tooth_eq : tooth b q = b.ℓ (q 2) / b.vz := by
  have a := (y.momenta (y.band hq)).2
  have s : (b.g q).IsSymm := by
    rw [Spine.g,T.Glide.pull, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      (y.cart_symm (y.tube (y.turf_mem hq))).eq, ←mul_assoc]
  have e : b.dirU (q 2) = Pi.single 1 (b.cu (q 2)) := by
    ext i; fin_cases i <;> rfl
  rw [pair_swap s,e,pair,single_dotProduct,Spine.cu] at a
  have hp := (show (0:K) < 1/2 by norm_num).trans (y.ℓ_pos (y.band hq)).1
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hp.ne'] at a
  rw [eq_div_iff y.vz.pos.ne',mul_comm]; exact a

omit [ArcTheory] in
theorem tooth_pos : 0 < tooth b q := by
  rw [y.tooth_eq hq]
  exact div_pos (lt_trans (by norm_num) (y.ℓ_pos (y.band hq)).1) y.vz.pos

omit [ArcTheory] in
theorem tooth_low : Low w (tooth b q) := by
  have a : Low 0 (b.ℓ (q 2)) := by
    exact (show Low 0 (1/2 : K) by zprice []).of_abs_le
      (by rw [abs_of_pos (by norm_num : (0:K)<1/2)]; exact
          (y.ℓ_pos (y.band hq)).1.le.trans (le_abs_self _))
  rw [y.tooth_eq hq]
  zprice [a,y.vz.val,y.vz.priceLow]

def notch (b : Ann K) (q : Posn) := tooth b q * b.len^2

omit [ArcTheory] in
theorem notch_pos : 0 < notch b q :=
  mul_pos (y.tooth_pos hq) (sq_pos_of_pos y.len.pos)

omit [ArcTheory] in
theorem notch_low : Low (3*w) (notch b q) := by
  rw [notch]; zprice [y.tooth_low hq,y.len.priceLow]

open J.Ray (gl)

omit [ArcTheory] in
theorem gl_axis : gl b.toSpine q 0 = 1 :=
  inv_mul_cancel₀ (y.tooth_pos hq).ne'

theorem roll_pale : roll b q Pq = notch b q • gl b.toSpine q := by
  change _ = _ • (tooth b q)⁻¹ • _
  rw [pale,y.roll_sp hq,notch,mul_comm (tooth b q), smul_smul,mul_assoc,
    mul_inv_cancel₀ (y.tooth_pos hq).ne',mul_one,Spine.g,T.Glide.pull,←ksp_smul,
    Matrix.smul_mulVec,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ y.len.pos.ne'),one_smul,
    paint,kc,Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,mul_assoc]

theorem set_gl : setDown b q (gl b.toSpine q) = (notch b q)⁻¹ • Pq := by
  apply y.roll_inj hq
  rw [y.roll_set hq,map_smul,y.roll_pale hq,smul_smul,
    inv_mul_cancel₀ (y.notch_pos hq).ne',one_smul]

omit hq

omit [ArcTheory] in
theorem chart_paint : Rate (w+w) (zone b w) (fun q => b.g q *ᵥ b.vel q) :=
  (y.g_reg.restrict y.band).mulVec y.vel_rate y.width y.width

omit [ArcTheory] in
theorem tooth_rate : Rate (w+w) (zone b w) (tooth b) :=
  y.chart_paint.apply 1

theorem gl_rate : Rate (7*w) (zone b w) (gl b.toSpine) := by
  have h := y.width
  have a := y.tooth_rate.inv (fun _ h => y.tooth_low h) (by positivity) h
  exact (a.smul (Rate.pi fun i : Fin 3 => y.chart_paint.apply i.succ)
    (by positivity) (by positivity)).mono (by linarith only)

theorem gl_price (hq : q ∈ zone b w) : Price (-(7*w)) (gl b.toSpine q) :=
  y.gl_rate.price hq

theorem arc_gl {q : K → Posn} (hq : Arc q) (hm : Set.MapsTo q delta (disc (10*w) (q 0)))
    (h₀ : q 0 ∈ zone b w) : Arc (fun t => gl b.toSpine (q t)) :=
  y.gl_rate.hol _ h₀ hq (hm.mono_right (disc_anti (by linarith only [y.width])))

include hq low
open Shell
variable {p : Mom} {s r : ℝ}

/-- Return support in the annulus chart for the kept gliders. -/
theorem ray_support (hp : ExactPrice s p) (hm : Price r (mismatch Gq p Pq))
    (hr : 5*w < r) :
    let n := roll b q p
    0 < n 0 ∧ Price (r-12*w) ((n 0)⁻¹ • n - gl b.toSpine q) := by
  intro n
  have h := y.healthy (y.turf_mem hq)
  let a := matchSize Gq p Pq * notch b q
  have p₀ := hp.ne_zero
  obtain ⟨t,et⟩ := exists_exact (y.normalize hq).1
  have ha : 0 < a := mul_pos (matchSize_pos h p₀ et.ne_zero) (y.notch_pos hq)
  have la : Low (s+4*w) a := by
    unfold a
    zprice [y.notch_low hq,exact_matchSize h hp et,(y.pale_cost hq et).1]
  have d : Price (s+r-w) (n - a • gl b.toSpine q) := by
    unfold a; rw [←smul_smul,←y.roll_pale hq,←map_smul]
    unfold n
    rw [←map_sub,recover h p₀]
    exact y.roll_price hq ((exact_energy h hp).price.smul hm)
  have d₀ : Price (s+r-w) (n 0 - a) := by
    simpa [y.gl_axis hq] using d.apply 0
  have h₀ : High (s+4*w) (n 0 - a) := d₀.high (by linarith only [hr])
  have pz := h₀.abs_lt la
  rw [abs_of_pos ha] at pz
  have nz : 0 < n 0 := by linarith only [(abs_lt.mp pz).1]
  have ln : Low (s+4*w) (n 0) := by zprice [h₀,la]

  refine ⟨nz,?_⟩
  have e : (n 0)⁻¹ • n - gl b.toSpine q =
      (n 0)⁻¹ • ((n - a • gl b.toSpine q) - (n 0 - a) • gl b.toSpine q) := by
    rw [sub_smul, sub_sub_sub_cancel_right,smul_sub,inv_smul_smul₀ nz.ne']
  rw [e]
  zprice [ln,d,d₀,y.gl_price hq,y.width]

/-- Cartesian momentum of an annular probe.
`m` is an offset in units of a small angular width. -/
def sample (b : Ann K) (r : ℝ) (z : Pt) :=
  setDown b z.1 (gl b.toSpine z.1 + mon r • z.2)

omit hq low
variable [TransferTheory] [FilterTheory]

theorem sample_hol (r) {z : Pt} (hz : z.1 ∈ zone b w) :
    Hol (sample b r) (disc (10*w) z) := by
  intro u hu hm
  have q : Set.MapsTo (fun t => (u t).1) delta (disc (10*w) z.1) :=
    fun _ h => (high_prod_iff.mp (hm h)).1
  exact (arc_mulVec (y.inv_jac.transpose.hol _ hz hu.fst q)
    ((Arc.const _).ktx
      ((y.gl_rate.hol _ hz hu.fst (q.mono_right (disc_anti (by linarith only [y.width])))).add
        ((Arc.const _).smul hu.snd)))).ksp

theorem sample_lifts (r) : LiftsOn (sample b r) (zone b w ×ˢ Set.univ) := by
  have sp {f : Pt → Posn} (h : LiftsOn f (zone b w ×ˢ Set.univ)) :
      LiftsOn (fun z => ksp (f z)) (zone b w ×ˢ Set.univ) :=
    LiftsOn.pi fun i => h.apply i.succ
  exact sp (lift_mulVec
    (y.inv_jac.transpose.lifts.comp LiftsOn.id.fst (fun _ h => h.1))
    (J.Eye.lifts_ktx (.const _) ((y.gl_rate.lifts.comp LiftsOn.id.fst (fun _ h => h.1)).add
       ((LiftsOn.const _).smul LiftsOn.id.snd))))

/-- Disc regularity for a narrow sample. -/
structure Swatch (b : Ann K) (w r : ℝ) (z : Pt) : Prop where
  coord : z.1 ∈ zone b w
  narrow : w < r
  offset : Price 0 z.2

variable {z : Pt} (hz : Swatch b w r z)
include hz

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem swatch_disc {v} (hv : v ∈ disc (10*w) z) : Swatch b w r v := by
  obtain ⟨h,k⟩ := high_prod_iff.mp hv
  exact ⟨disc_zone hz.coord h, hz.narrow, by
    simpa using (k.price.mono (by linarith only [y.width])).add hz.offset⟩

omit [TransferTheory] [FilterTheory] in
theorem sample_low : Low w (sample b r z) := by
  rintro ⟨t,lt,v⟩
  have h := y.roll_price hz.coord v
  rw [sample,y.roll_set hz.coord] at h
  have h₁ := (h.high (sub_pos.mpr lt)).apply 0
  rw [Pi.add_apply,y.gl_axis hz.coord] at h₁
  have a : Low 0 (1 : K) := by zprice []
  rw [Pi.smul_apply,smul_eq_mul] at h₁
  exact a (by zprice [h₁,hz.offset.apply 0,hz.narrow,y.width])

theorem sample_price : Price (-17*w) (sample b r z) := by
  rw [show -17*w= -(7*w)-10*w by ring]
  exact y.set_price hz.coord ((y.gl_price hz.coord).add (by zprice [hz.offset,hz.narrow,y.width]))

theorem sample_high {v t} (ht : 10*w ≤ t) (hv : v ∈ disc t z) :
    High (t-27*w) (sample b r v - sample b r z) := by
  have hd := disc_anti ht hv
  obtain ⟨_,lt,h⟩ := hv
  exact ((y.sample_hol r hz.coord).price_sub_disc
    (fun _ hv => y.sample_price (y.swatch_disc hz hv)) hd mem_disc_self h).high
      (by linarith only [lt])

theorem sample_exact (e : ExactPrice s (sample b r z)) {v} (hv : v ∈ disc (40*w) z) :
    ExactPrice s (sample b r v) :=
  J.Eye.exact_disc e ((y.sample_high hz (by linarith only [y.width]) hv).mono
    (by zprice [e,y.sample_low hz,y.width]))

def sway (b : Ann K) (r : ℝ) (z : Pt) :=
  mismatch (b.gCart (b.chart z.1)) (sample b r z) (pale b z.1)

include low

theorem sway_price : Price (r-11*w) (sway b r z) := by
  obtain ⟨c,e⟩ := exists_exact (y.sample_low hz).ne_zero
  apply price_mismatch_of (y.healthy (y.turf_mem hz.coord)) e (y.normalize hz.coord).1
    (inv_pos.mpr (y.notch_pos hz.coord))
  rw [sample,map_add,y.set_gl hz.coord,add_sub_cancel_left]
  exact (y.set_price hz.coord ((Price.mon r).smul hz.offset)).mono
    (by zprice [e,y.sample_low hz])

theorem sway_hol : Hol (sway b r) (disc (40*w) z) := by
  intro u hu hm
  have W := y.width
  have hs := hm.mono_right (disc_anti (show 10*w ≤ 40*w by linarith only [W]))
  have q : Set.MapsTo (fun t => (u t).1) delta (disc (10*w) z.1) :=
    fun _ h => (high_prod_iff.mp (hs h)).1
  obtain ⟨c,e⟩ := exists_exact (y.sample_low hz).ne_zero
  obtain ⟨d,f⟩ := exists_exact (y.normalize hz.coord).1
  let g := fun t => b.gCart (b.chart (u t).1)
  have pg : NullTrack g (sample b r ∘ u) c :=
    ⟨y.chart_metric.hol _ hz.coord hu.fst (q.mono_right (disc_anti (by linarith only [W]))),
      y.chart_inv.hol _ hz.coord hu.fst (q.mono_right (disc_anti (by linarith only [W]))),
      y.sample_hol _ hz.coord hu hs,
      fun _ h => y.healthy (y.turf_mem (disc_zone hz.coord (q h))),
      fun _ h => y.sample_exact hz e (hm h)⟩
  have qg : NullTrack g (fun t => pale b (u t).1) d :=
    ⟨pg.metric,pg.inv,y.pale_rate.hol _ hz.coord hu.fst
      (q.mono_right (disc_anti (by linarith only [W]))),pg.healthy,
      fun _ h => y.pale_exact hz.coord f (q h)⟩
  exact pg.bearing_arc.sub qg.bearing_arc

theorem sway_high {t} (ht : 40*w ≤ t) {v} (hv : v ∈ disc t z) :
    High (r+t-51*w) (sway b r v - sway b r z) := by
  have hd := disc_anti ht hv
  obtain ⟨_,lt,h⟩ := hv
  exact ((y.sway_hol hz).price_sub_disc
    (fun _ hv => y.sway_price (y.swatch_disc hz
      (disc_anti (by linarith only [y.width]) hv))) hd mem_disc_self h).high
      (by linarith only [lt])

theorem sample_faces {cap u t} (ht : 40*w ≤ t) (hc : cap ≤ r+t-51*w)
    (l : Faces cap u (b.gCart (b.chart z.1)) (sample b r z) (pale b z.1))
    {v} (hv : v ∈ disc t z) :
    Faces cap u (b.gCart (b.chart v.1)) (sample b r v) (pale b v.1) := by
  have h := y.swatch_disc hz (disc_anti (by linarith only [ht,y.width]) hv)
  refine ⟨y.healthy (y.turf_mem h.coord),(y.sample_low h).ne_zero,(y.normalize h.coord).1,l.nonneg,?_⟩
  rw [←l.gauge_eq]
  apply gauge_eq_of_high
  rw [l.gauge_eq]
  exact (y.sway_high hz ht hv).mono (l.bound.trans hc)

end Yard

namespace Yard
open J.Eye Filter
variable {b : Ann K} {w : ℝ} (y : Yard b w) {q X : Posn}

theorem turf_turn (y : Yard b w) (hx : X ∈ turf b w) (a : Sky) :
    a.turn.pos X ∈ turf b w := by
  change High _ (b.pitch _ - _)
  rwa [turn_pos,y.pitch_time,y.pitch_rot]

/-- Pitch-preserving chart translation covering a rigid motion.
Includes deck shifts. -/
structure Hop (b : Ann K) (w : ℝ) (v : Posn) (a : Sky) : Prop where
  two : v 2 = 0
  moves {q : Posn} : q ∈ zone b w → b.chart (q+v) = a.turn.pos (b.chart q)
  vel {q : Posn} : q ∈ zone b w → b.vel (q+v) = b.vel q

def step (a : Sky) : Posn := ![a 0,a 1,0,0]

include y

theorem slide_hop (a : Sky) : Hop b w (step a) a where
  two := rfl
  moves h := by rw [turn_pos]; exact y.chart_slide (y.band h) _ _
  vel _ := by
    unfold Spine.vel
    simp [step]

theorem deck_hop {v} (h : Deck v) : Hop b w v 0 where
  two := h.2.2.1
  moves {q} hq := by
    rw [Sky.turn_zero,Rotate.Iso.pos_ident]
    exact (y.chart_eq (y.band (Spine.strip_add hq h.2.2.1)) (y.band hq)).2
      (by rwa [add_sub_cancel_left])
  vel hq := y.vel_deck (y.band hq) h

variable {v : Posn} {a : Sky} (hq : q ∈ zone b w) (h : Hop b w v a)
include hq h

omit y in
theorem Hop.zone : q+v ∈ zone b w := Spine.strip_add hq h.two

variable [ArcTheory]

theorem jac_hop :
    T.Glide.jac b.chart (q+v) = a.turn.m * T.Glide.jac b.chart q := by
  apply jac_eq_of_hasDifZ
  intro d
  have f := y.chart_rate.atZ hq
  have f' := y.chart_rate.atZ (h.zone hq)
  have s : HasDifZ (fun q => q+v) q d d := by
    simpa using! (HasDifZ.id (v := d) (x := q)).add (.const v)
  have L := ((f.hasDifZ d).linear (Matrix.toLin' a.turn.m)).add (.const a.turn.a)
  rw [add_zero] at L
  have e : difZ b.chart (q+v) d = a.turn.m *ᵥ difZ b.chart q d :=
    ((s.comp f').congr ((zone_eventually hq).mono fun _ hr => h.moves hr)).uniq L
  rw [←Matrix.mulVec_mulVec, jac_mulVec f,←e]
  exact f'.hasDifZ d

theorem kc_hop : kc b (q+v) = a.turn.m *ᵥ kc b q := by
  rw [kc,y.jac_hop hq h,h.vel hq,←Matrix.mulVec_mulVec]; rfl

theorem pale_hop : pale b (q+v) = swing a (pale b q) := by
  rw [pale,paint,h.moves hq,y.kc_hop hq h,turn_gCart y.toRegular (y.tube (y.turf_mem hq)),
    Matrix.mulVec_mulVec,mul_assoc _ a.turn.mᵀ,a.turn.orth,mul_one,
    ←Matrix.mulVec_mulVec,Shell.ksp_turn]
  rfl

theorem roll_hop (p) : roll b (q+v) (swing a p) = roll b q p := by
  change ksp ((T.Glide.jac b.chart (q+v))ᵀ *ᵥ ktx 0 _) = _
  rw [y.jac_hop hq h,ktx_swing,Matrix.transpose_mul,Matrix.mulVec_mulVec,
    mul_assoc,a.turn.orth,mul_one]
  rfl

theorem set_hop (n) : setDown b (q+v) n = swing a (setDown b q n) := by
  apply y.roll_inj (h.zone hq)
  rw [y.roll_set (h.zone hq),y.roll_hop hq h,y.roll_set hq]

theorem cart_hop (n) :
    J.Ray.cart b.toSpine (q+v,n) = yaw a (J.Ray.cart b.toSpine (q,n)) := by
  rw [yaw_eq]
  exact Prod.ext (h.moves hq) (y.set_hop hq h _)

theorem gl_hop : J.Ray.gl b.toSpine (q+v) = J.Ray.gl b.toSpine q := by
  have e : notch b (q+v) = notch b q := by
    rw [notch,notch,y.tooth_eq (h.zone hq), y.tooth_eq hq,Pi.add_apply,h.two,add_zero]
  have p := y.roll_pale (h.zone hq)
  rw [e,y.pale_hop hq h,y.roll_hop hq h,y.roll_pale hq] at p
  exact smul_right_injective _ (y.notch_pos hq).ne' p.symm

end Yard

/-! ## Pocket units -/

namespace Yard
variable (b : Ann K)

def out : G :=
  Matrix.diagonal ![b.pocketUnit * b.red,b.pocketUnit/3,b.a⁻¹,b.a⁻¹]

def inn : G :=
  Matrix.diagonal ![1/b.red/b.pocketUnit,3/b.pocketUnit,b.a,b.a]

def undo (u) := inn b * (T.Glide.jac b.chart (b.pocket u))⁻¹

def north (u) := inn b *ᵥ b.vel (b.pocket u)

abbrev ghost (u) := pale b (b.pocket u)

def site (w) := b.pocket ⁻¹' zone b w

theorem out_add (u) : b.pocket u = b.pocket 0 + out b *ᵥ u := by
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal,Ann.pocket,Ann.atDepth,out] <;> ring

theorem inn_add (q) : b.unpocket q = b.unpocket 0 + inn b *ᵥ q := by
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal,Ann.unpocket,Ann.x,inn] <;> ring

theorem out_jac (u) : T.Glide.jac b.pocket u = out b :=
  (jac_congr (Filter.Eventually.of_forall (out_add b))).trans (jac_affine ..)

theorem out_sub (u v) : b.pocket u - b.pocket v = out b *ᵥ (u-v) := by
  rw [out_add b u,out_add b v,add_sub_add_left_eq_sub,Matrix.mulVec_sub]

theorem inn_sub (q r) : b.unpocket q - b.unpocket r = inn b *ᵥ (q-r) := by
  rw [inn_add b q,inn_add b r,add_sub_add_left_eq_sub,Matrix.mulVec_sub]

private theorem diag_price {r} {v : Posn} (h : Price r v) : Price r (Matrix.diagonal v) := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact h i
  · exact Price.zero

variable {b} {w : ℝ} (y : Yard b w) {u : Posn}
include y

theorem exact_red : ExactPrice 0 b.red := by
  rw [y.red]
  have e : K.sqrt 3 ^2 = (3:K) := K.sq_sqrt (by norm_num)
  have : ExactPrice 0 (K.sqrt 3 ^2) := by rw [e]; zprice []
  zprice [this]

theorem pu : T.Glide.Pos (2*w) b.pocketUnit := by
  refine ⟨y.pocketUnit_pos,?_,?_⟩
  · rw [Spine.pocketUnit]; zprice [y.len.val,y.a.priceLow]
  · rw [Spine.pocketUnit]; zprice [y.len.priceLow,y.a.priceLow,y.a.val]

theorem out_price : Price (-(2*w)) (out b) := by
  apply diag_price
  intro i
  fin_cases i <;> simp <;> zprice [y.width,y.exact_red,y.pu.val,y.a.priceLow]

theorem inn_price : Price (-(2*w)) (inn b) := by
  apply diag_price
  intro i
  fin_cases i <;> simp <;> zprice [y.width,y.exact_red,y.pu.priceLow,y.a.val]

theorem out_inn (v : Posn) : out b *ᵥ inn b *ᵥ v = v := by
  have a := out_sub b (b.unpocket v) (b.unpocket 0)
  rwa [y.pocket_unpocket,y.pocket_unpocket,inn_sub,sub_zero,eq_comm] at a

theorem inn_out (v : Posn) : inn b *ᵥ out b *ᵥ v = v := by
  have a := inn_sub b (b.pocket v) (b.pocket 0)
  rwa [y.unpocket_pocket,y.unpocket_pocket,out_sub,sub_zero,eq_comm] at a

theorem out_high {v r} (h : High r (u-v)) : High (r-2*w) (b.pocket u-b.pocket v) := by
  rw [out_sub]
  zprice [y.out_price,h]

theorem inn_high {v r} (h : High r (u-v)) : High (r-2*w) (b.unpocket u-b.unpocket v) := by
  rw [inn_sub]
  zprice [y.inn_price,h]

theorem disc_site (hu : u ∈ site b w) : disc (12*w) u ⊆ site b w :=
  fun _ hv => disc_zone hu ((y.out_high hv).mono (by linarith only))

theorem wide_site : WideZ (site b w) := ⟨_,fun _ => y.disc_site⟩

theorem site_band : site b w ⊆ b.pocketBand := fun _ hu => y.band hu

theorem site_turf (hu : u ∈ site b w) : b.pocketChart u ∈ turf b w := y.turf_mem hu

theorem onto_site {X} (hx : X ∈ turf b w) : ∃ u ∈ site b w, b.pocketChart u = X := by
  obtain ⟨q,hq,rfl⟩ := y.collar.onto hx
  use b.unpocket q
  change b.pocket _ ∈ zone b w ∧ b.chart _ = _
  rw [y.pocket_unpocket]; exact ⟨hq,rfl⟩

theorem turf_of_level {X} (h : High (11*w) (b.level X)) : X ∈ turf b w := by
  rw [Ann.level,Ann.x] at h
  change High (10*w) (b.pitch X-b.pdag)
  zprice [h,y.a.priceLow]

theorem site_of_depth (h : High (11*w) (u 2)) : u ∈ site b w := by
  change High (10*w) (b.pdag+u 2/b.a-b.pdag)
  rw [add_sub_cancel_left]
  zprice [h,y.a.priceLow]

theorem level_at (hu : u ∈ site b w) : b.level (b.pocketChart u) = u 2 := by
  rw [Ann.pocketChart,Function.comp_apply,Ann.level,y.pitch_chart (y.band hu)]
  exact b.x_atDepth y.a.pos.ne' _

theorem site_of_turf (hu : u ∈ b.pocketBand) (hx : b.pocketChart u ∈ turf b w) :
    u ∈ site b w := by
  change High _ (b.pitch (b.chart (b.pocket u))-_) at hx
  rwa [y.pitch_chart hu] at hx

theorem level_high {X Y r} (h : High r (X-Y)) : High (r-2*w) (b.level X-b.level Y) := by
  rw [Ann.level,Ann.level,Ann.x,Ann.x,←mul_sub,sub_sub_sub_cancel_right]
  zprice [y.pitch_high_sub h,y.a.val]

variable [ArcTheory]

theorem out_rate (S) : ShiftRate (2*w) S b.pocket := by
  rw [show 2*w=0+2*w by ring, funext (out_add b)]
  exact (ShiftRate.const _).add ((ShiftRate.id le_rfl).const_mulVec y.out_price
    (by linarith only [y.width]))

theorem inn_rate (S) : ShiftRate (2*w) S b.unpocket := by
  rw [show 2*w=0+2*w by ring, funext (inn_add b)]
  exact (ShiftRate.const _).add ((ShiftRate.id le_rfl).const_mulVec y.inn_price
    (by linarith only [y.width]))

omit y [ArcTheory] in
theorem arc_inn {u : K → Posn} (h : Arc u) : Arc (fun t => b.unpocket (u t)) := by
  rw [show b.unpocket = _ from funext (inn_add b)]
  exact (Arc.const _).add (arc_mulVec (.const _) h)

theorem sight : ShiftRate (3*w) (site b w) b.pocketChart :=
  (y.chart_rate.comp (y.out_rate _) (fun _ hu => hu)
    (by linarith only [y.width])).mono (by linarith only)

theorem sight_jac (hu : u ∈ site b w) :
    T.Glide.jac b.pocketChart u = T.Glide.jac b.chart (b.pocket u) * out b := by
  rw [Ann.pocketChart,jac_comp (y.chart_rate.atZ hu) ((y.out_rate _).atZ hu),out_jac]

theorem undo_left (hu : u ∈ site b w) (v) :
    undo b u *ᵥ T.Glide.jac b.pocketChart u *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec,y.sight_jac hu,undo,mul_assoc,←mul_assoc _ _ (out b),
    Matrix.nonsing_inv_mul _ (y.chart_det (y.band hu)).isUnit, one_mul, ←Matrix.mulVec_mulVec]
  exact y.inn_out _

theorem rolls (hu : u ∈ site b w) (v) :
    difZ b.pocketChart u (undo b u *ᵥ v) = v := by
  rw [←jac_mulVec (y.sight.atZ hu),y.sight_jac hu,←Matrix.mulVec_mulVec, undo,
    ←Matrix.mulVec_mulVec,y.out_inn, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (y.chart_det (y.band hu)).isUnit, Matrix.one_mulVec]

theorem kc_north (hu : u ∈ site b w) :
    kc b (b.pocket u) = T.Glide.jac b.pocketChart u *ᵥ north b u := by
  rw [y.sight_jac hu,north,←Matrix.mulVec_mulVec,y.out_inn]; rfl

omit [ArcTheory] in
theorem depth_north (hu : u ∈ site b w) : north b u 2 = 0 := by
  rw [north,inn,Matrix.mulVec_diagonal,y.vel_p (y.band hu),mul_zero]

theorem north_rate : Rate (5*w) (site b w) (north b) := by
  have W := y.width
  have k := y.vel_rate.comp_shift (y.out_rate _) (fun _ h => h) (by positivity) W
  exact ((Rate.const y.inn_price).mulVec k (by positivity) (by positivity)).mono
    (by linarith only)

variable [TransferTheory] [FilterTheory]

theorem undo_rate : Rate (14*w) (site b w) (undo b) := by
  have W := y.width
  have k := y.inv_jac.comp_shift (y.out_rate _) (fun _ h => h) (by positivity) (by positivity)
  exact ((Rate.const y.inn_price).matMul k (by positivity) (by positivity)).mono
    (by linarith only)

theorem ghost_rate : Rate (6*w) (site b w) (ghost b) := by
  have W := y.width
  exact (y.pale_rate.comp_shift (y.out_rate _) (fun _ h => h)
    (by positivity) (by positivity)).mono (by linarith only)

variable [Silo.Warden.LowTheory] (hu : u ∈ site b w)
include hu

abbrev drift (b : Ann K) (u) := runVec b.gCart (b.pocketChart u) (undo b u)

omit [TransferTheory] [FilterTheory] in
theorem heading :
    (drift b u (ghost b u)).1 = (axis b (b.pocket u))⁻¹ • north b u := by
  rw [drift,runVec,Ann.pocketChart,Function.comp_apply,ghost,y.char hu]
  dsimp only
  rw [Matrix.mulVec_smul,y.kc_north hu,y.undo_left hu]

theorem carry :
    difZ (ghost b) u (drift b u (ghost b u)).1 = (drift b u (ghost b u)).2 := by
  rw [y.heading hu, (y.ghost_rate.atZ hu).difZ_dir_smul]
  rw [drift,runVec,Ann.pocketChart,Function.comp_apply,ghost,y.char hu]
  have f := (y.out_rate _).atZ hu
  rw [(y.pale_rate.atZ hu).difZ_comp f,←jac_mulVec f,out_jac,north,y.out_inn]

theorem advects {s} (e : ExactPrice s (ghost b u)) :
    Advects b.gCart b.pocketChart (undo b u) (ghost b) u (14*w) s := by
  have W := y.width
  have ma := y.cart_reg.comp_shift y.sight (fun _ h => y.tube (y.site_turf h)) (by positivity) W
  have mi := y.cart_inv_reg.comp_shift y.sight (fun _ h => y.tube (y.site_turf h)) (by positivity) W
  exact {
    width := by positivity
    hol := (ma.hol _ hu).mono (disc_anti (by linarith only [W]))
    inv := (mi.hol _ hu).mono (disc_anti (by linarith only [W]))
    healthy := fun hv => y.healthy (y.site_turf
      (y.disc_site hu (disc_anti (by linarith only [W]) hv)))
    gl := (y.ghost_rate.hol _ hu).mono (disc_anti (by linarith only [W]))
    exact := fun hv => y.pale_exact hu e ((y.out_high hv).mono (by linarith only [W]))
    world := y.world (y.site_turf hu) (by linarith only [W])
    chart := y.sight.atZ hu
    rolls := y.rolls hu
    frame := y.undo_rate.price hu
    depth := by rw [←drift,y.heading hu,Pi.smul_apply,y.depth_north hu,smul_zero]
    advect := y.carry hu }

theorem advected : ∃ s, Advects b.gCart b.pocketChart (undo b u) (ghost b) u (14*w) s :=
  let ⟨_,e⟩ := exists_exact (y.normalize hu).1
  ⟨_, y.advects hu e⟩

end Yard

/-! ## Going back to Cartesian space -/

namespace Yard
variable (b : Ann K)

/-- Local inverse. -/
def reverse (u X) := b.unpocket (b.unchart (guess (b.pocket u)) X)

/-- Shift in pocket chart covering a rigid motion. -/
def hop (a) (u) := u + inn b *ᵥ step a

variable {b} {w : ℝ} (y : Yard b w) {u v : Posn} {a : Sky}
include y

theorem pocket_hop (u a) : b.pocket (hop b a u) = b.pocket u + step a := by
  rw [add_comm,←sub_eq_iff_eq_add,out_sub,hop,add_sub_cancel_left,y.out_inn]

omit y in
theorem hop_slide (u a) :
    hop b a u = slide (1/b.red/b.pocketUnit*a 0) (3/b.pocketUnit*a 1) u := by
  rw [hop,slide,inn,step]
  congr 1
  ext i; rw [Matrix.mulVec_diagonal]
  fin_cases i <;> first | rfl | exact mul_zero _

variable (hu : u ∈ site b w)
include hu

theorem hop_site (a) : hop b a u ∈ site b w := by
  change b.pocket _ ∈ zone b w
  rw [y.pocket_hop]; exact (y.slide_hop a).zone hu

theorem hop_chart (a) : b.pocketChart (hop b a u) = a.turn.pos (b.pocketChart u) := by
  rw [Ann.pocketChart,Function.comp_apply,y.pocket_hop]
  exact (y.slide_hop a).moves hu

theorem hop_ghost [ArcTheory] (a) : ghost b (hop b a u) = J.Eye.swing a (ghost b u) := by
  rw [ghost,y.pocket_hop]
  exact y.pale_hop hu (y.slide_hop a)

theorem ghost_deck [ArcTheory] (hv : v ∈ site b w) (e : b.pocketChart u = b.pocketChart v) :
    ghost b u = ghost b v := by
  have h := y.deck_hop ((y.chart_eq (y.band hu) (y.band hv)).mp e)
  have p := y.kc_hop hv h
  rw [add_sub_cancel, Sky.turn_zero,Rotate.Iso.m_ident, Matrix.one_mulVec] at p
  unfold ghost pale paint
  change b.chart _ = b.chart _ at e
  rw [e,p]

theorem rev_high {X r} (hr : 11*w ≤ r) (h : X ∈ disc r (b.pocketChart u)) :
    High (r-3*w) (reverse b u X-u) := by
  have a := y.disc_turf (y.site_turf hu) (disc_anti hr h)
  have d := (y.branch_high (y.band hu) (y.tube a) h (by linarith only [hr,y.width])).2
  have p := y.inn_high d
  rw [y.unpocket_pocket, show r-w-2*w=r-3*w by ring] at p
  exact p

omit [Zoom] y hu in
private theorem rev_w : 11*w = 10*w+w := by ring

theorem rev_site {X} (h : X ∈ disc (11*w) (b.pocketChart u)) : reverse b u X ∈ site b w := by
  change b.pocket _ ∈ zone b w
  rw [reverse,y.pocket_unpocket]
  exact y.collar.unchart_mem hu (by rwa [←rev_w])

theorem rev_chart {X} (h : X ∈ disc (11*w) (b.pocketChart u)) :
    b.pocketChart (reverse b u X) = X := by
  rw [reverse,Ann.pocketChart,Function.comp_apply,y.pocket_unpocket]
  exact y.collar.chart_unchart hu (by rwa [←rev_w])

theorem reverse_base : reverse b u (b.pocketChart u) = u := by
  rw [reverse,Ann.pocketChart,Function.comp_apply,
    y.unchart_near (y.band hu) (by simp), y.unpocket_pocket]

theorem rev_hol : Hol (reverse b u) (disc (11*w) (b.pocketChart u)) := by
  intro _ ha hm
  let X := b.pocketChart u
  have hb := y.collar.branch hu (x := X) mem_disc_self
  have k := y.unchart_reg.hol (guess (b.pocket u),X) hb
  exact arc_inn (k ((Arc.const _).pair ha)
    (fun _ ht => high_prod_iff.mpr ⟨by simp [guess],
      disc_anti (by linarith only [y.width]) (hm ht)⟩))

theorem cart_hol {B : Type} [Arcs B] {f : Pt → B} {r} (hr : 8*w ≤ r) {p : Mom}
    (hf : Hol (fun z : Pt => f (b.pocketChart z.1,z.2)) (disc r (u,p))) :
    Hol f (disc (r+3*w) (b.pocketChart u,p)) := by
  intro z ha hm
  have ht : 11*w ≤ r+3*w := by linarith only [hr]
  have m (t) (h : t ∈ delta) := high_prod_iff.mp (hm h)
  have a := y.rev_hol hu ha.fst (fun _ h => disc_anti ht (m _ h).1)
  refine (hf (a.pair ha.snd) (fun t h => high_prod_iff.mpr
    ⟨(y.rev_high hu ht (m t h).1).mono (by linarith only),
      (m t h).2.mono (by linarith only [y.width])⟩)).congr ?_
  exact fun t h => congrArg f (Prod.ext (y.rev_chart hu (disc_anti ht (m t h).1)) rfl)

theorem cart_at  {B : Type} [Arcs B] {f : Pt → B} {p : Mom}
    (hf : HolAt (fun z : Pt => f (b.pocketChart z.1,z.2)) (u,p)) :
    HolAt f (b.pocketChart u,p) :=
  let ⟨r,h⟩ := hf
  ⟨_,y.cart_hol hu (le_max_left (8*w) r) (h.mono (disc_anti (le_max_right ..)))⟩

/-! ## Phase comparison -/

/-- Covector used as apex for the primary carrier. -/
def vane (b : Ann K) (u : Posn) := (b.a ^ 2)⁻¹ • (b.gPocket u *ᵥ north b u)

theorem north_eq :
    let v := b.vel (b.pocket u)
    north b u = ![v 0 / b.red / b.pocketUnit, v 1*3/b.pocketUnit,0,b.a] := by
  dsimp only
  ext i
  rw [north,inn,Matrix.mulVec_diagonal]
  fin_cases i <;> simp [y.vel_p (y.band hu), y.vel_s (y.band hu)] <;> ring

variable [ArcTheory]

local notation "Jc" => T.Glide.jac b.pocketChart u

theorem vane_pair (v) :
    vane b u ⬝ᵥ v = (b.len ^ 2)⁻¹ * (paint b (b.pocket u) ⬝ᵥ (Jc *ᵥ v)) := by
  have a : b.gPocket u =
      b.a^2 • ((b.len ^ 2)⁻¹ • T.Glide.pull b.gCart b.pocketChart u) := by
    rw [Ann.gPocket,Ann.pocketChart,pull_comp _ (y.chart_rate.atZ hu) ((y.out_rate _).atZ hu)]
    simp only [T.Glide.pull,Spine.g,mul_smul_comm,smul_mul_assoc]

  rw [vane,a, Matrix.smul_mulVec, inv_smul_smul₀ (pow_ne_zero _ y.a.pos.ne'),
    Matrix.smul_mulVec, smul_dotProduct,T.Glide.pull,
    ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←y.kc_north hu,
    ←Matrix.vecMul_transpose, Matrix.transpose_transpose,←Matrix.dotProduct_mulVec]
  rfl

theorem vane_north : vane b u ⬝ᵥ north b u = 0 := by
  rw [y.vane_pair hu,←y.kc_north hu,dotProduct_comm]
  exact mul_eq_zero_of_right _ (y.kc_null hu)

open Shell
local notation "G₀" => b.gCart (b.pocketChart u)
local notation "gh" => ghost b u
local notation "V" => drift b u
variable [Silo.Warden.LowTheory] {p : Mom}

theorem vane_drift (hp : p ≠ 0) :
    vane b u ⬝ᵥ (V p).1 = (b.len^2)⁻¹ * chord G₀ p gh := by
  have k : Jc *ᵥ (V p).1 = Shell.vel G₀ p := by
    have dv := (y.world (y.site_turf hu) le_rfl).charVec hp
    rw [jac_mulVec (y.sight.atZ hu),drift,runVec,y.rolls hu,dv]
  have a : ν G₀ gh = paint b (b.pocket u) := (y.normalize hu).2.1
  rw [y.vane_pair hu,k,chord,a]

/-- Angular glider multiplier, before paying for the carrier charge. -/
def glGain (b : Ann K) (cap : ℝ) (u : Posn) (p : Mom) :=
  b.len^2 * lamp cap (b.gCart (b.pocketChart u)) p (ghost b u)

theorem glGain_eq (hp : p ≠ 0) (cap) :
    glGain b cap u p * (vane b u ⬝ᵥ (V p).1) = shade cap G₀ p gh := by
  rw [glGain,y.vane_drift hu hp,mul_mul_mul_comm,mul_inv_cancel₀ (pow_ne_zero _ y.len.pos.ne'),
    one_mul]
  exact lamp_chord (y.healthy (y.site_turf hu)) hp (y.normalize hu).1

theorem glGain_price {cap r} (h : Faces cap r G₀ p gh) :
    Price (-2*r-3*w) (glGain b cap u p) := by
  have k : Low w gh := y.pale_low hu
  unfold glGain
  zprice [lamp_price h k,y.len.val]

variable [TransferTheory] [FilterTheory]

/-- Matching error when tested on scanner drift. Compare error
at the glider velocity (second price) vs directional error times
mismatch price. -/
theorem project_price {cap r} (h : Faces cap r G₀ p gh) (ep : ExactPrice 0 p)
    {m : Posn} {a : K} {d t bnd : ℝ}
    (dir : Price d (m - a • vane b u)) (tan : Price t (m ⬝ᵥ north b u))
    (bd : bnd ≤ d+r-42*w) (bt : bnd ≤ t-w) :
    Price bnd ((m - a • vane b u) ⬝ᵥ (V p).1) := by
  obtain ⟨_,l⟩ := y.advected hu
  have diff := l.run_diff ep h.price
  rw [l.run_aim ep.ne_zero] at diff
  have p₁ : Price _ ((V p).1 - (V gh).1) := diff.1
  rw [←sub_add_cancel (V p).1 (V gh).1,dotProduct_add]
  apply Price.add
  · zprice [dir,p₁,bd]
  rw [y.heading hu,dotProduct_smul,sub_dotProduct,smul_dotProduct,y.vane_north hu,
    smul_zero,sub_zero]
  zprice [(y.axis_pos hu).inv,tan,bt]

omit hu

section
variable {A R : Type} [Reps A R] {u : A → Posn} {p : A → Mom} {S : Set A}
    (lu : LiftsOn u S) (hp : LiftsOn p S)
    (mu : ∀ x ∈ S, u x ∈ site b w) (mp : ∀ x ∈ S, p x ≠ 0)
include lu hp mu mp

local notation "g" => (fun x => b.gCart (b.pocketChart (u x)))

omit [TransferTheory] [FilterTheory] in
theorem render : Render g p S :=
  ⟨y.cart_inv_reg.lifts.comp (y.sight.lifts.comp lu (fun x => mu x))
    (fun _ h => y.tube (y.site_turf (mu _ h))),hp,
    fun _ h => y.healthy (y.site_turf (mu _ h)),mp⟩

omit hp mp in
theorem mirror_render : Render g (fun x => ghost b (u x)) S :=
  y.render lu (y.ghost_rate.lifts.comp lu (fun _ => mu _)) mu
    (fun _ h => (y.normalize (mu _ h)).1)

theorem glGain_lifts (cap) : LiftsOn (fun x => glGain b cap (u x) (p x)) S :=
  (LiftsOn.const _).mul (lifts_lamp (y.render lu hp mu mp) (y.mirror_render lu mu)
    (fun _ h => y.pale_low (mu _ h)))

end

end Yard

namespace Yard
open Shell

/-- A short probe, for geometry purposes only. -/
structure Peep (b : Ann K) (w s : ℝ) (u : K → Posn) (p : K → Mom) : Prop where
  arc : Arc u
  momentum : Arc p
  range (t) : t ∈ delta → u t ∈ disc (14*w) (u 0)
  head : u 0 ∈ site b w
  exact (t) : t ∈ delta → ExactPrice s (p t)

variable {b : Ann K} {w s : ℝ} {u : K → Posn} {p : K → Mom}
    (y : Yard b w) (k : Peep b w s u p)
include y k

local notation "g" => (fun t => b.gCart (b.pocketChart (u t)))
local notation "gl" => (fun t => ghost b (u t))

theorem peep_site {t} (ht : t ∈ delta) : u t ∈ site b w :=
  y.disc_site k.head (disc_anti (by linarith only [y.width]) (k.range _ ht))

variable [ArcTheory]

theorem peep_chart : Arc (fun t => b.pocketChart (u t)) :=
  y.sight.hol _ k.head k.arc (fun _ ht =>
    disc_anti (by linarith only [y.width]) (k.range _ ht))

variable [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]

theorem peep_track : NullTrack g p s :=
  let ⟨_,l⟩ := y.advected k.head
  ⟨l.hol k.arc (fun t => k.range t),l.inv k.arc (fun t => k.range t),
    k.momentum,fun _ ht => l.healthy (k.range _ ht), k.exact⟩

theorem peep_mirror : ∃ c, NullTrack g gl c :=
  let ⟨_,l⟩ := y.advected k.head
  ⟨_,l.track k.arc (fun t => k.range t)⟩

theorem glGain_peep [ElemTheory] {cap r}
    (h : ∀ t ∈ delta, Faces cap r (g t) (p t) (gl t)) :
    Arc fun t => glGain b cap (u t) (p t) :=
  let ⟨_,m⟩ := y.peep_mirror k
  (Arc.const _).mul (arc_lamp (y.peep_track k) m h)

end Yard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
