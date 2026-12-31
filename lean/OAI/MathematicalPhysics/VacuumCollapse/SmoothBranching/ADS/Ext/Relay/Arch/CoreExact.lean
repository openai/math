module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Direct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.CoreMeridian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Slab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Exact calculations for the arch

Here we do much of the exact algebra, including derivative calculations,
for `CoreTheory`. Parts:

* West: turn data.
* Tape: derivatives from the round formulas.
* Glint: translation and chart identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KRing KArith

/-!
## Arch: west at the turn

Some exact algebra and calculus of the turn data.
-/

section

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

namespace West

def pole (y : K) : KV 3 := vec3 (pitch y) 0 y

def west : KV 3 := vec3 0 (-1) 0

def time : K4 := ktx (K.sqrt 27) 0

variable (a : Alloy K) (p : Turn K)

abbrev radius : K := 3 + a.S * p.2.1

abbrev poise : K4 := a.poiseWith K.sqrt p

abbrev metric := a.g (a.point p)

def quad : K := Geod.bil (metric a p) Alloy.west Alloy.west

def cross : K := Geod.bil (metric a p) (poise a p) Alloy.west

def base : K := Geod.bil (metric a p) (poise a p) (poise a p)

def discr : K := cross a p ^ 2 - quad a p * base a p

/-- Spatial regularity of the position formula. -/
structure Site : Prop where
  pitch_ok : 0 < 1 - p.1^2
  S : 0 < a.S
  radius_ok : 0 < West.radius a p

/-- Launch velocity given by a regular quadratic root. -/
structure Regular : Prop extends Site a p where
  det : (metric a p).det ≠ 0
  symm : (metric a p).IsSymm
  quad_ok : 0 < West.quad a p
  discr_ok : 0 < West.discr a p
  amount_ok : 0 < a.amount p

theorem radial_eq (y) : radial y = ktx 0 (pole y) := by
  funext i
  fin_cases i <;> rfl

theorem west_eq : Alloy.west = ktx 0 west := by
  funext i
  fin_cases i <;> rfl

theorem time_eq : vec4 (K.sqrt 27) 0 0 0 = time := by
  funext i
  fin_cases i <;> rfl

theorem pole_west (y) : pole y ⬝ᵥ west = 0 := by
  simp [pole, west, dotProduct, Fin.sum_univ_three]

theorem west_west : west ⬝ᵥ west = 1 := by
  simp [west, dotProduct, Fin.sum_univ_three]

theorem axial_pole (y) : Round.axial (pole y) = -(pitch y) • west := by
  funext i
  fin_cases i <;> simp [pole, west, Round.axial]

theorem point_def : a.point p = radius a p • radial p.1 := rfl

theorem point_eq : a.point p = ktx 0 (radius a p • pole p.1) := by
  rw [point_def, radial_eq, ← ktx_smul, mul_zero]

theorem poise_def : poise a p = time + (a.S * p.2.2) • radial p.1 := by
  rw [← time_eq]; rfl

theorem aim_def : a.aim p = poise a p + a.amount p • Alloy.west := rfl

theorem aim_eq :
    a.aim p = ktx (K.sqrt 27) ((a.S*p.2.2) • pole p.1 + a.amount p • west) := by
  rw [aim_def, poise_def, radial_eq, west_eq, ← ktx_smul, ← ktx_smul, time,
    ← ktx_add, ← ktx_add, mul_zero, mul_zero, add_zero, add_zero, zero_add]

theorem amount_def :
    a.amount p = (-cross a p + K.sqrt (discr a p)) / quad a p := rfl

theorem seed_fst : (a.seed p).1 = a.point p := rfl

theorem seed_snd : (a.seed p).2 = -((metric a p) *ᵥ a.aim p) := rfl

theorem point_time : Round.T (a.point p) = 0 := by
  rw [Round.T, point_eq, ktx_zero, zero_div]

theorem sqrt27 : K.sqrt 27 ≠ 0 := (K.sqrt_pos.mpr (by norm_num)).ne'

theorem aim_time : Round.T (a.aim p) = 1 := by
  rw [Round.T, aim_eq, ktx_zero, div_self sqrt27]

variable {a p}

namespace Site

variable (h : Site a p)
include h

theorem pitch_pos : 0 < pitch p.1 := K.sqrt_pos.mpr h.pitch_ok

theorem pitch_sq : (Arch.pitch p.1)^2 = 1 - p.1^2 := K.sq_sqrt h.pitch_ok.le

theorem unit : pole p.1 ⬝ᵥ pole p.1 = 1 := by
  simp only [pole, dotProduct, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
    zero_mul, add_zero]
  rw [← sq, ← sq, h.pitch_sq, sub_add_cancel]

theorem rad : srad (a.point p) = radius a p := by
  rw [srad, point_eq, ksp_ktx, dotProduct_smul, smul_dotProduct, h.unit,
    smul_eq_mul, smul_eq_mul, mul_one, ← sq, K.sqrt_sq h.radius_ok.le]

theorem dir : sdir (a.point p) = pole p.1 := by
  rw [sdir, h.rad, point_eq, ksp_ktx, inv_smul_smul₀ h.radius_ok.ne']

theorem dr_eq : dr (a.point p) = radial p.1 := by
  rw [radial_eq, ← h.dir]; rfl

theorem rad_aim : dr (a.point p) ⬝ᵥ a.aim p = a.S*p.2.2 := by
  rw [h.dr_eq, radial_eq, aim_eq, ktx_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_smul, h.unit, pole_west, smul_eq_mul, mul_one, smul_zero, add_zero,
    zero_mul, zero_add]

theorem lat_eq : lat (a.point p) = p.1 := by
  rw [lat, h.rad, point_eq]
  change radius a p * p.1 / _ = _
  rw [mul_div_cancel_left₀ _ h.radius_ok.ne']

theorem R_eq : Round.R a.S (a.point p) = p.2.1 := by
  rw [Round.R, h.rad, radius, add_sub_cancel_left, mul_div_cancel_left₀ _ h.S.ne']

end Site

namespace Regular

private theorem solves {b h g r x : K} (hh : h ≠ 0)
    (hr : r^2 = b^2 - h*g) (hx : x = (-b+r)/h) :
    g + x*b + (x*b + x*(x*h)) = 0 := by
  have he := (eq_div_iff hh).mp hx
  apply mul_right_cancel₀ hh
  linear_combination hr + (x*h+b+r) * he

variable (h : Regular a p)
include h

theorem null_aim : Geod.bil (metric a p) (a.aim p) (a.aim p) = 0 := by
  have e : Alloy.west ⬝ᵥ metric a p *ᵥ poise a p =
      poise a p ⬝ᵥ metric a p *ᵥ Alloy.west := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.symm.eq,
      dotProduct_comm]
  rw [Geod.bil, aim_def, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, e]
  exact solves h.quad_ok.ne' (K.sq_sqrt h.discr_ok.le) (amount_def a p)

theorem velocity : Geod.vel a.g (a.seed p) = a.aim p := by
  rw [Geod.vel, seed_fst, seed_snd, Matrix.mulVec_neg, neg_neg]
  change (metric a p)⁻¹ *ᵥ _ = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det),
    Matrix.one_mulVec]

theorem null : energy a.g (a.seed p) = 0 := by
  have he := h.null_aim
  rw [Geod.bil] at he
  rw [energy, h.velocity, seed_snd, neg_dotProduct, dotProduct_comm, he,
    neg_zero, zero_div]

theorem pace : Round.pace a.g (a.seed p) = 1 := by
  rw [Round.pace, h.velocity, aim_time]

theorem V_eq : Round.V a.S a.g (a.seed p) = p.2.2 := by
  rw [Round.V, h.velocity, seed_fst, h.rad_aim, mul_div_cancel_left₀ _ h.S.ne']

/-- Angular speed of launch in a corotating frame. -/
def forward (a : Alloy K) (s : K) (p : Turn K) : K :=
  (radius a p)⁻¹ * a.amount p + s/3 * pitch p.1

theorem forward_pos {s} (hs : 0 ≤ s) : 0 < forward a s p :=
  add_pos_of_pos_of_nonneg
    (mul_pos (inv_pos.mpr h.radius_ok) h.amount_ok)
    (mul_nonneg (div_nonneg hs (by norm_num)) h.toSite.pitch_pos.le)

theorem grad (s) :
    Round.Direct.grad s (a.point p) (a.aim p) = forward a s p • west := by
  rw [Round.Direct.grad, Round.Direct.radial_eq, h.rad, h.dir, h.rad_aim, aim_time,
    aim_eq, ksp_ktx, add_sub_cancel_left, axial_pole, mul_one, neg_smul, smul_neg,
    sub_neg_eq_add, smul_smul, smul_smul, ← add_smul]
  rfl

theorem speed {s} (hs : 0 ≤ s) :
    Round.Direct.speed s (a.point p) (a.aim p) = forward a s p := by
  rw [Round.Direct.speed, h.grad, dotProduct_smul, smul_dotProduct, west_west,
    smul_eq_mul, smul_eq_mul, mul_one, ← sq, K.sqrt_sq (h.forward_pos hs).le]

theorem front {s} (hs : 0 ≤ s) :
    Round.Direct.front s (a.point p) (a.aim p) = west := by
  rw [Round.Direct.front, h.speed hs, h.grad, inv_smul_smul₀ (h.forward_pos hs).ne']

omit h in
theorem turn_zero (v : KV 3) : Round.turn 0 v = v := by
  simp only [Round.turn, rot, K.sin_zero, K.cos_zero, one_mul, zero_mul, sub_zero,
    zero_add]
  funext i
  fin_cases i <;> rfl

theorem n_eq (s) : Round.n s (a.point p) = pole p.1 := by
  rw [Round.n, point_time, h.dir, mul_zero, turn_zero]

theorem front_eq {s} (hs : 0 ≤ s) :
    Round.front s a.g (a.seed p) = west := by
  rw [Round.Direct.front_eq, h.velocity, seed_fst, point_time, mul_zero,
    turn_zero, h.front hs]

theorem pitch_eq {s} (hs : 0 ≤ s) :
    Round.pitch s a.g (a.seed p) = pitch p.1 := by
  rw [Round.pitch, h.front_eq hs, seed_fst, h.n_eq, axial_pole, smul_dotProduct,
    west_west, smul_eq_mul, mul_one, neg_neg]

end Regular

variable (a p)

theorem tau_eq (t) : Round.tau a.g (a.seed p) t = a.τ p t := by
  rw [Round.tau, seed_fst, point_time, sub_zero]
  rfl

theorem ray_zero : a.ray p 0 = a.seed p := by
  rw [Alloy.ray, sail_def, flowZ_self]

theorem pos_zero : a.pos p 0 = a.point p := by
  rw [Alloy.pos, ray_zero, seed_fst]

variable {a p}

theorem Site.Y_zero (h : Site a p) : a.Y p 0 = p.1 := by
  rw [Alloy.Y, pos_zero, h.lat_eq]

theorem Site.R_zero (h : Site a p) : a.R p 0 = p.2.1 := by
  rw [Alloy.R, pos_zero, h.R_eq]

theorem lat_n (x : K4) (s : K) : lat x = Round.n s x 2 := by
  change x 3 / srad x = (srad x)⁻¹ * x 3
  rw [div_eq_inv_mul]

namespace Regular

variable (h : Regular a p)
include h

theorem trialN {s} (hs : 0 ≤ s) (t) :
    Round.trialN s a.g (a.seed p) t =
    K.cos t • pole p.1 + K.sin t • west := by
  rw [Round.trialN, h.front_eq hs, seed_fst, h.n_eq]

theorem errN (t) :
    Round.errN a.S a.g (a.seed p) t =
    Round.n a.S (a.pos p t) -
    (K.cos (a.τ p t) • pole p.1 + K.sin (a.τ p t) • west) := by
  rw [Round.errN, h.trialN h.S.le, tau_eq]; rfl

theorem errY (t) :
    Round.errN a.S a.g (a.seed p) t 2 = a.Y p t - p.1 * K.cos (a.τ p t) := by
  rw [h.errN, Alloy.Y, lat_n _ a.S]
  change _ - (_ * p.1 + _ * 0) = _
  rw [mul_zero, add_zero, mul_comm _ p.1]

theorem trialR (t) :
    Round.trialR a.S a.g (a.seed p) t =
    pitch p.1 + (p.2.1-pitch p.1)*Round.cosh t + p.2.2*Round.sinh t := by
  simp only [Round.trialR, h.pitch_eq h.S.le, h.V_eq, seed_fst, h.R_eq]

theorem errR (t) :
    Round.errR a.S a.g (a.seed p) t = a.R p t -
    (pitch p.1 + (p.2.1-pitch p.1)*Round.cosh (a.τ p t) +
      p.2.2*Round.sinh (a.τ p t)) := by
  rw [Round.errR, tau_eq, h.trialR]; rfl

end Regular

/-! ### Coordinate velocities -/

section

variable [AxK.Theory]

theorem rad_hol {x : K4} (hx : 0 < srad x) : HolAt srad x := by
  obtain ⟨_, h⟩ := exists_exact hx.ne'
  exact ⟨_, hol_srad h.low⟩

theorem R_hol (s : K) {x : K4} (hx : 0 < srad x) : HolAt (Round.R s) x := by
  unfold Round.R
  simp only [div_eq_mul_inv]
  exact ((rad_hol hx).sub (.const _)).mul (.const _)

variable [ArcTheory]

theorem lat_hol {x : K4} (hx : 0 < srad x) : HolAt lat x :=
  (HolAt.id.apply 3).div (rad_hol hx) hx.ne'

def latDot (x v : K4) : K := (v 3 - lat x * (dr x ⬝ᵥ v)) / srad x

theorem rad_dif {x : K4} (hx : 0 < srad x) (v) : HasDifZ srad x v (dr x ⬝ᵥ v) :=
  ((rad_hol hx).hasDifZ v).congr_value (difZ_srad hx v)

theorem R_dif (s : K) {x : K4} (hx : 0 < srad x) (v) :
    difZ (Round.R s) x v = (dr x ⬝ᵥ v) / s := by
  unfold Round.R
  simp only [div_eq_mul_inv]
  simpa only [sub_zero, mul_zero, add_zero] using
    (((rad_dif hx v).sub (.const 3)).mul (.const s⁻¹)).difZ

theorem lat_dif {x : K4} (hx : 0 < srad x) (v) :
    difZ lat x v = latDot x v := by
  unfold lat
  have proj := (HasDifZ.id (x := x) (v := v)).apply 3
  rw [(proj.div (rad_dif hx v) hx.ne').difZ]
  unfold latDot lat
  field_simp

variable [TravelAPI] {h₀ : ℝ} {w : Geod.Scale} {t : K}

omit [AxK.Theory] in
theorem pos_dif (hs : Safe h₀ w a.g (a.seed p) t) :
    HasDifZ (a.pos p) t 1 (Geod.vel a.g (a.ray p t)) := by
  have hh : HolAt (sail a.g (a.seed p)) t :=
    hs.ode.1.comp (f := fun t => (_, t)) (.pair (.const _) .id)
  exact ((hh.hasDifZ 1).congr_value hs.ode.2).fst

theorem R'_eq (hs : Safe h₀ w a.g (a.seed p) t) (hp : 0 < srad (a.pos p t)) :
    a.R' p t = (dr (a.pos p t) ⬝ᵥ Geod.vel a.g (a.ray p t)) / a.S :=
  ((pos_dif hs).comp (R_hol a.S hp)).difZ.trans (R_dif a.S hp _)

theorem Y'_eq (hs : Safe h₀ w a.g (a.seed p) t) (hp : 0 < srad (a.pos p t)) :
    a.Y' p t = latDot (a.pos p t) (Geod.vel a.g (a.ray p t)) :=
  ((pos_dif hs).comp (lat_hol hp)).difZ.trans (lat_dif hp _)

theorem Regular.vel_zero (h : Regular a p) (hs : Safe h₀ w a.g (a.seed p) 0) :
    a.Y' p 0 = 0 ∧ a.R' p 0 = p.2.2 := by
  have hp : 0 < srad (a.pos p 0) := by rw [pos_zero, h.rad]; exact h.radius_ok
  rw [Y'_eq hs hp, R'_eq hs hp, pos_zero, ray_zero, h.velocity, latDot, h.rad_aim,
    h.lat_eq, mul_div_cancel_left₀ _ h.S.ne', aim_eq]
  refine ⟨?_, rfl⟩
  change (_ * p.1 + _ * 0 - _) / _ = _
  rw [mul_zero, add_zero, mul_comm _ p.1, sub_self, zero_div]

end

/-- To apply the round variational estimates to variations in turn parameters.
The local regularity condition lets us differentiate the exact identities. -/
theorem varies [ArcTheory] [AxK.Theory]
    (f : Round.Frame a.S a.g (a.seed p))
    (ha : HolAt a.seed p)
    (hr : ∀ᶠ p in nhdsZ p, Regular a p) (v : Turn K) {D : K}
    (hy : |v.2.1| ≤ D) (hv : |v.2.2| ≤ D) :
    Round.Varies a.S a.g (a.seed p) (difZ a.seed p v) D where
  pace := by
    have k : HolAt (Round.pace a.g) (a.seed p) :=
      (f.hol.1.apply 0).div (.const _) sqrt27
    rw [← k.difZ_comp ha, difZ_congr (hr.mono fun _ h => h.pace), difZ_const]
  null := by
    have k : HolAt (energy a.g) (a.seed p) :=
      (HolAt.id.snd.dotZ f.hol.1).div (.const _) (by norm_num)
    rw [← k.difZ_comp ha, difZ_congr (hr.mono fun _ h => h.null), difZ_const]
  rad := by
    have h := of_eventually_nhdsZ hr
    have hr0 : 0 < srad (a.seed p).1 := by rw [seed_fst, h.rad]; exact h.radius_ok
    rw [← R_dif a.S hr0, ← ha.difZ_fst,
      ← (R_hol a.S hr0).difZ_comp (f := fun p => (a.seed p).1) ha.fst]
    simp only [seed_fst]
    rw [difZ_congr (hr.mono fun _ h => h.R_eq),
      (HasDifZ.id (x := p) (v := v)).snd.fst.difZ]
    exact hy
  vel := by
    rw [← f.hol.2.1.difZ_comp ha, difZ_congr (hr.mono fun _ h => h.V_eq),
      (HasDifZ.id (x := p) (v := v)).snd.snd.difZ]
    exact hv

/-! ### The meridional variation -/

def meridian (y : K) : K4 := vec4 0 (-y / pitch y) 0 1

theorem pitch_dif [ElemTheory] {X : Type} [Add X] [SMul K X]
    {x v : X} {y : X → K} {d} (h : HasDifZ y x v d) (hy : 0 < 1 - (y x)^2) :
    HasDifZ (fun a => pitch (y a)) x v (d * (-y x / pitch (y x))) := by
  refine (((HasDifZ.const 1).sub (h.pow 2)).sqrt hy).congr_value ?_
  rw [pitch, pitchWith, div_mul_eq_div_div]
  norm_num
  ring

theorem radial_dif [ElemTheory] {X : Type} [Add X] [SMul K X]
    {x v : X} {y : X → K} {d} (h : HasDifZ y x v d) (hy : 0 < 1 - (y x)^2) :
    HasDifZ (fun a => radial (y a)) x v (d • meridian (y x)) := by
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  · exact (HasDifZ.const 0).congr_value (mul_zero d).symm
  · exact pitch_dif h hy
  · exact (HasDifZ.const 0).congr_value (mul_zero d).symm
  · exact h.congr_value (mul_one d).symm

theorem Site.point_dif [ElemTheory] (h : Site a p) (v) :
    difZ a.point p v =
    (a.S * v.2.1) • radial p.1 + (radius a p * v.1) • meridian p.1 := by
  refine HasDifZ.difZ ?_
  have proj := HasDifZ.id (x := p) (v := v)
  refine (((HasDifZ.const 3).add ((HasDifZ.const a.S).mul proj.snd.fst)).smul
    (radial_dif proj.fst h.pitch_ok)).congr_value ?_
  rw [zero_mul, zero_add, zero_add, smul_smul]

/-! ### Comparison momentum -/

/-- Comparison momentum, at radius 3 in Schwarzschild. -/
def anchor : K4 := -((-1/3 : K) • time + (3 : K) • Alloy.west)

open Geod.Round (schwarz)

theorem dt_dot (v : K4) : dt ⬝ᵥ v = v 0 := by
  simp [dt, dotProduct, Fin.sum_univ_four]

theorem time_dot (v : K4) : time ⬝ᵥ v = K.sqrt 27 * v 0 := by
  rw [← time_eq]
  simp [dotProduct, Fin.sum_univ_four]

theorem time_smul_dt : time = K.sqrt 27 • dt := by
  rw [← time_eq]
  funext i
  fin_cases i <;> simp [dt]

theorem west_dot (v : K4) : Alloy.west ⬝ᵥ v = -(v 2) := by
  simp [Alloy.west, dotProduct, Fin.sum_univ_four]

theorem base_ref : time ⬝ᵥ (-1/3 : K) • time = -9 := by
  rw [dotProduct_smul, time_dot]
  change (-1/3 : K) * (K.sqrt 27 * K.sqrt 27) = _
  rw [← sq, K.sq_sqrt (by norm_num)]
  norm_num

theorem quad_ref : (Alloy.west : K4) ⬝ᵥ Alloy.west = 1 := by
  rw [west_dot]
  exact neg_neg _

theorem cross_ref : time ⬝ᵥ Alloy.west = 0 := by
  rw [time_dot]; exact mul_zero _

private theorem square_mul (u v : K4) :
    KerrK.square u *ᵥ v = (u ⬝ᵥ v) • u := by
  rw [KerrK.square, Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm _ _

private theorem schwarz_perp {x v : K4} (h : v ⬝ᵥ dr x = 0) :
    schwarz x *ᵥ v = v - (2-2/srad x) • (v 0 • dt) := by
  rw [schwarz, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, square_mul, dotProduct_comm, h, zero_smul, smul_zero,
    add_zero, Matrix.smul_mulVec, square_mul, dt_dot]

theorem Site.schwarz_west (h : Site a p) :
    schwarz (a.point p) *ᵥ Alloy.west = Alloy.west := by
  have e : (Alloy.west : K4) 0 = 0 := rfl
  rw [schwarz_perp, e, zero_smul, smul_zero, sub_zero]
  rw [west_dot, h.dr_eq]
  exact neg_zero

theorem schwarz_time (x : K4) : schwarz x *ᵥ time = (2/srad x - 1) • time := by
  have e : time 0 = K.sqrt 27 := rfl
  rw [schwarz_perp, e, ← time_smul_dt, sub_smul, sub_smul, two_smul K, one_smul]
  · abel
  rw [time_dot]; exact mul_zero _

theorem anchor_zero : anchor 0 = K.sqrt 27 / 3 := by
  change -(-1/3 * K.sqrt 27 + 3*0) = _
  ring

theorem anchor_two : anchor 2 = 3 := by
  change -(-1/3 * (0 : K) + 3*(-1)) = _
  ring

theorem spin_dot (a : Alloy K) (p : Turn K) (v : K4) :
    v ⬝ᵥ spin (a.point p) = v 2 * (radius a p * pitch p.1) := by
  rw [point_eq, spin, dotProduct, Fin.sum_univ_four,
    vec4_0, vec4_1, vec4_2, vec4_3]
  change v 0 * 0 + v 1 * -(radius a p * 0) + v 2 * (radius a p * pitch p.1) + v 3 * 0 = _
  rw [mul_zero, mul_zero, neg_zero, mul_zero, zero_add, zero_add, mul_zero, add_zero]

end West
end

/-!
## Derivatives from the error tapes

We vary both launch and time, and compute from the Round formulas
expressing the trajectory as an explicit oscillation plus an error.
Here:

* Generic conversion: instead of first taking the variation in launch
  phase, as in the round approximation, we can differentiate time then
  vary launch parameters. This gives error estimates also for the
  meridian velocity variation.
* Analyticity: we're working in a neighborhood of a seed and time for
  which regularity data are provided. Use them to justify
  differentiating the error expressions.
* Derivatives: express the meridian position, velocity, their
  variations and accelerations. Likewise angular variation in the
  corotating frame.
* Orientation: identities for the leading terms used to compute in
  the orthogonal screen.

Here `dot` is the time derivative at fixed launch parameters. `n` is
the unit spatial direction in corotation, `y` is its third component,
`r` is the scaled radius. `time` is elapsed T, also denoted τ.
Time without further qualification, or the variable t, will mean the
affine time.
-/

section

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix

namespace Tape
open Filter
variable [Zoom]
section
variable {X A : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Time derivative. -/
def dot (F : X × K → A) (x : X × K) : A := difZ F x (0, 1)

/-- Variation in a launch parameter. -/
def shift (F : X × K → A) (h : X) (x : X × K) : A := difZ F x (h, 0)

variable {F : X × K → A} {x : X × K} [ArcTheory]

theorem hol_dot (k : HolAt F x) : HolAt (dot F) x := k.holAt_difZ_const _
theorem hol_shift (k : HolAt F x) (h) : HolAt (shift F h) x := k.holAt_difZ_const _

theorem commute (k : HolAt F x) (h) :
    shift (dot F) h x = dot (shift F h) x :=
  ddZ_comm k _ _

theorem dot_eq (k : HolAt F x) :
    dot F x = difZ (fun t => F (x.1, t)) x.2 1 :=
  (((HasDifZ.const (x := x.2) (v := 1) x.1).pair .id).comp k).difZ.symm

theorem shift_eq (k : HolAt F x) (h) :
    shift F h x = difZ (fun p => F (p, x.2)) x.1 h :=
  (((HasDifZ.id (x := x.1) (v := h)).pair (.const x.2)).comp k).difZ.symm

theorem sec_eq (k : HolAt F x) :
    dot (dot F) x = Round.sec (fun t => F (x.1, t)) x.2 := by
  rw [dot_eq (hol_dot k)]
  have v : HolAt (fun t => (x.1, t)) x.2 := .pair (.const _) .id
  exact difZ_congr ((v.contAtZ.tendsto.eventually k.eventually).mono fun _ hx => dot_eq hx) _

theorem third_eq (k : HolAt F x) :
    dot (dot (dot F)) x = difZ (Round.sec (fun t => F (x.1, t))) x.2 1 := by
  rw [dot_eq (hol_dot (hol_dot k))]
  have v : HolAt (fun t => (x.1, t)) x.2 := .pair (.const _) .id
  exact difZ_congr ((v.contAtZ.tendsto.eventually k.eventually).mono fun _ hx => sec_eq hx) _

section

open DSL

/-- Passing from launch phase to other launch parameters. -/
def feed (seed : X → Phase K) (E : Phase K → K → A) (x : X × K) := E (seed x.1) x.2

structure Input (seed : X → Phase K) (E : Phase K → K → A) (x : X × K) : Prop where
  seed_ok : HolAt seed x.1
  wide : HolAt (Function.uncurry E) (seed x.1, x.2)

variable {seed : X → Phase K} {E : Phase K → K → A}

namespace Input
variable (k : Input seed E x)
include k

omit [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
theorem hol : HolAt (feed seed E) x :=
  k.wide.comp (f := fun (x : X × K) => (seed x.1, x.2))
    ((k.seed_ok.comp HolAt.id.fst).pair HolAt.id.snd)

theorem value_shift (h) :
    shift (feed seed E) h x = Round.var E (seed x.1) (difZ seed x.1 h) x.2 := by
  rw [shift_eq k.hol]
  have z : HolAt (fun u => E u x.2) (seed x.1) :=
    k.wide.comp (f := fun u => (u, _)) (.pair .id (.const _))
  exact z.difZ_comp k.seed_ok h

theorem mixed (h) :
    shift (dot (feed seed E)) h x =
    difZ (Round.var E (seed x.1) (difZ seed x.1 h)) x.2 1 := by
  rw [commute k.hol, dot_eq (hol_shift k.hol h)]
  have v : HolAt (fun t => (seed x.1, t)) x.2 := .pair (.const _) .id
  refine difZ_congr ?_ _
  filter_upwards [v.contAtZ.tendsto.eventually k.wide.eventually] with t ht
  exact (show Input seed E (x.1, t) from ⟨k.seed_ok, ht⟩).value_shift h

theorem response {h b}
    (hr : Round.C1 (Round.var E (seed x.1) (difZ seed x.1 h)) x.2 b) :
    size (shift (feed seed E) h x) ≤ b ∧ size (shift (dot (feed seed E)) h x) ≤ b := by
  rw [k.value_shift, k.mixed]
  exact hr

end Input
end

/-- One quantity is the component of another. -/
structure Channel (F : X × K → A) (L : A →ₗ[K] K) (g : X × K → K) (x : X × K) : Prop where
  wide : HolAt F x
  eqn : (fun y => L (F y)) =ᶠ[nhdsZ x] g

namespace Channel

variable {L : A →ₗ[K] K} {g : X × K → K}
variable (k : Channel F L g x)
include k

omit [Module K X] [Cart X] [ArcTheory] in
theorem hol : HolAt g x := (k.wide.linear L).congr k.eqn

omit [Prices A] [Cart A] [ArcTheory] in
theorem val : L (F x) = g x := by
  have h := of_eventually_nhdsZ k.eqn
  exact h

theorem dif (v) : L (difZ F x v) = difZ g x v :=
  (k.wide.difZ_linear L v).symm.trans (difZ_congr k.eqn v)

omit [Prices A] [Cart A] [ArcTheory] in
theorem eventually : ∀ᶠ y in nhdsZ x, Channel F L g y := by
  filter_upwards [k.wide.eventually, eventually_eventually_nhdsZ k.eqn] with y h e
  exact ⟨h, e⟩

theorem deriv : Channel (dot F) L (dot g) x :=
  ⟨hol_dot k.wide, k.eventually.mono fun _ h => h.dif _⟩

theorem shift (h) : L (Tape.shift F h x) = Tape.shift g h x :=
  k.dif _

end Channel

end

/-! ### Rays on the arch -/

open Forge

variable (f : Forge K)

abbrev pos : ShotPt K → K4 := Function.uncurry f.pos

/-- Elapsed T from this launch. We also feed in the angular and radial errors. -/
def time := feed f.seed (Round.tau f.g)

def errN := feed f.seed (Round.errN f.S f.g)
def errR := feed f.seed (Round.errR f.S f.g)

def n (x) := Round.n f.S (pos f x)
abbrev y : ShotPt K → K := Function.uncurry f.Y
abbrev r : ShotPt K → K := Function.uncurry f.R

def errY (x : ShotPt K) := errN f x 2

theorem time_eq (x) : time f x = f.τ x.1 x.2 := West.tau_eq ..

abbrev ray : ShotPt K → Phase K := Function.uncurry f.ray

/-- Regularity data from the launch and endpoint. -/
structure Ready (x : ShotPt K) : Prop where
  west : West.Regular f.toAlloy x.1
  hol : HolAt f.seed x.1
  top : Round.Frame f.S f.g (f.seed x.1)
  endpt : Round.Frame f.S f.g (ray f x)
  safe : ∃ h w, Safe h w f.g (f.seed x.1) x.2
  clock : |time f x| ≤ 100

/-- The data hold in a neighborhood. -/
def Reel (x : ShotPt K) : Prop := ∀ᶠ z in nhdsZ x, Ready f z

variable {f} {x : ShotPt K}

namespace Reel
variable (k : Reel f x)
include k

theorem eventually : ∀ᶠ z in nhdsZ x, Reel f z :=
  eventually_eventually_nhdsZ k

theorem ok : Ready f x := of_eventually_nhdsZ k

theorem rad : 0 < srad (pos f x) := by
  have h : |srad (pos f x)-3| ≤ 0.001 := k.ok.endpt.band
  karith [abs_le.mp h |>.1]

theorem n_eq :
    n f x = K.cos (time f x) • West.pole x.1.1 + K.sin (time f x) • West.west +
      errN f x := by
  rw [time_eq, errN, feed, k.ok.west.errN, add_sub_cancel]
  rfl

theorem y_eq :
    y f x = x.1.1 * K.cos (time f x) + errY f x := by
  rw [time_eq, errY, errN, feed, k.ok.west.errY, add_sub_cancel]
  rfl

theorem r_eq :
    r f x = pitch x.1.1 + (x.1.2.1-pitch x.1.1)*Round.cosh (time f x) +
      x.1.2.2*Round.sinh (time f x) + errR f x := by
  rw [time_eq, errR, feed, k.ok.west.errR, add_sub_cancel]
  rfl

variable [TravelAPI]

theorem wide : HolAt (endpoint f.g) (f.seed x.1, x.2) := by
  obtain ⟨_, _, s⟩ := k.ok.safe
  exact s.ode.1

variable [ArcTheory]

theorem ray_hol : HolAt (ray f) x :=
  k.wide.comp (f := fun z : ShotPt K => (f.seed z.1, z.2))
    ((k.ok.hol.comp HolAt.id.fst).pair HolAt.id.snd)

theorem pos_hol : HolAt (pos f) x := k.ray_hol.fst

theorem time_input : Input f.seed (Round.tau f.g) x :=
  ⟨k.ok.hol,
   ((k.wide.fst.apply 0).div (.const _) West.sqrt27).sub
    ((HolAt.id.fst.fst.apply 0).div (.const _) West.sqrt27)⟩

theorem time_hol : HolAt (time f) x := k.time_input.hol

theorem n_hol : HolAt (n f) x :=
  k.ok.endpt.hol_n.comp (f := pos f) k.pos_hol

theorem y_channel : Channel (n f) (LinearMap.proj 2) (y f) x :=
  ⟨k.n_hol, .of_forall fun _ => (West.lat_n _ f.S).symm⟩

theorem y_hol : HolAt (y f) x := k.y_channel.hol

theorem pos_dot :
    dot (pos f) x = Geod.vel f.g (ray f x) := by
  obtain ⟨_, _, s⟩ := k.ok.safe
  rw [dot_eq k.pos_hol]
  exact (West.pos_dif s).difZ

theorem n_dot :
    dot (n f) x = Round.W f.S f.g (ray f x) := by
  unfold dot n
  rw [k.ok.endpt.hol_n.difZ_comp (f := pos f) k.pos_hol,
    ← dot, k.pos_dot]
  rw [Round.W, ← k.ok.endpt.dn_eq]
  rfl

theorem time_dot :
    dot (time f) x = Round.pace f.g (ray f x) := by
  have h : time f = fun z => pos f z 0 / K.sqrt 27 :=
    funext fun z => time_eq _ _
  rw [dot, h]
  simp only [div_eq_mul_inv]
  have d := ((k.pos_hol.hasDifZ (0, 1)).congr_value k.pos_dot).apply 0
  rw [(d.mul (.const (K.sqrt 27)⁻¹)).difZ, mul_zero, add_zero]
  simp only [Round.pace, Round.T, div_eq_mul_inv]

theorem time_ne : dot (time f) x ≠ 0 := by
  rw [k.time_dot]
  exact ne_of_gt ((show (0 : K) < 0.99 from by norm_num).trans_le k.ok.endpt.pace.1)

section
variable [ElemTheory]

theorem N_input : Input f.seed (Round.errN f.S f.g) x := by
  let b : Geod.Data := (f.seed x.1, x.2)
  have e := k.ok.endpt.hol_n.comp (x := b) (f := fun a => (endpoint f.g a).1) k.wide.fst
  have t := k.time_input.wide
  have sn (z) : HolAt K.sin z := ⟨_, hol_sin z⟩
  have cs (z) : HolAt K.cos z := ⟨_, hol_cos z⟩
  have f0 := (HolAt.id (x := b)).fst
  have j := k.ok.top.hol_n.comp (x := b) (f := fun a : Geod.Data => a.1.1) f0.fst
  have p := k.ok.top.hol.2.2.2.comp (x := b) (f := Prod.fst) f0
  have j' := ((cs _).comp t).smul j
  have p' := ((sn _).comp t).smul p
  refine ⟨k.ok.hol, ?_⟩
  unfold Function.uncurry Round.errN Round.trialN
  exact e.sub (j'.add p')

theorem errN_hol : HolAt (errN f) x := k.N_input.hol

theorem err_channel : Channel (errN f) (LinearMap.proj 2) (errY f) x :=
  ⟨k.errN_hol, .of_forall fun _ => rfl⟩

theorem errY_hol : HolAt (errY f) x := k.err_channel.hol
end

omit k [TravelAPI] [ArcTheory] in
private theorem axial_hol (z) : HolAt Round.axial z := by
  apply holAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (HolAt.id.apply 1).neg
  · exact HolAt.id.apply 0
  · exact .const 0

omit k [TravelAPI] in
theorem hyper_hol [ElemTheory] {z} (hz : |z| ≤ 100) :
    HolAt Round.cosh z ∧ HolAt Round.sinh z := by
  have a : HolAt K.exp z := ⟨_, hol_exp (Bridge.expo ((le_abs_self _).trans hz))⟩
  have b : HolAt K.exp (-z) := ⟨_, hol_exp (Bridge.expo ((neg_le_abs _).trans hz))⟩
  have d := b.comp (HolAt.id (x := z)).neg
  exact ⟨(a.add d).div (.const _) two_ne_zero,
         (a.sub d).div (.const _) two_ne_zero⟩

section
variable [AxK.Theory]

theorem r_hol : HolAt (r f) x :=
  (West.R_hol f.S k.rad).comp (f := pos f) k.pos_hol

variable [ElemTheory]

theorem R_input : Input f.seed (Round.errR f.S f.g) x := by
  let b : Geod.Data := (f.seed x.1, x.2)
  have e := (West.R_hol f.S k.rad).comp (x := b)
    (f := fun a => (endpoint f.g a).1) k.wide.fst
  have f0 := (HolAt.id (x := b)).fst
  have j := k.ok.top.hol_n.comp (x := b) (f := fun a : Geod.Data => a.1.1) f0.fst
  have p := k.ok.top.hol.2.2.2.comp (x := b) (f := Prod.fst) f0
  have q := ((axial_hol _).comp j |>.dotZ p).neg
  have hv := k.ok.top.hol.2.1.comp (x := b) (f := Prod.fst) f0
  have top : 0 < srad b.1.1 := by
    have t : |srad b.1.1-3| ≤ 0.001 := k.ok.top.band
    karith [abs_le.mp t |>.1]
  have hr := (West.R_hol f.S top).comp (x := b)
    (f := fun a : Geod.Data => a.1.1) f0.fst
  have t := k.time_input.wide
  let tf := Function.uncurry (Round.tau f.g)
  obtain ⟨cs, sn⟩ := hyper_hol (z := tf b) k.ok.clock
  have g := q.add ((hr.sub q).mul (cs.comp (f := tf) t))
  have v := hv.mul (sn.comp (f := tf) t)
  exact ⟨k.ok.hol, e.sub (g.add v)⟩

theorem errR_hol : HolAt (errR f) x := k.R_input.hol

end

/-! ### Derivatives from the error decompositions -/

variable [ElemTheory]

theorem y_dif (v : ShotPt K) :
    difZ (y f) x v =
      v.1.1*K.cos (time f x) +
        x.1.1*(-K.sin (time f x)*difZ (time f) x v) +
      difZ (errY f) x v := by
  rw [difZ_congr (k.eventually.mono fun _ h => h.y_eq)]
  have proj := (HasDifZ.id (x := x) (v := v)).fst.fst
  exact ((proj.mul (k.time_hol.hasDifZ v).cos).add (k.errY_hol.hasDifZ v)).difZ

theorem y_dot :
    dot (y f) x = -(x.1.1*K.sin (time f x)) * dot (time f) x + dot (errY f) x := by
  unfold dot
  rw [k.y_dif]
  change (0 : K)*_ + _ + _ = _
  rw [zero_mul, zero_add, neg_mul, mul_neg, neg_mul, mul_assoc]

theorem y_dot_dif (v : ShotPt K) :
    difZ (dot (y f)) x v =
      -(v.1.1*K.sin (time f x) + x.1.1*(K.cos (time f x)*difZ (time f) x v)) *
        dot (time f) x +
      -(x.1.1*K.sin (time f x))*difZ (dot (time f)) x v +
      difZ (dot (errY f)) x v := by
  rw [difZ_congr (k.eventually.mono fun _ h => h.y_dot)]
  have proj := (HasDifZ.id (x := x) (v := v)).fst.fst
  have q := (proj.mul (k.time_hol.hasDifZ v).sin).neg
  have p := q.mul ((hol_dot k.time_hol).hasDifZ v)
  exact (p.add ((hol_dot k.errY_hol).hasDifZ v)).difZ

/-- Meridian tangent at the pole of the turn. -/
def tangent (q : K) := vec3 (-q / pitch q) 0 1

theorem n_dif (v : ShotPt K) :
    difZ (n f) x v =
      ((-K.sin (time f x) * difZ (time f) x v) • West.pole x.1.1 +
       K.cos (time f x) • (v.1.1 • tangent x.1.1)) +
      (K.cos (time f x) * difZ (time f) x v) • West.west +
      difZ (errN f) x v := by
  rw [difZ_congr (k.eventually.mono fun _ h => h.n_eq)]
  have proj := (HasDifZ.id (x := x) (v := v)).fst.fst
  have j : HasDifZ (fun z => West.pole z.1.1) x v (v.1.1 • tangent x.1.1) := by
    apply hasDifZ_pi_iff.mpr
    intro i
    fin_cases i
    · exact West.pitch_dif proj k.ok.west.pitch_ok
    · exact (HasDifZ.const 0).congr_value (mul_zero v.1.1).symm
    · exact proj.congr_value (mul_one _).symm
  have e := k.time_hol.hasDifZ v
  have c := e.cos.smul j
  have s := e.sin.smul (.const West.west)
  rw [smul_zero, add_zero] at s
  exact ((c.add s).add (k.errN_hol.hasDifZ v)).difZ

/-- Trial tangent along the orbit at elapsed time τ. -/
def tangentAlong (z : K) (τ : K) :=
  (-K.sin τ) • West.pole z + K.cos τ • West.west

theorem n_dif' (v : ShotPt K) :
    difZ (n f) x v =
      difZ (time f) x v • tangentAlong x.1.1 (time f x) +
      (K.cos (time f x)*v.1.1) • tangent x.1.1 +
      difZ (errN f) x v := by
  rw [k.n_dif, tangentAlong, smul_add, smul_smul, smul_smul, smul_smul]
  rw [mul_comm (difZ (time f) x v), mul_comm (difZ (time f) x v)]
  abel

theorem n_prime :
    dot (n f) x = dot (time f) x • tangentAlong x.1.1 (time f x) +
      dot (errN f) x := by
  unfold dot
  rw [k.n_dif']
  change _ + (_ * (0 : K)) • _ + _ = _
  rw [mul_zero, zero_smul, add_zero]

variable [AxK.Theory]

/-- The homogeneous radial oscillator with initial position a and velocity b. -/
def osc (a b t : K) := a*Round.cosh t + b*Round.sinh t

omit k [TravelAPI] [AxK.Theory] [ArcTheory] in
private theorem osc_dif {a b t : ShotPt K → K} {v da db dt}
    (ha : HasDifZ a x v da) (hb : HasDifZ b x v db) (ht : HasDifZ t x v dt)
    (h : |t x| ≤ 100) :
    HasDifZ (fun z => osc (a z) (b z) (t z)) x v
      (osc da db (t x) + osc (b x) (a x) (t x)*dt) := by
  refine ((ha.mul (Bridge.cosh_dif ht h)).add
    (hb.mul (Bridge.sinh_dif ht h))).congr_value ?_
  change _ =
    da*Bridge.coshK (t x) + db*Bridge.sinhK (t x) +
    (b x*Bridge.coshK (t x) + a x*Bridge.sinhK (t x))*dt
  kring

def velocity (f : Forge K) (x : ShotPt K) :=
  osc x.1.2.2 (x.1.2.1 - pitch x.1.1) (time f x)

def offset (f : Forge K) (x : ShotPt K) :=
  osc (x.1.2.1 - pitch x.1.1) x.1.2.2 (time f x)

def dp (x v : ShotPt K) := v.1.1 * (-x.1.1 / pitch x.1.1)

omit [ElemTheory] [AxK.Theory] [TravelAPI] [ArcTheory] in
theorem r_pos :
    r f x = pitch x.1.1 + offset f x + errR f x := by
  rw [k.r_eq, offset, osc, add_assoc (pitch _)]

theorem r_dif (v : ShotPt K) :
    difZ (r f) x v =
      dp x v + (osc (v.1.2.1 - dp x v) v.1.2.2 (time f x) +
        velocity f x * difZ (time f) x v) +
      difZ (errR f) x v := by
  rw [difZ_congr (k.eventually.mono fun _ h => h.r_pos)]
  have proj := (HasDifZ.id (x := x) (v := v)).fst
  have p := West.pitch_dif proj.fst k.ok.west.pitch_ok
  have q := osc_dif (proj.snd.fst.sub p) proj.snd.snd (k.time_hol.hasDifZ v) k.ok.clock
  exact ((p.add q).add (k.errR_hol.hasDifZ v)).difZ

omit k [TravelAPI] [ArcTheory] [ElemTheory] [AxK.Theory] in
theorem dp_time (x : ShotPt K) : dp x (0, 1) = 0 := zero_mul _

omit k [TravelAPI] [ArcTheory] [ElemTheory] [AxK.Theory] in
theorem osc_zero (z) : osc 0 0 z = 0 := by simp [osc]

theorem r_dot :
    dot (r f) x = velocity f x * dot (time f) x + dot (errR f) x := by
  unfold dot
  rw [k.r_dif, dp_time, zero_add, sub_zero]
  change osc 0 0 _ + _ + _ = _
  rw [osc_zero, zero_add]

theorem r_dot_dif (v : ShotPt K) :
    difZ (dot (r f)) x v =
      (osc v.1.2.2 (v.1.2.1 - dp x v) (time f x) +
        offset f x * difZ (time f) x v) *
      dot (time f) x + velocity f x * difZ (dot (time f)) x v +
      difZ (dot (errR f)) x v := by
  rw [difZ_congr (k.eventually.mono fun _ h => h.r_dot)]
  have proj := (HasDifZ.id (x := x) (v := v)).fst
  have p := West.pitch_dif proj.fst k.ok.west.pitch_ok
  have q := osc_dif proj.snd.snd (proj.snd.fst.sub p) (k.time_hol.hasDifZ v) k.ok.clock
  have m := q.mul ((hol_dot k.time_hol).hasDifZ v)
  exact (m.add ((hol_dot k.errR_hol).hasDifZ v)).difZ

theorem r_sec :
    dot (dot (r f)) x =
      offset f x * dot (time f) x * dot (time f) x +
      velocity f x * dot (dot (time f)) x +
      dot (dot (errR f)) x := by
  rw [dot, k.r_dot_dif, dp_time, sub_zero]
  change (osc 0 0 _ + _) * _ + _ + _ = _
  rw [osc_zero, zero_add]
  rfl

end Reel

/-! ### The meridian functions and their derivatives -/

namespace Reel

variable [TravelAPI] [ArcTheory] [AxK.Theory]
variable (k : Reel f x)
include k

theorem point_hol : HolAt f.pointAt x := k.y_hol.pair k.r_hol

theorem point_y : Channel f.pointAt (LinearMap.fst ..) (y f) x :=
  ⟨k.point_hol, .of_forall fun _ => rfl⟩

theorem point_r : Channel f.pointAt (LinearMap.snd ..) (r f) x :=
  ⟨k.point_hol, .of_forall fun _ => rfl⟩

theorem vector :
    f.vectorAt x = (dot (y f) x, dot (r f) x) := by
  rw [dot_eq k.y_hol, dot_eq k.r_hol]; rfl

theorem dot_point : dot f.pointAt x = f.vectorAt x := by
  rw [k.vector]
  exact Prod.ext k.point_y.deriv.val k.point_r.deriv.val

theorem speed : along f.pointAt x = f.vectorAt x := k.dot_point

theorem eventually_dot_point : dot f.pointAt =ᶠ[nhdsZ x] f.vectorAt :=
  k.eventually.mono fun _ h => h.dot_point

theorem vector_hol : HolAt f.vectorAt x :=
  (hol_dot k.point_hol).congr k.eventually_dot_point

theorem vector_y : Channel f.vectorAt (LinearMap.fst ..) (dot (y f)) x :=
  ⟨k.vector_hol, k.eventually.mono fun _ h => congrArg Prod.fst h.vector⟩

theorem vector_r : Channel f.vectorAt (LinearMap.snd ..) (dot (r f)) x :=
  ⟨k.vector_hol, k.eventually.mono fun _ h => congrArg Prod.snd h.vector⟩

theorem mixed (h) : along (pulse f.pointAt h) x = pulse f.vectorAt h x :=
  (commute k.point_hol h).symm.trans (difZ_congr k.eventually_dot_point _)

omit [AxK.Theory] in
theorem heading :
    f.headingAt x = (dot (time f) x)⁻¹ • f.vectorAt x := by
  rw [k.time_dot]; rfl

theorem heading_dif (v : ShotPt K) :
    difZ f.headingAt x v =
      (-difZ (dot (time f)) x v * ((dot (time f) x)⁻¹)^2) • f.vectorAt x +
      (dot (time f) x)⁻¹ • difZ f.vectorAt x v := by
  rw [difZ_congr (k.eventually.mono fun _ h => h.heading)]
  have h := ((hol_dot k.time_hol).hasDifZ v).inv k.time_ne
  rw [(h.smul (k.vector_hol.hasDifZ v)).difZ]
  rw [div_eq_mul_inv, inv_pow]

end Reel

/-! ### Orientation -/

open Reel

def ideal (z τ : K) :=
  (K.cos τ) • West.pole z + K.sin τ • West.west

/-- Unit normal of the ideal motion. -/
def normal (z : K) := vec3 z 0 (-pitch z)

theorem normal_tangent {a p} (h : West.Site a p) :
    normal p.1 ⬝ᵥ tangent p.1 = -(pitch p.1)⁻¹ := by
  simp only [normal, Reel.tangent, dotProduct, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]
  have := h.pitch_pos
  field_simp
  karith [h.pitch_sq]

theorem normal_tan (z τ) : normal z ⬝ᵥ tangentAlong z τ = 0 := by
  simp only [normal, tangentAlong, Pi.add_apply, Pi.smul_apply, West.pole, West.west,
    dotProduct, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, smul_eq_mul]
  kring

theorem tan_unit {a p} (h : West.Site a p) (τ) :
    tangentAlong p.1 τ ⬝ᵥ tangentAlong p.1 τ = 1 := by
  simp only [tangentAlong, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    West.pole_west, West.west_west, h.unit, smul_eq_mul]
  rw [dotProduct_comm, West.pole_west]
  karith [K.sin_sq_add_cos_sq τ]

theorem oriented (z τ) :
    Round.Direct.wedge (ideal z τ) (tangentAlong z τ) = normal z := by
  simp only [Round.Direct.wedge, ideal, tangentAlong, normal, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, West.pole, West.west, vec3_0, vec3_1, vec3_2]
  congr 1
  · linear_combination z * K.sin_sq_add_cos_sq τ
  · kring
  · linear_combination -pitch z * K.sin_sq_add_cos_sq τ

theorem pitch_side (s g z) : Round.pitch s g z = -(Round.side s g z 2) := by
  simp only [Round.pitch, Round.axial, Round.side, dotProduct, Fin.sum_univ_three,
    vec3_0, vec3_1, vec3_2]
  ring

end Tape
end

/-!
## Translations and charts

Exact algebra of the trajectory family with its two translation parameters.
-/

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix

open DSL
open scoped ZoomCalc.Fast
variable [Zoom]

namespace Glint

/-! ### From meridian to chart determinant -/

theorem det_spatial (x : K4) {J : Fin 3 → K4} (u v : K4)
    (h : J 0 = dt) (k : J 1 = axis x) (l : J 2 = u) :
    (basis4 J v).det =
      (ksp x ⬝ᵥ ksp v) * u 3 - (ksp x ⬝ᵥ ksp u) * v 3 := by
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.val_zero, pow_zero, one_mul, Matrix.det_fin_three]
    change J 0 0 * (
      J 1 1 * J 2 2 * v 3 - J 1 1 * v 2 * J 2 3 -
      J 2 1 * J 1 2 * v 3 + J 2 1 * v 2 * J 1 3 +
      v 1 * J 1 2 * J 2 3 - v 1 * J 2 2 * J 1 3) = _
    rw [h, k, l]
    simp only [dt, axis, vec4_0, vec4_1, vec4_2, vec4_3, dotProduct, Fin.sum_univ_three]
    change _ = (x 1 * v 1 + x 2 * v 2 + x 3 * v 3) * u 3 -
      (x 1 * u 1 + x 2 * u 2 + x 3 * u 3) * v 3
    ring
  · intro i _ hi
    have h0 : basis4 J v i 0 = 0 := by
      change J 0 i = 0; rw [h]
      fin_cases i <;> first | contradiction | rfl
    rw [h0, mul_zero, zero_mul]
  · simp

private theorem radius_dot {x : K4} (hx : 0 < srad x) (v : K4) :
    ksp x ⬝ᵥ ksp v = srad x * (dr x ⬝ᵥ v) := by
  rw [← ktx_ksp v, ksp_ktx, dr, ktx_dotProduct, zero_mul, zero_add,
    smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hx.ne']

section
variable [ArcTheory] [AxK.Theory]

theorem meridian_hol (f : Forge K) {x} (hx : 0 < srad x) :
    HolAt f.meridian x :=
  (West.lat_hol hx).pair (West.R_hol _ hx)

theorem meridian_dif (f : Forge K) {x} (hx : 0 < srad x) (v) :
    difZ f.meridian x v =
      (West.latDot x v, (dr x ⬝ᵥ v) / f.S) := by
  unfold Forge.meridian
  rw [(West.lat_hol hx).difZ_pair (West.R_hol _ hx),
    West.lat_dif hx, West.R_dif _ hx]

theorem det (f : Forge K) {x} (hx : 0 < srad x) (hs : 0 < f.S)
    {J : Fin 3 → K4} (v : K4)
    (h : J 0 = dt) (k : J 1 = axis x) :
    (basis4 J v).det =
      (srad x)^2 * f.S *
      Forge.cross (difZ f.meridian x v) (difZ f.meridian x (J 2)) := by
  rw [det_spatial x _ _ h k rfl, radius_dot hx, radius_dot hx,
    meridian_dif f hx, meridian_dif f hx]
  simp only [Forge.cross, West.latDot]
  field_simp
  kring

end

section

/-- The translation. -/
def move (a b : K) (x : K4) : K4 := shiftT a (rot b x)

theorem move_time (a b x) : move a b x 0 = x 0 + a := rfl

theorem spin_move (a b x) : axis (move a b x) = rot b (axis x) := by
  funext i
  simp only [move, shiftT, rot, axis]
  fin_cases i
  · rfl
  · change -(_ * x 1 + _ * x 2) = _ * -x 2 - _ * x 1
    ring
  · change _ * x 1 - _ * x 2 = _ * -x 2 + _ * x 1
    ring
  · rfl

theorem rot_dt (b) : rot b dt = dt := by
  simp [rot, dt]

variable [AxK.Theory]

theorem srad_move (a b x) : srad (move a b x) = srad x := by
  rw [move, srad_shiftT, srad_rot]

theorem meridian_move (f : Forge K) (a b x) :
    f.meridian (move a b x) = f.meridian x := by
  simp only [Forge.meridian, lat, Round.R, srad_move]
  rfl

theorem rot_add_right (b x y) : rot b (x+y) = rot b x + rot b y := by
  simp only [← rotM_mulVec, Matrix.mulVec_add]

theorem rot_smul_right (b) (c : K) (x) : rot b (c • x) = c • rot b x := by
  simp only [← rotM_mulVec, Matrix.mulVec_smul]

theorem rot_zero_right (b) : rot b 0 = 0 := by
  simp only [← rotM_mulVec, Matrix.mulVec_zero]

theorem dot_rot (b x y) : rot b x ⬝ᵥ rot b y = x ⬝ᵥ y := by
  rw [← rotM_mulVec b y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_rotM, rotM_mulVec, rot_neg_rot]

variable [ElemTheory] {X : Type} [Add X] [SMul K X]
  {x v : X} {a b : X → K} {A B : K} {f : X → K4} {g : K4}

omit [AxK.Theory] in
theorem rot_dif (hb : HasDifZ b x v B) (hf : HasDifZ f x v g) :
    HasDifZ (fun y => rot (b y) (f y)) x v
      (rot (b x) g + B • axis (rot (b x) (f x))) := by
  apply hasDifZ_pi_iff.mpr
  intro i
  simp only [rot, axis]
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by fin_cases i <;> decide with
    rfl|rfl|rfl|rfl
  · simp only [Pi.add_apply, vec4_0, Pi.smul_apply, smul_zero, add_zero]
    exact hf.apply 0
  · simp only [Pi.add_apply, vec4_1, vec4_2, Pi.smul_apply, smul_eq_mul]
    refine ((hb.cos.mul (hf.apply 1)).sub (hb.sin.mul (hf.apply 2))).congr_value ?_
    ring
  · simp only [Pi.add_apply, vec4_1, vec4_2, Pi.smul_apply, smul_eq_mul]
    refine ((hb.sin.mul (hf.apply 1)).add (hb.cos.mul (hf.apply 2))).congr_value ?_
    ring
  · simp only [Pi.add_apply, vec4_3, Pi.smul_apply, smul_zero, add_zero]
    exact hf.apply 3

theorem move_dif (ha : HasDifZ a x v A) (hb : HasDifZ b x v B) (hf : HasDifZ f x v g) :
    HasDifZ (fun y => move (a y) (b y) (f y)) x v
      (rot (b x) g + B • axis (move (a x) (b x) (f x)) + A • dt) := by
  have : axis (move (a x) (b x) (f x)) = axis (rot (b x) (f x)) := rfl
  rw [this]
  simp only [move, shiftT_eq_add_smul]
  exact (rot_dif hb hf).add ((ha.smul (.const dt)).congr_value (by rw [smul_zero, add_zero]))

end

section
variable [Request] [Design] [Block]
variable (f : Forge K) (i : Copy)

abbrev run : K × K → K4 := fun x => f.pos (f.bend i x.1) x.2

def pick (a : Coord K) : K × K := (a.1 2, a.2)

theorem chart_eq (a) :
    f.chart i a = move (f.clock i a.1) (a.1 1) (run f i (pick a)) := rfl

variable [ArcTheory]

structure SetUp (a : Coord K) : Prop where
  lag : HolAt (f.lag i) (a.1 2)
  delay : difZ (f.lag i) (a.1 2) 1 = f.delay i (a.1 2)
  ran : HolAt (run f i) (pick a)

namespace SetUp
variable {f i} {a : Coord K} (h : SetUp f i a)
include h

theorem clock_dif (u) :
    HasDifZ (fun a => f.clock i a.1) a u (u.1 0 - u.1 2 * f.delay i (a.1 2)) := by
  rw [← h.delay, ← smul_eq_mul, ← h.lag.difZ_eq_smul]
  have proj := (HasDifZ.id (x := a) (v := u)).fst
  exact (proj.apply 0).sub ((proj.apply 2).comp h.lag)

variable [AxK.Theory] [ElemTheory]

theorem dif (u) :
    difZ (f.chart i) a u =
      rot (a.1 1) (difZ (run f i) (pick a) (pick u)) +
      u.1 1 • axis (f.chart i a) + (u.1 0 - u.1 2 * f.delay i (a.1 2)) • dt := by
  have p := HasDifZ.id (x := a) (v := u)
  have s : HasDifZ pick a u (pick u) := (p.fst.apply 2).pair p.snd
  exact (move_dif (h.clock_dif u) (p.fst.apply 1) (s.comp h.ran)).difZ

theorem col0 :
    difZ (f.chart i) a (Pi.single 0 1, 0) = dt := by
  rw [h.dif]
  simp [pick, Prod.mk_zero_zero, rot_zero_right]

theorem col1 :
    difZ (f.chart i) a (Pi.single 1 1, 0) = axis (f.chart i a) := by
  rw [h.dif]
  simp [pick, Prod.mk_zero_zero, rot_zero_right]

omit h [ArcTheory] [ElemTheory] in
theorem merid (f : Forge K) (i : Copy) (a : Coord K) :
    f.meridian (f.chart i a) = f.lineSpot i (a.1 2) a.2 := by
  rw [chart_eq, meridian_move]; rfl

/-- To transfer the area estimate from the meridian. -/
theorem jac_det
    (hs : 0 < f.S)
    (hx : 0 < srad (f.chart i a))
    (hc : HolAt (f.chart i) a)
    (ht : difZ (f.chart i) a (0, 1) = f.tangent i a)
    (hl : HolAt (Function.uncurry (f.lineSpot i)) (pick a)) :
    (f.jac i a).det = (srad (f.chart i a))^2 * f.S *
       Forge.cross (f.lineVel i (a.1 2) a.2) (f.lineDir i (a.1 2) a.2) := by
  have dh (u) :
      difZ f.meridian (f.chart i a) (difZ (f.chart i) a u) =
      difZ (Function.uncurry (f.lineSpot i)) (pick a) (pick u) := by
    rw [← (meridian_hol f hx).difZ_comp hc]
    simp only [merid]
    have dv := HasDifZ.id (x := a) (v := u)
    have s : HasDifZ pick a u (pick u) := (dv.fst.apply 2).pair dv.snd
    exact (s.comp hl).difZ
  rw [Forge.jac, det f hx hs _ h.col0 h.col1, ← ht, dh, dh]
  have dv : HasDifZ (fun x => (a.1 2, x)) a.2 1 (0, 1) := (HasDifZ.const (a.1 2)).pair .id
  have dr : HasDifZ (fun x => (x, a.2)) (a.1 2) 1 (1, 0) := HasDifZ.id.pair (.const a.2)
  rw [show pick ((Pi.single 2 1, 0) : Coord K) = (1, 0) by simp [pick]]
  refine congrArg (_ * ·) (congrArg₂ Forge.cross ?_ ((dr.comp hl).difZ.symm))
  exact Prod.ext ((dv.comp hl).fst.difZ.symm) ((dv.comp hl).snd.difZ.symm)

/-- A direct formula for the column in the width direction. -/
def spanVec (f : Forge K) (i : Copy) (p : K × K) : K4 :=
  f.μ⁻¹ • (difZ (run f i) p (1, 0) - f.delay i p.1 • dt)

theorem span :
    difZ (f.chart i) a (f.width, 0) = rot (a.1 1) (spanVec f i (pick a)) := by
  have dir : pick (f.width, 0) = f.μ⁻¹ • (1, 0) := by simp [pick, Forge.width]
  rw [h.dif, spanVec, dir, h.ran.difZ_dir_smul,
    sub_eq_add_neg _ (_ • dt), ← neg_smul, smul_add, smul_smul _ _ dt, rot_add_right,
    rot_smul_right _ _ dt, rot_dt, mul_neg]
  change _ + (0 : K) • _ + (0 - _) • _ = _
  rw [zero_smul, add_zero, zero_sub]
  rfl

end SetUp
end

/-! ### Momentum and seeds -/

section

def motion (a b : K) : Motion := ⟨rotM b, a • dt⟩

def phase (a b : K) (z : Phase K) : Phase K :=
  (move a b z.1, rot b z.2)

variable [AxK.Theory]

theorem left (b) : (rotM b)ᵀ * rotM b = 1 := by
  rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]

theorem right (b) : rotM b * (rotM b)ᵀ = 1 := by
  rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]

theorem inv (b) : (rotM b)⁻¹ = (rotM b)ᵀ := Matrix.inv_eq_left_inv (left b)

theorem inv_tr (b) : (rotM b)ᵀ⁻¹ = rotM b := Matrix.inv_eq_left_inv (right b)

theorem motion_det (a b) : (motion a b).A.det ≠ 0 :=
  (det_rotM b).symm ▸ one_ne_zero

theorem motion_pos (a b x) : (motion a b).pos x = move a b x := by
  rw [motion, Motion.pos, move, shiftT_eq_add_smul, ← rotM_mulVec]

theorem motion_phase (a b z) : (motion a b).phase z = phase a b z := by
  rw [Motion.phase, motion_pos, motion, phase, ← rotM_mulVec]
  simp only [inv, Matrix.transpose_transpose]

variable (a b : K) {g : Background K} {x : K4}

omit [AxK.Theory] in
theorem metric_move (h : ToricAt g x) (hs : ToricAt g (rot b x)) :
    g (move a b x) = rotM b * g x * (rotM b)ᵀ :=
  (hs.time a).trans (h.axial b)

/-- Exact symmetry required only through the band. -/
structure Invariant (g : Background K) : Prop where
  toric : ∀ x ∈ Round.band, ToricAt g x

namespace Invariant
variable (H : Invariant g)
include H

theorem metric (hx : x ∈ Round.band) :
    g (move a b x) = rotM b * g x * (rotM b)ᵀ :=
  metric_move a b (H.toric _ hx) (H.toric _ (by
    change |srad _ - _| ≤ _
    rw [srad_rot]
    exact hx))

theorem motion_eq (hx : x ∈ Round.band) :
    g x = (motion a b).Aᵀ * g ((motion a b).pos x) * (motion a b).A := by
  rw [motion_pos, H.metric a b hx, motion]
  change _ = (rotM b)ᵀ * _ * rotM b
  rw [← mul_assoc, ← mul_assoc, left, one_mul, mul_assoc, left, mul_one]

variable {z : Phase K} (hz : z.1 ∈ Round.band)
include hz

theorem velocity :
    Geod.vel g (phase a b z) = rot b (Geod.vel g z) := by
  simp only [Geod.vel, phase, H.metric a b hz, Matrix.mul_inv_rev, inv_tr, inv,
    ← rotM_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  rw [mul_assoc, mul_assoc, left, mul_one]

theorem pitch (s) : Round.pitch s g (phase a b z) = Round.pitch s g z := by
  rw [Round.Direct.pitch_eq, H.velocity a b hz, Round.Direct.pitch_eq]
  change Round.Direct.pitch s (shiftT _ _) _ = _
  rw [Round.Direct.pitch_shiftT, Round.Direct.pitch_rot]

theorem coords (s w) :
    Round.coords s g (phase a b z) (rot b w) = Round.coords s g z w := by
  rw [Round.Direct.coords_eq, H.velocity a b hz, Round.Direct.coords_eq]
  change Round.Direct.coords s (shiftT _ _) _ _ = _
  rw [Round.Direct.coords_shiftT, Round.Direct.coords_rot]

theorem pace : Round.pace g (phase a b z) = Round.pace g z := by
  rw [Round.pace, H.velocity a b hz]; rfl

theorem V (s) : Round.V s g (phase a b z) = Round.V s g z := by
  rw [Round.V, H.velocity a b hz, Round.V]
  simp only [phase, move, dr_shiftT, dr_rot, dot_rot]

theorem energy_eq : energy g (phase a b z) = energy g z := by
  rw [energy, H.velocity a b hz, energy, ← dot_rot b z.2]
  rfl

theorem seed {s} (seed : Round.Seed s g z) : Round.Seed s g (phase a b z) := by
  have r : Round.R s (phase a b z).1 = Round.R s z.1 := by
    simp only [phase, Round.R, srad_move]
  exact {
    pace := (H.pace a b hz).trans seed.pace
    null := (H.energy_eq a b hz).trans seed.null
    rad := by rw [r]; exact seed.rad
    vel := by rw [H.V a b hz]; exact seed.vel
    pitch := by rw [H.pitch a b hz]; exact seed.pitch
    good := by rw [Round.good, r]; exact seed.good
  }

end Invariant
end

section

/-- Momentum on a cross-section is preserved along a family of null rays. -/
theorem pull_family [ArcTheory] [ActionAPI]
    {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {g : Background K} {z : X → Phase K} {x : X} {t : K}
    (k : Action g (z x) t)
    (wide : HolAt (endpoint g) (z x, t)) (hz : HolAt z x)
    (null : ∀ᶠ y in nhdsZ x, energy g (z y) = 0)
    (hg : HolAt g (z x).1) (sym : (g (z x).1).IsSymm) (hd : (g (z x).1).det ≠ 0)
    (v : X) :
    (sail g (z x) t).2 ⬝ᵥ difZ (fun y => (sail g (z y) t).1) x v =
      (z x).2 ⬝ᵥ difZ (fun y => (z y).1) x v := by
  have e : difZ (fun y => (sail g (z y) t).1) x v =
      (Geod.move g (z x) (difZ z x v) t).1 :=
    (((hz.hasDifZ v).pair (.const t)).comp wide).fst.difZ
  obtain ⟨he, d⟩ := energy_deriv hg sym hd
  rw [e, k.pull, ← d, ← he.difZ_comp hz, difZ_congr null, difZ_const, mul_zero,
    add_zero, hz.difZ_fst]

end

section
variable [AxK.Theory]

theorem hol_rot' (p) : HolAt (Function.uncurry rot) p :=
  ⟨0, (hol_rot _).mono (fun _ h => ⟨High.fst h, trivial⟩)⟩

theorem hol_shift' (p) : HolAt (Function.uncurry shiftT) p :=
  ⟨0, hol_shiftT.mono (subset_univ _)⟩

variable [Request] [Design] [Block]
variable (f : Forge K) (i : Copy)

/-- Seed for trajectories after translation. -/
def start (l : Launch K) : Phase K :=
  phase (f.clock i l) (l 1) (f.top i (l 2))

/-- Regularity at label l for computations at launch. -/
structure LaunchOK (l : Launch K) : Prop where
  top : HolAt (f.top i) (l 2)
  lag : HolAt (f.lag i) (l 2)
  delay : difZ (f.lag i) (l 2) 1 = f.delay i (l 2)
  gain : (f.top i (l 2)).2 0 ≠ 0

variable [ArcTheory]

namespace LaunchOK
variable {f i} {l : Launch K} (k : LaunchOK f i l)
include k

omit [AxK.Theory] in
theorem hol_clock : HolAt (f.clock i) l :=
  (HolAt.id.apply 0).sub (k.lag.comp (f := fun x : Launch K => x 2) (HolAt.id.apply 2))

theorem hol : HolAt (start f i) l := by
  have t : HolAt (fun l : Launch K => f.top i (l 2)) l :=
    k.top.comp (f := fun x : Launch K => x 2) (HolAt.id.apply 2)
  have r := HolAt.id (x := l) |>.apply 1
  have a := (hol_rot' _).comp (r.pair t.fst)
  have b := (hol_rot' _).comp (r.pair t.snd)
  have c := (hol_shift' _).comp (k.hol_clock.pair a)
  exact c.pair b

omit [AxK.Theory] in
theorem dif_clock (v) :
    HasDifZ (f.clock i) l v (v 0 - v 2 * f.delay i (l 2)) := by
  rw [← k.delay, ← smul_eq_mul, ← k.lag.difZ_eq_smul]
  have p := HasDifZ.id (x := l) (v := v)
  exact (p.apply 0).sub ((p.apply 2).comp k.lag)

variable [ElemTheory]

omit [AxK.Theory] [Request] [Design] [Block] [ArcTheory] [ElemTheory] k in
private theorem cancel_delay (a b c x y g : K) (ne : g ≠ 0) :
    c*x + b*y + (a-c*(x/g))*g = g*(a+y/g*b) := by
  field_simp
  kring

/-- The lag adjustment of the clock cancels the meridional contribution. -/
theorem momentum (v) :
    (start f i l).2 ⬝ᵥ difZ (fun y => (start f i y).1) l v =
      (f.pendant i).gain (l 2) * (v 0 + (f.pendant i).cost (l 2) * v 1) := by
  have p := HasDifZ.id (x := l) (v := v)
  have pm := (p.apply 2).comp k.top.fst
  have e := (move_dif (k.dif_clock v) (p.apply 1) pm).difZ
  change difZ (fun y => (start f i y).1) l v = _ at e
  rw [e, spin_move, k.top.fst.difZ_eq_smul]
  simp only [start, phase, dotProduct_add, dotProduct_smul, dot_rot, smul_eq_mul]
  rw [← rot_dt (l 1), dot_rot, dotProduct_comm _ dt, West.dt_dot]
  exact cancel_delay _ _ _ _ _ _ k.gain

/-- Pull the momentum back to the reference chart. -/
theorem pull [ActionAPI]
    {t : K}
    (ac : Action f.g (start f i l) t)
    (wide : HolAt (endpoint f.g) (start f i l, t))
    (null : ∀ᶠ y in nhdsZ l, energy f.g (start f i y) = 0)
    (frame : Round.Frame f.S f.g (start f i l))
    (hit : ∀ᶠ y in nhdsZ l, sail f.g (start f i y) t = f.arc i y t)
    (hc : HolAt (f.chart i) (l, t)) (v : Launch K) :
    (f.arc i l t).2 ⬝ᵥ difZ (f.chart i) (l, t) (v, 0) =
      (f.pendant i).gain (l 2) * (v 0 + (f.pendant i).cost (l 2) * v 1) := by
  have he := of_eventually_nhdsZ hit
  rw [← k.momentum, ← pull_family ac wide k.hol null frame.hol_g frame.symm frame.regular,
    he, difZ_congr (g := fun y => f.chart i (y, t)) (hit.mono fun _ e => congrArg Prod.fst e)]
  exact congrArg (_ ⬝ᵥ ·) ((((HasDifZ.id (x := l) (v := v)).pair (.const t)).comp hc).difZ.symm)

end LaunchOK

section
variable [ElemTheory]

theorem SetUp.column {f : Forge K} {i : Copy} {l : Launch K} {t}
    (h : SetUp f i (l, t)) (iv : Invariant f.g)
    (hz : f.pos (f.bend i (l 2)) t ∈ Round.band) :
    f.column i l t =
      Round.coords f.S f.g (f.ray (f.bend i (l 2)) t) (SetUp.spanVec f i (l 2, t)) := by
  rw [Forge.column, h.span]
  exact iv.coords (f.clock i l) (l 1) hz _ _

end
end

section
open Geod.Round
variable {g : Background K} {z : Phase K} {s : K}

/-- Hinges become seeds too. -/
theorem hinge_seed (h : Frame s g z)
    (r : |Round.R s z.1| ≤ 30) (hv : |Round.V s g z| ≤ 29)
    (hp : |Round.pitch s g z| ≤ 0.9) (hg : good s z.1) :
    Seed s g (rescale (pace g z)⁻¹ z) := by
  have p : 0 < pace g z := lt_of_lt_of_le (by norm_num) h.pace.1
  have vel (a : K) : Geod.vel g (rescale a z) = a • Geod.vel g z := by
    simp only [Geod.vel, rescale, Matrix.mulVec_smul, smul_neg]
  refine ⟨?_, ?_, r, ?_, ?_, hg⟩
  · rw [pace, vel, Direct.T_smul]
    exact inv_mul_cancel₀ p.ne'
  · rw [energy, vel]
    have := h.null
    rw [energy] at this
    simp only [rescale, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_div_assoc,
      this, mul_zero]
  · rw [Round.V, vel, dotProduct_smul, smul_eq_mul, mul_div_assoc, ← div_eq_inv_mul,
      abs_div, abs_of_pos p, div_le_iff₀ p]
    exact hv.trans (by karith [h.pace.1])
  · rw [Direct.pitch_eq, vel, Direct.pitch_smul _ _ _ (inv_pos.mpr p)]
    rw [Direct.pitch_eq] at hp
    exact hp

end

/-! ### Column via launch derivatives -/

section

open Geod.Round
variable {s : K} {g : Background K} {z : Phase K}
variable (d μ : K)

/-- Value of `dn` on the time vector. -/
def drift (s : K) (x : K4) : KV 3 :=
  (-(s/3 * (1 / K.sqrt 27))) • axial (n s x)

private theorem dr_dt (x : K4) : dr x ⬝ᵥ dt = 0 := by
  rw [dotProduct_comm, West.dt_dot]; rfl

theorem dn_dt (s : K) (x : K4) : dn s x dt = drift s x := by
  have e : ∀ b, turn b (ksp dt) = 0 := by
    intro b
    have : (ksp dt : KV 3) = (0 : K) • ksp dt := by
      rw [zero_smul]
      funext i; fin_cases i <;> rfl
    rw [this, Direct.turn_smul, zero_smul]
  rw [dn, dr_dt, zero_smul, sub_zero, e, smul_zero, zero_sub, ← neg_smul]
  rfl

variable [ArcTheory]

theorem ang (h : Frame s g z) (v : K4) :
    coords s g z (μ⁻¹ • (v - d • dt)) 1 =
      (side s g z ⬝ᵥ difZ (n s) z.1 v - d * (side s g z ⬝ᵥ drift s z.1)) / μ := by
  change _ ⬝ᵥ dn s z.1 _ = _
  rw [← h.dn_eq, h.hol_n.difZ_dir_smul, h.hol_n.difZ_dir_sub, h.hol_n.difZ_dir_smul,
    dotProduct_smul, dotProduct_sub, dotProduct_smul, h.dn_eq, dn_dt, div_eq_inv_mul]
  rfl

variable [AxK.Theory]

omit [AxK.Theory] in
theorem T_hol (x) : HolAt T x :=
  (HolAt.id.apply 0).div (.const _) West.sqrt27

omit [AxK.Theory] [ArcTheory] in
theorem T_dif (x v) : difZ T x v = T v := by
  unfold T
  simp only [div_eq_mul_inv]
  have p := HasDifZ.id (x := x) (v := v)
  rw [((p.apply 0).mul (.const (K.sqrt 27)⁻¹)).difZ, mul_zero, add_zero]

omit [AxK.Theory] [ArcTheory] in
private theorem distributive (hs : s ≠ 0) (a b c d e μ : K) :
    (μ⁻¹*a - μ⁻¹*b/c*d)/e =
    (a/s - b/c*(d/s)) * (s/(e*μ)) := by
  field_simp

theorem rad (hs : s ≠ 0) (hx : 0 < srad z.1) (v : K4) :
    coords s g z (μ⁻¹ • (v - d • dt)) 0 =
      (difZ (Round.R s) z.1 v -
        (difZ T z.1 v - d / K.sqrt 27) / pace g z * Round.V s g z) *
      (s / (K.sqrt 3 * μ)) := by
  have e : T (v - d • dt) = T v - d/K.sqrt 27 := by
    unfold T
    rw [← sub_div]
    change (_ - d*1) / _ = _
    rw [mul_one]
  change (dr z.1 ⬝ᵥ (_ - (T _ / _) • _)) / _ = _
  rw [dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_smul, dr_dt,
    smul_zero, sub_zero, dotProduct_smul, Direct.T_smul, e, T_dif, West.R_dif _ hx, Round.V]
  exact distributive hs _ _ _ _ _ _

end
end Glint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
