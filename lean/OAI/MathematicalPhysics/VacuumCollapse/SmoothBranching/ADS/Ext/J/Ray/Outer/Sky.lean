module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Place
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI

/-!
# Preliminary angular localization: centering the sky

Single-point estimates. We pull the ray velocity into the undilated
moving chart. On the belt the glider velocity has a precise comparison
with the plane site flow, to better than price zero even in the dilated
units. Its metric dual has the corresponding comparison on transverse
columns of the site frame (sharp without any small fixed loss).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set Filter T.Glide
open scoped Matrix
local notation "Jac" => T.Glide.jac
variable [Zoom] [Request] [Design] [Forecast]

abbrev E (i : Fin 4) : X4 := Pi.single i 1

namespace Base
open scoped DPrice XPay

variable (s : Base)

def g (q : X4) := s.spine.gMoving s.p (s.y q)
def L (q : X4) := s.spine.vMoving s.p (s.y q)
def JacM (q : X4) := Jac s.move (s.y q)
def Fcov (q : X4) := s.g q *ᵥ s.L q

def vsky (z : Point) := (s.JacM z.1)⁻¹ *ᵥ s.w₀ z

variable {s} {q : X4} {z : Point}

theorem Belt.gdom (hq : s.Belt q) : (s.p, s.y q) ∈ s.spine.gdom :=
  s.highway.in_gdom hq.sleeve

theorem Belt.symm (hq : s.Belt q) : (s.g q).IsSymm := s.flown.symm hq.gdom
theorem Belt.row (hq : s.Belt q) : s.g q 2 = E 2 := s.flown.row hq.gdom

theorem Belt.g_price (hq : s.Belt q) : Price 0 (s.g q) :=
  price_matrix_iff.mpr (fun i j => ((s.flown.mild hq.gdom).two i j).val.price)

section
variable [ArcTheory]

theorem Belt.J_price (hq : s.Belt q) : Price (-(2*s.h)) (s.JacM q) :=
  s.highway.rate.price_jac hq.sleeve
theorem Belt.J_inv_price (hq : s.Belt q) : Price (-(5*s.h)) (s.JacM q)⁻¹ :=
  s.highway.price_inv hq.sleeve

theorem Belt.J_mul (hq : s.Belt q) : s.JacM q * (s.JacM q)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (s.highway.jac_info hq.sleeve).1.isUnit

theorem Belt.J_L (hq : s.Belt q) : s.JacM q *ᵥ s.L q = s.spine.vel q := by
  change s.JacM q *ᵥ ((s.JacM q)⁻¹ *ᵥ s.spine.vel (s.move (s.y q))) = _
  rw [hq.merge, Matrix.mulVec_mulVec, hq.J_mul, Matrix.one_mulVec]

theorem Band.J_sky (hz : s.Band z) : s.JacM z.1 *ᵥ s.vsky z = s.w₀ z := by
  rw [vsky, Matrix.mulVec_mulVec, hz.belt.J_mul, Matrix.one_mulVec]

theorem Belt.g_pair (hq : s.Belt q) (x y : X4) :
    pair (s.g q) x y = pair (s.spine.g q) (s.JacM q *ᵥ x) (s.JacM q *ᵥ y) := by
  have g : s.g q = (s.JacM q)ᵀ * s.spine.g (s.move (s.y q)) * s.JacM q :=
    s.highway.metric hq.sleeve
  rw [g, hq.merge, Jacobian.pair_conj]

theorem Belt.L_null (hq : s.Belt q) : s.L q ⬝ᵥ s.Fcov q = 0 := by
  change pair (s.g q) _ _ = _
  rw [hq.g_pair, hq.J_L]
  exact s.reg.null hq.heading.band

theorem Band.v_null (hz : s.Band z) : pair (s.g z.1) (s.vsky z) (s.vsky z) = 0 := by
  rw [hz.belt.g_pair, hz.J_sky]
  exact hz.air.null

private theorem Belt.J_col (hq : s.Belt q) (e r : X4) (e₂ : e 2 = 0) (e₃ : e 3 = 0)
    (h : ∀ t : K, s.spine.moving s.p (t • e) = t • r) :
    s.JacM q *ᵥ e = r := by
  unfold JacM move
  rw [jac_mulVec (s.highway.rate.atZ hq.sleeve)]
  apply HasDifZ.difZ
  intro p; refine ⟨0, fun t _ ht => ?_⟩
  have h₂ : (t • e) 2 = 0 := by simp [e₂]
  have h₃ : Turn ((t • e) 3) := by simpa only [Pi.smul_apply, e₃, smul_zero] using zero_turn
  rw [s.highway.shift_eq hq.sleeve h₂ h₃, add_sub_cancel_left, h,
    smul_smul, inv_mul_cancel₀ ht, one_smul, sub_self]
  exact .zero

theorem Belt.JY (hq : s.Belt q) :
    s.JacM q *ᵥ E 0 = ![s.spine.ct s.p, s.spine.cz s.p, 0, 0] := by
  refine hq.J_col _ _ rfl rfl fun t => ?_
  rw [Spine.moving_eq]
  ext i; fin_cases i <;> simp [E, mul_comm]

theorem Belt.JU (hq : s.Belt q) : s.JacM q *ᵥ E 1 = Pi.single 1 s.ulen := by
  refine hq.J_col _ _ rfl rfl fun t => ?_
  rw [Spine.moving_eq]
  ext i; fin_cases i <;> simp [E, ulen, mul_comm]

theorem Belt.FU (hq : s.Belt q) : s.Fcov q 1 = s.σ q := by
  have h := hq.g_pair (E 1) (s.L q)
  rw [hq.JU, hq.J_L, pair, pair, single_dotProduct, single_dotProduct, one_mul] at h
  exact h

theorem Band.pair_sky (hz : s.Band z) (x : X4) :
    pair (s.g z.1) x (s.vsky z) =
      s.ρ' z * ((s.JacM z.1 *ᵥ x) ⬝ᵥ down s.spine z) := by
  rw [hz.belt.g_pair, hz.J_sky, w₀, pair, Matrix.mulVec_smul, hz.optical.mul, dotProduct_smul]
  rfl

theorem Band.vU (hz : s.Band z) : pair (s.g z.1) (E 1) (s.vsky z) =
    s.ρ' z * (s.ulen * z.2 0) := by
  rw [hz.pair_sky, hz.belt.JU, single_dotProduct]; rfl

theorem Band.vL (hz : s.Band z) :
    s.vsky z ⬝ᵥ s.Fcov z.1 = (s.jet z * s.α^2) * s.σ z.1 := by
  change pair (s.g z.1) _ _ = _
  rw [hz.belt.g_pair, hz.belt.J_L, hz.J_sky, jet,
    div_mul_cancel₀ _ (pow_ne_zero _ s.α_ne), beam, mul_right_comm,
    inv_mul_cancel₀ hz.air.fog.σ_exact.ne_zero, one_mul]

end

/-! ## Taylor on the belt -/

variable (s)

def reset (q : X4) : X4 := s.y q - s.y q 2 • E 2

theorem reset_two (q : X4) : s.reset q 2 = 0 := by simp [reset, E]
theorem reset_three (q : X4) : s.reset q 3 = s.y q 3 := by simp [reset, E]
theorem reset_sleeve (q : X4) : s.reset q ∈ sleeve s.h := by
  change High _ (s.reset q 2)
  rw [reset_two]; exact .zero

theorem along (q : X4) : s.spine.Along s.p (s.reset q) :=
  s.flown.along s.quiet (s.reset_two q)

theorem axis (q : X4) : s.spine.Axis s.p (s.reset q) :=
  s.flown.axis s.highway.near (s.reset_two q)

theorem g_move_rate : Rate s.h (sleeve s.h) (s.spine.gMoving s.p) :=
  s.flown.metric.slice s.p (fun _ => s.highway.in_gdom)
theorem v_move_rate : Rate s.h (sleeve s.h) (s.spine.vMoving s.p) :=
  s.flown.velocity.slice s.p (fun _ => s.highway.in_gdom)

variable {s}

theorem Belt.reset_price (hq : s.Belt q) :
    Price (s.A₀ - s.B₀) (s.y q - s.reset q) := by
  rw [reset, sub_sub_cancel]
  exact (hq.y.price.smul (price_single _ Price.one)).mono (add_zero _).ge

theorem Belt.reset_disc (hq : s.Belt q) : s.y q ∈ disc s.h (s.reset q) :=
  hq.reset_price.high (by xpay s.wt [])

variable [ArcTheory]

theorem Belt.g_axis (hq : s.Belt q) :
    Price (s.fy 0.48) (s.g q - s.spine.gMoving s.p (s.reset q)) :=
  (s.g_move_rate.price_diff (s.reset_sleeve _) hq.reset_price
    (by xpay s.wt [])).mono (by xpay s.wt [])

theorem Belt.L_axis (hq : s.Belt q) :
    Price (s.fy 0.48) (s.L q - E 3) := by
  have h := s.v_move_rate.price_diff (s.reset_sleeve _) hq.reset_price (by xpay s.wt [])
  rw [(s.along q).vel] at h
  exact h.mono (by xpay s.wt [])

private theorem Belt.first (hq : s.Belt q) {f : X4 → K} (hf : Rate s.h (J.sleeve s.h) f) :
    Price (s.fy 0.95) (f (s.y q) - f (s.reset q) - s.y q 2 * difZ f (s.reset q) (E 2)) := by
  let a := s.reset_sleeve q
  have h := (hf.hol _ a).price_sub_difZ_disc (hf.val _ a) hq.reset_disc hq.reset_price
  have e : s.y q - s.reset q = s.y q 2 • E 2 := sub_sub_cancel _ _
  rw [e, (hf.atZ a).difZ_dir_smul] at h
  exact h.mono (by xpay s.wt [])

private theorem Belt.second (hq : s.Belt q) {f : X4 → K} (hf : Rate s.h (J.sleeve s.h) f) :
    Price (s.fy 1.45) (f (s.y q) - f (s.reset q) - s.y q 2 * difZ f (s.reset q) (E 2) -
      2⁻¹ * (s.y q 2 * (s.y q 2 * difZ (fun r => difZ f r (E 2)) (s.reset q) (E 2)))) := by
  let a := s.reset_sleeve q
  have h := (hf.hol _ a).price_sub_difZ2_disc (hf.val _ a) hq.reset_disc hq.reset_price
  have e : s.y q - s.reset q = s.y q 2 • E 2 := sub_sub_cancel _ _
  let g := hf.atZ a
  rw [e, g.difZ_dir_smul, (g.holAt_difZ_const _).difZ_dir_smul,
    difZ_congr (g.eventually.mono (fun _ gy => gy.difZ_dir_smul _ _)) (E 2),
    (g.holAt_difZ_const _).difZ_const_smul] at h
  exact h.mono (by xpay s.wt [])

variable (s)

/-- Plane site displacement (here in *undilated* moving units). -/
def off (q : X4) := s.y q 2 / s.ξ (s.y q 3)

/-- Components of the last column of the site frame on the site axis. -/
def colY (q : X4) := s.off q * difZ s.W (s.y q 3) 1
def colX (q : X4) := s.off q * difZ s.ξ (s.y q 3) 1
def bend (t : K) := difZ (fun x => difZ s.ξ x 1 * s.ξ x + s.W x) t 1
def colU (q : X4) := -(s.off q)^2 / 2 * s.bend (s.y q 3)

variable {s}

theorem Belt.L_price (hq : s.Belt q) : Price 0 (s.L q) := by
  rw [← sub_add_cancel (s.L q) (E 3)]
  exact (hq.L_axis.mono (by xpay s.wt [])).add (price_single _ Price.one)

theorem Belt.L_last_diff (hq : s.Belt q) : Price (s.fy 0.48) (s.L q 3 - 1) :=
  hq.L_axis.apply 3

theorem Belt.L_last (hq : s.Belt q) : ExactPrice 0 (s.L q 3) := by
  dprice s.wt [hq.L_last_diff]

theorem Belt.L_Y (hq : s.Belt q) :
    Price (s.fy 0.95) (s.L q 0 - s.colY q) := by
  have h := hq.first (s.v_move_rate.apply 0)
  rw [(s.along q).vel, (s.along q).dn_y, reset_three,
    show (Pi.single 3 1 : X4) 0 = 0 from rfl, sub_zero] at h
  rw [colY, off, s.plane_eq, div_mul_eq_mul_div, mul_div_assoc]
  exact h

theorem Belt.L_X (hq : s.Belt q) :
    Price (s.fy 0.95) (s.L q 2 - s.colX q) := by
  have h := hq.first (s.v_move_rate.apply 2)
  rw [(s.along q).vel, (s.along q).dn_n, reset_three,
    show (Pi.single 3 1 : X4) 2 = 0 from rfl, sub_zero] at h
  rw [colX, off, s.plane_eq, div_mul_eq_mul_div, mul_div_assoc]
  exact h

theorem Belt.L_U (hq : s.Belt q) :
    Price (s.fy 1.45) (s.L q 1 - s.colU q) := by
  have h := hq.second (s.v_move_rate.apply 1)
  rw [(s.along q).vel, (s.along q).dn_u, (s.along q).d2_u,
    reset_three, show (Pi.single 3 1 : X4) 1 = 0 from rfl,
    mul_zero, sub_zero, sub_zero] at h
  have k : s.colU q = 2⁻¹ * (s.y q 2 * (s.y q 2 *
      (-s.bend (s.y q 3) / s.ξ (s.y q 3)^2))) := by
    rw [colU, off, div_pow]; ring
  rw [k, bend, s.plane_eq]
  exact h

theorem Belt.gYY (hq : s.Belt q) :
    Price (s.fy 0.48) (s.g q 0 0 - s.A (s.y q 3)^2) := by
  have e : Price (s.fy 0.48) (s.g q 0 0 - s.spine.gMoving s.p (s.reset q) 0 0) :=
    price_matrix_iff.mp hq.g_axis _ _
  rw [(s.axis q).yy, reset_three] at e
  rw [s.plane_eq]; exact e

theorem Belt.gYs (hq : s.Belt q) :
    Price (s.fy 0.95) (s.g q 0 3 - s.y q 2 * s.B (s.y q 3)) := by
  have h := hq.first (s.g_move_rate.entry 0 3)
  rw [(s.axis q).ys, (s.axis q).dn_ys, reset_three, sub_zero] at h
  rw [s.plane_eq]; exact h

omit [ArcTheory] in
theorem Belt.gYX (hq : s.Belt q) : s.g q 0 2 = 0 :=
  (hq.symm.apply 2 0).trans (congrFun hq.row _)

omit [ArcTheory] in
theorem Belt.FX_eq (hq : s.Belt q) : s.Fcov q 2 = s.L q 2 := by
  change s.g q 2 ⬝ᵥ s.L q = _
  rw [hq.row, single_dotProduct, one_mul]

theorem Belt.σ_tight (hq : s.Belt q) : Price (s.fy 0.48) (s.σ q - 1) :=
  (σ_diff (High.price hq) (by xpay s.wt [])).mono (by xpay s.wt [])

variable [PlaneTheory]
variable (s)

theorem bend_formula (t : K) : s.bend t =
    (s.f t - s.k t * s.ξ t) * s.ξ t + (difZ s.ξ t 1)^2 + difZ s.W t 1 := by
  have x := s.plane.ξ_reg.holAt t
  have d := x.holAt_difZ_const 1
  have w : HolAt s.W t := ⟨_, s.plane.calculus.W_uniform.hol t⟩
  rw [bend, (d.mul x).difZ_add w, d.difZ_mul x,
    eq_sub_of_add_eq (s.plane.center t), pow_two]

section
omit [ArcTheory]

theorem ξ_exact (t : K) : ExactPrice 0 (s.ξ t) := (s.plane.bounds.ξ_unit t).exactPrice
theorem ξ_dif (t : K) : Price 0 (difZ s.ξ t 1) := (s.plane.bounds.ξ.dif t).price
theorem A_exact (t : K) : ExactPrice 0 (s.A t) := (s.plane.bounds.A_unit t).exactPrice
theorem B_price (t : K) : Price 0 (s.B t) := (s.plane.bounds.B.value t).price

theorem W_dif (t : K) : Price 0 (difZ s.W t 1) := by
  rw [s.plane.calculus.W_dif]
  ezprice [s.A_exact t, (s.plane.bounds.f.value t).price, s.ξ_exact t]

end

theorem bend_price (t : K) : Price 0 (s.bend t) := by
  rw [s.bend_formula]
  ezprice [(s.plane.bounds.f.value t).price, (s.plane.bounds.k.value t).price,
    s.ξ_exact t, s.ξ_dif t, s.W_dif t]

omit [ArcTheory] in
theorem off_mul (q : X4) : s.off q * s.ξ (s.y q 3) = s.y q 2 :=
  div_mul_cancel₀ _ (s.ξ_exact _).ne_zero

variable {s}

section
omit [ArcTheory]

theorem Belt.offset (hq : s.Belt q) :
    Price (s.A₀ - s.B₀) (s.off q) :=
  (hq.y.price.div (s.ξ_exact _).low).mono (sub_zero _).ge

theorem Belt.off_small (hq : s.Belt q) : Price (s.fy 0.48) (s.off q) :=
  hq.offset.mono (by xpay s.wt [])

theorem Belt.cY (hq : s.Belt q) : Price (s.fy 0.48) (s.colY q) :=
  (hq.off_small.mul (s.W_dif _)).mono (add_zero _).ge
theorem Belt.cX (hq : s.Belt q) : Price (s.fy 0.48) (s.colX q) :=
  (hq.off_small.mul (s.ξ_dif _)).mono (add_zero _).ge

private theorem plane_y (s : Base) (q : X4) :
    s.A (s.y q 3)^2 * s.colY q + s.y q 2 * s.B (s.y q 3) = s.off q := by
  have h := (s.A_exact (s.y q 3)).ne_zero
  rw [colY, s.plane.calculus.W_dif, Plane.f, ← s.off_mul]
  field_simp
  ring

end

theorem Belt.cU (hq : s.Belt q) : Price (s.fy 0.95) (s.colU q) := by
  rw [colU]
  dprice s.wt [hq.off_small, s.bend_price (s.y q 3)]

theorem Belt.L_U_price (hq : s.Belt q) : Price (s.fy 0.95) (s.L q 1) := by
  dprice s.wt [hq.L_U, hq.cU]

/-- Sharp co-centering for the two off-axis pairings, undilated. -/
theorem Belt.FY (hq : s.Belt q) :
    Price (s.fy 0.9) (s.Fcov q 0 - s.off q * s.σ q) := by
  have a : Price (s.fy 0.95)
      (s.g q 0 0 * s.L q 0 - s.A (s.y q 3)^2 * s.colY q) := by
    dprice s.wt [hq.gYY, hq.cY, hq.L_Y, price_matrix_iff.mp hq.g_price 0 0]
  have b := (price_matrix_iff.mp hq.g_price 0 1).mul hq.L_U_price
  have c : Price (s.fy 0.95)
      (s.g q 0 3 * s.L q 3 - (s.y q 2 * s.B (s.y q 3)) * 1) := by
    dprice s.wt [hq.gYs, hq.L_last_diff, hq.y, s.B_price (s.y q 3)]
  rw [mul_one] at c
  have h := (a.add (b.mono (zero_add _).ge)).add c
  rw [sub_add_eq_add_sub, sub_add_sub_comm, plane_y] at h
  rw [show s.Fcov q 0 - s.off q * s.σ q =
      s.Fcov q 0 - s.off q - s.off q * (s.σ q - 1) by ring]
  refine Price.sub ?_ ((hq.off_small.mul hq.σ_tight).mono (by xpay s.wt []))
  rw [Fcov, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hq.gYX, zero_mul, add_zero]
  exact h.mono (by xpay s.wt [])

theorem Belt.FX (hq : s.Belt q) :
    Price (s.fy 0.9) (s.Fcov q 2 - s.colX q * s.σ q) := by
  rw [hq.FX_eq]
  have e : Price (s.fy 0.9) (s.colX q * s.σ q - s.colX q) := by
    rw [← mul_sub_one]
    exact (hq.cX.mul hq.σ_tight).mono (by xpay s.wt [])
  rw [← sub_sub_sub_cancel_right _ _ (s.colX q)]
  exact (hq.L_X.mono (by xpay s.wt [])).sub e

theorem Belt.FY_price (hq : s.Belt q) : Price (s.fy 0.48) (s.Fcov q 0) := by
  dprice s.wt [hq.FY, hq.off_small, hq.fog.σ_exact]
theorem Belt.FX_price (hq : s.Belt q) : Price (s.fy 0.48) (s.Fcov q 2) := by
  dprice s.wt [hq.FX, hq.cX, hq.fog.σ_exact]

/-! ## Returning to site coordinates -/

variable (s)

/-- Center and basis in undilated units. -/
def hub (q : X4) := s.site (-s.off q) (s.y q)
def basis (q : X4) := s.siteMatrix (s.off q) (s.hub q)

omit [ArcTheory] in
theorem hub_two (q : X4) : s.hub q 2 = 0 := by
  change s.y q 2 + -s.off q * s.ξ (s.y q 3) = 0
  rw [neg_mul, off_mul, add_neg_cancel]

private theorem basis_eq (q : X4) :
    s.basis q =
      !![1, 0, 0, s.colY q;
         -s.off q, 1, -s.colX q, s.colU q;
         0, 0, 1, s.colX q;
         0, 0, 0, 1] := by
  simp only [basis, Plane.siteMatrix, s.hub_two,
    show s.hub q 3 = s.y q 3 from rfl, colY, colX, colU,
    bend_formula, s.plane.calculus.W_dif]
  rw [mul_zero, zero_sub, neg_mul, neg_div, neg_mul]

def Can (q : X4) (P : ℝ) (v : X4) : Prop :=
  ∃ x, Price P x ∧ s.basis q *ᵥ dil s.α x = v

variable {s}

private theorem can {q v : X4} {P : ℝ} {x y u : K}
    (hy : v 0 - s.colY q * v 3 = y)
    (hx : v 2 - s.colX q * v 3 = x)
    (hu : v 1 - s.colU q * v 3 + s.off q * y + s.colX q * x = u)
    (py : Price (s.A₀ + P) y) (px : Price (s.A₀ + P) x)
    (pu : Price (2*s.A₀ + P) u) (ps : Price P (v 3)) :
    s.Can q P v := by
  refine ⟨![y/s.α, u/s.α^2, x/s.α, v 3], price_pi_iff.mpr ?_, ?_⟩
  · apply Plane.byFour
    · exact (py.div s.α_exact.low).mono (by linarith only)
    · exact (pu.div (s.α_exact.low.pow 2)).mono (by norm_num)
    · exact (px.div s.α_exact.low).mono (by linarith only)
    · exact ps
  · rw [s.basis_eq]
    apply funext
    apply Plane.byFour <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        dil, dilWeight, Plane.getFour, mul_div_cancel₀ _ s.α_ne,
        mul_div_cancel₀ _ (pow_ne_zero 2 s.α_ne), one_mul, zero_mul,
        zero_add, add_zero]
    · rw [← hy, sub_add_cancel]
    · rw [← hu]; ring
    · rw [← hx, sub_add_cancel]

theorem Belt.can_L (hq : s.Belt q) : s.Can q 0 (s.L q) := by
  have y : Price (s.fy 0.9) (s.L q 0 - s.colY q * s.L q 3) := by
    rw [show s.L q 0 - s.colY q * s.L q 3 = s.L q 0 - s.colY q -
      s.colY q * (s.L q 3 - 1) by ring]
    dprice s.wt [hq.L_Y, hq.cY, hq.L_last_diff]
  have x : Price (s.fy 0.9) (s.L q 2 - s.colX q * s.L q 3) := by
    rw [show s.L q 2 - s.colX q * s.L q 3 = s.L q 2 - s.colX q -
      s.colX q * (s.L q 3 - 1) by ring]
    dprice s.wt [hq.L_X, hq.cX, hq.L_last_diff]
  have u : Price (s.fy 1.4) (s.L q 1 - s.colU q * s.L q 3) := by
    rw [show s.L q 1 - s.colU q * s.L q 3 = s.L q 1 - s.colU q -
      s.colU q * (s.L q 3 - 1) by ring]
    dprice s.wt [hq.L_U, hq.cU, hq.L_last_diff]
  refine can rfl rfl rfl (y.mono (by xpay s.wt [])) (x.mono (by xpay s.wt []))
    ?_ hq.L_last.price
  dprice s.wt [u, x, y, hq.off_small, hq.cX]

theorem Belt.can_rest (hq : s.Belt q) {e : X4} {j : K} {p : ℝ}
    (hs : e 3 = 0) (hl : e ⬝ᵥ s.Fcov q = j * s.σ q) (he : Price (s.A₀ + p) e) :
    s.Can q p (e - j • E 1) := by
  refine can (y := e 0) (x := e 2) (u := e 1 - j + s.off q * e 0 + s.colX q * e 2)
    (by simp [hs, E]) (by simp [hs, E]) (by simp [hs, E]) (he.apply 0) (he.apply 2)
    ?_ (by simp only [Pi.sub_apply, Pi.smul_apply, hs, show E 1 3 = 0 by rfl,
      smul_zero, sub_self]; exact .zero)
  rw [dotProduct, Fin.sum_univ_four, hs, zero_mul, add_zero, hq.FU] at hl
  rw [show e 1 - j + s.off q * e 0 + s.colX q * e 2 =
      -(e 0 * (s.Fcov q 0 - s.off q * s.σ q) +
        e 2 * (s.Fcov q 2 - s.colX q * s.σ q)) / s.σ q by
    rw [eq_div_iff hq.fog.σ_pos.ne']; linear_combination hl]
  exact ((((he.apply 0).mul hq.FY).add ((he.apply 2).mul hq.FX)).neg.div
    hq.fog.σ_exact.low).mono (by eprice [s.wt])

omit [ArcTheory] [PlaneTheory] in
theorem Can.mix {v w : X4} {p : ℝ} {c : K} (hv : s.Can q p v)
    (hw : s.Can q 0 w) (hc : Price p c) :
    s.Can q p (v + c • w) := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, rfl⟩ := hw
  refine ⟨x + c • y, hx.add ((hc.smul hy).mono (add_zero _).ge), ?_⟩
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]; congr 1
  funext i; simp only [dil, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-! ## Angular estimate

The null identity and screen positivity. -/

private theorem Belt.improve (hq : s.Belt q) {e : X4} {u : ℝ} (he : Price u e)
    (hs : e 3 = 0) (hl : High u (e ⬝ᵥ s.Fcov q))
    (h : High (2*u) (pair (s.g q) e e)) : High u e := by
  have fy : High 0 (s.Fcov q 0) := hq.FY_price.high (by xpay s.wt [])
  have fx : High 0 (s.Fcov q 2) := hq.FX_price.high (by xpay s.wt [])
  have d : High u (e 1) := by
    rw [dotProduct, Fin.sum_univ_four, hs, zero_mul, add_zero, hq.FU] at hl
    zprice [hl, hq.fog.σ_exact, fx, fy, he.apply 0, he.apply 2]
  have ge := (hq.g_price.mulVec he).mono (zero_add _).ge
  have err : High u ((s.g q *ᵥ e) 0 - s.A (s.y q 3)^2 * e 0) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hs, mul_zero, add_zero,
      hq.gYX, zero_mul, add_zero, add_sub_right_comm, ← sub_mul]
    exact (((hq.gYY.high (show 0 < s.fy 0.48 by xpay s.wt [])).mul_price (he.apply 0)).add
      ((price_matrix_iff.mp hq.g_price 0 1).mul_high d)).mono (zero_add _).ge
  have screen : High (u+u) ((s.A (s.y q 3) * e 0)^2 + (e 2)^2) := by
    have r : (s.g q *ᵥ e) 2 = e 2 := by
      rw [Matrix.mulVec, hq.row, single_dotProduct, one_mul]
    rw [two_mul, pair, dotProduct, Fin.sum_univ_four, hs, zero_mul, add_zero, r] at h
    have a := (h.sub (d.mul_price (ge.apply 1))).sub ((he.apply 0).mul_high err)
    convert a using 1
    ring
  have xy : High u (e 0) ∧ High u (e 2) := by
    zprice +sign [screen, s.A_exact (s.y q 3)]
  exact high_pi_iff.mpr (Plane.byFour xy.1 d xy.2 (by rw [hs]; exact .zero))

variable (s)
def rat (z : Point) := s.vsky z 3 / s.L z.1 3
def gapVec (z : Point) := s.vsky z - s.rat z • s.L z.1

variable {s}

section
omit [PlaneTheory]

theorem Band.v_price (hz : s.Band z) : Price (-(6*s.gas)) (s.vsky z) :=
  (hz.belt.J_inv_price.mulVec (s.w₀_rate.price hz.air)).mono (by xpay s.wt [])

theorem Band.rat_price (hz : s.Band z) : Price (-(6*s.gas)) (s.rat z) :=
  ((hz.v_price.apply 3).div hz.belt.L_last.low).mono (sub_zero _).ge

theorem Band.gap_price (hz : s.Band z) : Price (-(6*s.gas)) (s.gapVec z) :=
  hz.v_price.sub ((hz.rat_price.smul hz.belt.L_price).mono (add_zero _).ge)

theorem Band.gap_last (hz : s.Band z) : s.gapVec z 3 = 0 := by
  rw [gapVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rat,
    div_mul_cancel₀ _ hz.belt.L_last.ne_zero, sub_self]

theorem Band.gap_pair (hz : s.Band z) :
    s.gapVec z ⬝ᵥ s.Fcov z.1 = (s.jet z * s.α^2) * s.σ z.1 := by
  rw [gapVec, sub_dotProduct, smul_dotProduct, hz.belt.L_null, smul_zero, sub_zero, hz.vL]

theorem Band.gap_old (hz : s.Band z) : s.JacM z.1 *ᵥ s.gapVec z =
    s.w₀ z - s.rat z • s.spine.vel z.1 := by
  rw [gapVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hz.J_sky, hz.belt.J_L]

theorem Band.gap_null (hz : s.Band z) :
    pair (s.g z.1) (s.gapVec z) (s.gapVec z) =
      -(2 * s.rat z * (s.gapVec z ⬝ᵥ s.Fcov z.1)) := by
  have h := Jacobian.pair_swap hz.belt.symm (s.L z.1) (s.vsky z)
  have n := hz.v_null
  have l := hz.belt.L_null
  unfold pair at n h
  unfold Fcov at l ⊢
  simp only [pair, gapVec, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, n, l, h, smul_eq_mul]
  ring

theorem Band.rat_diff (hz : s.Band z) {p} (he : Price p (s.gapVec z)) :
    Price (p - s.gas) (1 - s.rat z) := by
  have h := (hz.belt.J_price.mulVec he).apply 0
  rw [hz.gap_old, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz.air.w₀_tick] at h
  have h' : Price (-(2*s.h) + p) ((1-s.rat z) * s.tick z.1) := by
    rw [sub_mul, one_mul]; exact h
  rw [← mul_div_cancel_right₀ (1-s.rat z) hz.air.fog.tick.pos.ne']
  exact (h'.div hz.air.fog.tick.priceLow).mono (by eprice [s.wt])

end

structure InView (s : Base) (z : Point) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  le : R ≤ s.A₀ - s.ny 0.15
  jet : Price (-2*R) (s.jet z)

variable {R : ℝ}

theorem Band.gap_sharp (hz : s.Band z) (hv : s.InView z R) :
    Price (s.A₀ - R) (s.gapVec z) := by
  have d : Price (2*(s.A₀ - R)) (s.gapVec z ⬝ᵥ s.Fcov z.1) := by
    rw [hz.gap_pair]
    exact ((hv.jet.mul (s.α_exact.price.pow 2)).mul hz.belt.fog.σ_exact.price).mono
      (by norm_num; linarith only)
  let p := s.A₀ - R
  have gp : s.gas < p := by unfold p; xpay s.wt [And.intro hv.nonneg hv.le]
  by_contra he
  have ne : s.gapVec z ≠ 0 := fun h => he (h.symm ▸ Price.zero)
  obtain ⟨u, eu⟩ := exists_exact ne
  have lt : u < p := lt_of_not_ge fun h => he (eu.price.mono h)
  have rat : Price (u - p) (s.rat z) := by
    rw [← sub_sub_cancel 1 (s.rat z)]
    exact (Price.one.mono (sub_nonpos.mpr lt.le)).sub
      ((hz.rat_diff eu.price).mono (sub_le_sub_left gp.le _))
  have k : High u (s.gapVec z) := by
    refine hz.belt.improve eu.price hz.gap_last
      (d.high (by linarith only [s.gas_nonneg, gp, lt])) ?_
    rw [hz.gap_null]
    have two : Price 0 (2:K) := by dprice []
    exact (((two.mul rat).mul d).high (by linarith only [lt])).neg
  zprice [eu, k]

theorem Band.rat_close (hz : s.Band z) (hv : s.InView z R) :
    High 0 (1 - s.rat z) :=
  (hz.rat_diff (hz.gap_sharp hv)).high (by xpay s.wt [And.intro hv.nonneg hv.le])

theorem Band.rat_sharp (hz : s.Band z) (hv : s.InView z R) :
    ExactPrice 0 (s.rat z) := by
  zprice [hz.rat_close hv]

/-! ## Two consequences: shear size and pitch matching -/

variable (s)

def cov (z : Point) := s.g z.1 *ᵥ s.vsky z

def slip (z : Point) := wind s.spine z - z.2 0 • wind s.spine (z.1, gl s.spine z.1)

variable {s}

section
omit [PlaneTheory]

omit [ArcTheory] in
theorem Band.cov_gap (hz : s.Band z) {p} (he : Price p (s.gapVec z)) (i) :
    Price p (s.cov z i - s.rat z * s.Fcov z.1 i) := by
  have h := (hz.belt.g_price.mulVec he).apply i
  rw [zero_add, gapVec, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
  exact h

theorem Band.cov_U (hz : s.Band z) :
    s.cov z 1 = s.ρ' z * (s.ulen * z.2 0) := by
  have h := hz.vU
  rw [pair, single_dotProduct, one_mul] at h
  exact h

theorem Band.cov_Y (hz : s.Band z) :
    s.cov z 0 = s.ρ' z *
      (s.spine.ct s.p * (-pil s.spine z) + s.spine.cz s.p * z.2 0) := by
  have h := hz.pair_sky (E 0)
  rw [pair, single_dotProduct, one_mul, hz.belt.JY, dotProduct, Fin.sum_univ_four] at h
  simp only [Plane.getFour, zero_mul, add_zero] at h
  exact h

theorem Band.slip_price (hz : s.Band z) {p} (he : Price p (s.gapVec z)) :
    Price (p - 4*s.gas) (s.slip z) := by
  let r := s.cov z 1 / s.σ z.1
  have d : Price p (s.rat z - r) := by
    dsimp only [r]
    rw [← neg_sub, div_sub' hz.belt.fog.σ_exact.ne_zero, mul_comm (s.σ _)]
    have h := hz.cov_gap he 1
    rw [hz.belt.FU] at h
    exact (h.div hz.belt.fog.σ_exact.low).neg.mono (sub_zero _).ge
  have e : r = (s.ρ' z * z.2 0) * s.spine.cu (z.1 2) := by
    dsimp only [r]
    rw [hz.cov_U, div_eq_iff hz.belt.fog.σ_exact.ne_zero,
      ← hz.belt.fog.σ_mul_cu]
    ring
  have vel := s.vel_rate.price hz.belt.fog
  have h : Price (-(2*s.h)+p) (s.ρ' z • s.slip z) := by
    have add : Price (-(2*s.h)+p) ((s.rat z-r) • s.spine.vel z.1) :=
      (d.smul vel).mono (by linarith only [s.h_nonneg])
    have k := (hz.belt.J_price.mulVec he).add add
    rw [hz.gap_old, sub_smul, ← add_sub_assoc, sub_add_cancel, e] at k
    rw [slip, hz.belt.heading.wind_eq, smul_sub, ← smul_assoc,
      ← smul_assoc, smul_eq_mul, smul_eq_mul]
    exact k
  rw [← inv_smul_smul₀ hz.air.ρ'_pos.ne' (s.slip z)]
  exact (hz.air.ρ'_low.inv.smul h).mono (by eprice [s.wt])

theorem Band.shear_price (hz : s.Band z) {p} (he : Price p (s.gapVec z)) :
    Price (p - s.A₀ - 5*s.gas) (s.shear z) := by
  have h := (s.g_rate.price hz.belt.fog).mulVec (hz.slip_price he)
  rw [slip, Matrix.mulVec_sub, Matrix.mulVec_smul, hz.optical.mul, hz.belt.fog.optical.mul] at h
  have n : Price (-s.h + (p - 4*s.gas)) (z.2 - z.2 0 • gl s.spine z.1) := by
    refine price_pi_iff.mpr ?_
    intro i
    fin_cases i
    · exact h.apply 1
    · exact h.apply 2
    · exact h.apply 3
  exact (s.α_exact.low.inv.smul n).mono (by eprice [s.wt])

end

theorem Band.cov_U_close (hz : s.Band z) (hv : s.InView z R) :
    High 0 (s.cov z 1 - 1) := by
  have near := (hz.cov_gap (hz.gap_sharp hv) 1).high
    (show 0 < s.A₀ - R by xpay s.wt [And.intro hv.nonneg hv.le])
  rw [hz.belt.FU] at near
  have rat := (hz.rat_close hv).mul_price hz.belt.fog.σ_exact.price
  rw [sub_mul, one_mul, zero_add] at rat
  simpa only [sub_sub_sub_cancel_right, sub_add_sub_cancel] using
    (near.sub rat).add hz.belt.fog.σ_high

theorem Band.cov_U_exact (hz : s.Band z) (hv : s.InView z R) :
    ExactPrice 0 (s.cov z 1) := by
  zprice [hz.cov_U_close hv]

theorem Band.aim (hz : s.Band z) (hv : s.InView z R) : s.Aim z R where
  nonneg := hv.nonneg
  le := hv.le
  pos := by
    have h : 0 < s.cov z 1 := by zprice +sign [hz.cov_U_close hv]
    rw [hz.cov_U] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h hz.air.ρ'_pos.le) s.ulen_pos.le
  low := by
    have h := hz.cov_U_exact hv
    rw [hz.cov_U] at h
    ezprice [s.wt, h, s.ρ'_rate.price hz.air, s.ulen_price]
  shear := (hz.shear_price (hz.gap_sharp hv)).mono (by eprice [s.wt])

/-- Matching the physical frequency pitch to the actual centered site. -/
theorem Band.pitch (hz : s.Band z) (hv : s.InView z R) :
    Price (-R) (s.T.pitch () z - s.off z.1 / s.α) := by
  have d : s.T.pitch () z = (s.cov z 0 / s.cov z 1) / s.α := by
    rw [hz.cov_Y, hz.cov_U, mul_div_mul_left _ _ hz.air.ρ'_pos.ne']
    let Y := s.spine.ct s.p * (-pil s.spine z) + s.spine.cz s.p * z.2 0
    change s.α * Y / (s.α^2 * s.ulen * z.2 0) = Y / _ / _
    rw [mul_assoc, pow_two, mul_assoc, mul_div_mul_left _ _ s.α_ne,
      div_div, mul_comm s.α]
  have h : Price (s.A₀ - R) (s.cov z 0 - s.cov z 1 * s.off z.1) := by
    have m := hz.cov_gap (hz.gap_sharp hv)
    rw [show s.cov z 0 - s.cov z 1 * s.off z.1 =
      (s.cov z 0 - s.rat z * s.Fcov z.1 0) -
        (s.cov z 1 - s.rat z * s.Fcov z.1 1) * s.off z.1 +
        s.rat z * (s.Fcov z.1 0 - s.off z.1 * s.σ z.1)
      by rw [hz.belt.FU]; ring]
    refine ((m 0).sub (((m 1).mul hz.belt.off_small).mono (by eprice [s.wt]))).add
      (((hz.rat_sharp hv).price.mul hz.belt.FY).mono ?_)
    xpay s.wt [And.intro hv.nonneg hv.le]
  rw [d, ← sub_div, div_sub' (hz.cov_U_exact hv).ne_zero]
  exact ((h.div (hz.cov_U_exact hv).low).div s.α_exact.low).mono (by linarith only)

/-! ## Estimates at angular levels -/

theorem Band.jet_stable (hz : s.Band z) {p : ℝ}
    (hp : p ≤ 0) (hj : Price p (s.jet z)) {u}
    (hd : Price s.rough (u-z)) (hk : Price s.rough (s.shear u - s.shear z)) :
    High p (s.jet u - s.jet z) := by
  by_cases h : -p/2 ≤ s.A₀ - s.ny 0.15
  · have hv : s.InView z (-p/2) :=
      ⟨by linarith only [hp], h, hj.mono (by linarith only)⟩
    exact (hz.air.jet_diff (hz.aim hv) hd hk).mono (by linarith only)
  · exact (hz.air.jet_diff_crude hd).mono (by linarith only [h])

/-- With `jet` priced at `p ≤ -2*b` we can charge *just* `p + b`
for the remaining centered velocity in the dilated site frame. -/
theorem Band.match_speed (hz : s.Band z) {b p : ℝ}
    (nn : 0 ≤ b) (small : b ≤ s.ny 4)
    (hp : p ≤ -2*b) (hj : Price p (s.jet z)) :
    Price (s.A₀ + (p + b)) (s.gapVec z) ∧
    s.Can z.1 (p + b) (s.vsky z - (s.jet z * s.α^2) • E 1) := by
  have k : Price (s.A₀ + (p + b)) (s.gapVec z) ∧ Price (p + b) (s.rat z) := by
    by_cases h : -p/2 ≤ s.A₀ - s.ny 0.15
    · have hv : s.InView z (-p/2) :=
        ⟨by linarith only [nn, hp], h, hj.mono (by linarith only)⟩
      exact ⟨(hz.gap_sharp hv).mono (by linarith only [hp]),
        (hz.rat_sharp hv).price.mono (by linarith only [nn, hp])⟩
    · have d := lt_of_not_ge h
      exact ⟨hz.gap_price.mono (by eprice [s.wt, small, d]),
        hz.rat_price.mono (by eprice [s.wt, small, d])⟩
  refine ⟨k.1, ?_⟩
  have a := hz.belt.can_rest hz.gap_last hz.gap_pair k.1
  have v := a.mix hz.belt.can_L k.2
  rwa [sub_add_eq_add_sub, gapVec, sub_add_cancel] at v

end Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer
