module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.ConstructionAlgebraAndTinyCurrent


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.LayerCharging.Mallet
open Analysis.AsymptoticField Set Filter Skyline ChargingGeometry
open scoped FastPack Topology

variable [Scale]

/-! ## Auxiliary algebra -/

/-- Near a positive real scalar. -/
theorem near_real {z : 𝓒} {y : 𝓡} (hy : 0 < y)
    (h : ‖z - y‖ < ‖y‖) : 0 < cre z ∧ ‖z‖ = ‖y‖ := by
  refine ⟨?_, um_eq (norm_algebraMap' ..) h⟩
  have d := (norm_cre_le _).trans_lt h
  rw [map_sub, cre_ofReal, norm_sub_rev] at d
  exact lt_of_not_ge fun k =>
    d.not_ge (norm_mono hy.le (le_sub_iff_add_le.mpr (add_le_of_nonpos_right k)))

namespace Inp

private abbrev half : 𝓡 := 1 / 2

variable {R : Type} [CommRing R] [Algebra 𝓡 R]

private def fluxStar (c : Co R) (u v g z : R) :=
  half • (v * (z ^ 2 + c.a * (g + z) ^ 2)) + c.vel u * (g + z)

private theorem expand (c : Co R) (u v g z : R) :
    c.flux (u + v * (g + z)) = c.flux u +
      (half • ((v * g) * (v * g)) + v * ((v * g) * z + fluxStar c u v g z)) := by
  have h : algebraMap 𝓡 R half + algebraMap 𝓡 R half = 1 := by
    rw [← map_add, half, add_halves, map_one]
  simp only [Co.flux, fluxStar, Co.vel, Algebra.smul_def]
  linear_combination (v * ((1 + c.a) * u * (g + z) + v * g * z)) * h

end Inp

/-! ## Horizontal equations -/

variable [Params] [FarApart] [MovingLoop]

theorem lhs_def (u h : Plain) : lhs u h = PiTP u + strideP h := rfl

theorem densityTime (u : Plain) : PiTP u = dtP u + strainP * u := rfl

theorem lhs_add (u v h g : Plain) :
    lhs (u + v) (h + g) = lhs u h + lhs v g := by
  simp only [lhs_def]
  rw [map_add, map_add, add_add_add_comm]

theorem lhs_sub (u v h g : Plain) :
    lhs (u - v) (h - g) = lhs u h - lhs v g := by
  simp only [lhs_def]
  rw [map_sub, map_sub, sub_add_sub_comm]

theorem lhs_flux (u h g : Plain) : lhs u (h + g) = lhs u h + strideP g := by
  rw [lhs_def, lhs_def, map_add, ← add_assoc]

theorem lhs_smul (u h : Plain) (c : 𝓡) :
    lhs (c • u) (c • h) = c • lhs u h := by
  rw [lhs_def, lhs_def, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, smul_add]

theorem lhs_pick (d) (u h : Plain) :
    lhs (pick d * u) (pick d * h) = pick d * lhs u h := by
  have t : dtP (pick d * u) = pick d * dtP u := by
    calc
      _ = dtP (pick d) * u + pick d * dtP u := TrigonometricField.pd_mul _ _ _
      _ = _ := by rw [dt_pick, zero_mul, zero_add]
  rw [lhs_def, lhs_def, densityTime, densityTime, stride_mul, stride_pick, zero_mul, zero_add,
    t, mul_add, mul_add, mul_left_comm strainP]

theorem fill_pick (m : Fiber) {f} (hf : Pickable f) (u : Plain) (t : 𝓡) :
    fill (m.crop (pick f * u)) t = f m.q • fill (m.crop u) t := by
  have h : m.crop (pick f * u) = f m.q • m.crop u := by
    ext p hp
    rw [m.crop_apply _ hp, TrigonometricField.mul_apply, hf.apply (m.mem hp),
      TrigonometricField.smul_apply, m.crop_apply _ hp, Algebra.smul_def]
  rw [h, ContinuousLinearMap.map_smul_of_tower, TrigonometricField.smul_apply]

namespace Inp
variable {p : Inp} {slow : Bool} {r : ℝ}

theorem Good.norm_cal (g : p.Good slow r) : ‖p.c‖ = 1 := by
  apply um_eq_one
  trop [g.cal]

theorem Good.cal_small (g : p.Good slow r) : ‖p.c ^ 2 - 1‖ ≤ tight := by
  rw [← one_pow 2, sq_sub_sq]
  trop [g.norm_cal, g.cal]

end Inp

-- Common context for the solves.
variable [MovingLoop.Wind] [MovingLoop.Room]
variable [Selected] [Ray]
variable [Layout] [Skyline] [SkylineLaw] [ReadySlot]

/-- A useful scalar consequence of the felt flux solver. -/
theorem Reed.lhs_felt (s : Reed) {slow r} {x : PlainPt}
    (hr : 1 ≤ r) (hr' : r ≤ ‖Bc‖) {H U R : Plain}
    (h : Clear slow r H) (e : R = U - s.felt H)
    (hx : x ∈ plain.dom) (l : s.Live x) :
    lhs R (s.P * R + H) x = lhs U (s.P * U) x := by
  rw [e, mul_sub, lhs_flux, lhs_sub, TrigonometricField.add_apply,
    TrigonometricField.sub_apply, s.felt_eq hr hr' h hx l,
    sub_add_cancel]

abbrev Reed.lit (s : Reed) (m : Fiber) (t : 𝓡) :=
  day s.b s.i m.q ≠ 0 ∨ 2 / 3 ≤ t

omit [Selected] [Ray] [Layout] [SkylineLaw] [ReadySlot] in
/-- Conserve horizontal mass back from the anchor. -/
theorem Reed.keep (s : Reed) {m : Fiber} {t : 𝓡} (ht : t ∈ hours.dom)
    (l : s.lit m t)
    {u h : Plain} (per : Function.Periodic h Frame.ez)
    (ok : ∀ x ∈ plain.dom, s.Live x → lhs u h x = 0) :
    fill (m.crop u) t = fill (m.crop u) anchor := by
  refine fill_crop_eq m per anchor_mem ht (fun a ha z =>
    ok _ (m.mem ⟨hours.ordConnected.uIcc_subset anchor_mem ht ha, trivial⟩) ?_)
  exact l.imp_right fun le => (le_min anchor_late le).trans ha.1

/-!
## Momentum

Subtract the tiny solution. Now there is room for a correction with the
gain as weight. This allows treating all speeds at once.
-/

namespace Inp
variable {p : Inp} {slow : Bool} {r : ℝ} {x : PlainPt}

/-- Quadratic flux in the correction. -/
private def bend (p : Inp) (z : Plain) :=
  fluxStar p.h p.tiny p.s.V p.s.G z

private theorem bend_build : Build bend := by
  have t := Build.trial
  have d := Build.G.add t
  exact ((Build.V.mul (t.sq.add (Build.a.mul d.sq))).smul _).add
    (slowV_build.mul d)

abbrev gain (p : Inp) (x : PlainPt) := ‖p.s.G x‖

theorem gain_mem (p : Inp) (x : PlainPt) (hx : x ∈ plain.dom) :
    p.gain x ∈ Icc 0 1 := ⟨norm_nonneg _, p.s.G_le hx⟩

omit [ReadySlot] in
private theorem bend_fits (g : p.Good slow r) {z}
    (hz : Holds p.gain loose z) : p.s.Fits tight (bend p z) := by
  intro x hx
  have a := (p.h.a.norm_apply_le x).trans g.an
  have v := (p.slowV.norm_apply_le x).trans g.slowV_bound
  have w : ‖z x‖ ≤ loose * ‖p.s.G x‖ := hz x hx
  unfold Reed.cost Reed.fee Reed.boost
  rw [Reed.P_norm, bend, fluxStar]
  change ‖(half • (_ : Plain) + p.slowV * (_ : Plain)) x‖ ≤ _
  simp only [pow_two, TrigonometricField.add_apply,
    TrigonometricField.mul_apply, TrigonometricField.smul_apply]
  unfold half
  trop [a, v, w]

private def steer (p : Inp) (z : Plain) :=
  (p.c ^ 2 - 1) • p.s.J - p.s.felt (bend p z)

private theorem steer_ok : Correction steer gain where
  toBuild := Build.J.cal.sub bend_build.felt
  weight := gain_mem
  push {slow r p z} g cz hz x hx := by
    rw [steer, TrigonometricField.sub_apply]
    apply um_sub
    · rw [TrigonometricField.smul_apply, norm_smul, p.s.J_norm hx]
      exact mul_le_mul_of_nonneg_right g.cal_small (norm_nonneg _)
    · exact p.s.felt_bound g.rate_one g.rate_le (bend_build.ok g cz)
        (bend_fits g hz) (Real.exp_pos _).le hx

/-- Correction, in gain weight. -/
def z (p : Inp) : Plain := correct steer p

theorem z_build : Built z := steer_ok.built

theorem Good.z_bound (g : p.Good slow r) : Holds p.gain tight p.z := steer_ok.bound g

private theorem z_eq (g : p.Good slow r) :
    p.z = (p.c ^ 2 - 1) • p.s.J - p.s.felt (bend p p.z) :=
  steer_ok.eq g

/-- The plain momentum. -/
@[expose] def u (p : Inp) :=
  p.tiny + (p.s.P + p.s.V * p.z)

theorem u_build : Built u :=
  tiny_build.add ((Build.V.mul Build.G).add (Build.V.mul z_build))

omit [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [ReadySlot] in
theorem u_eq (p : Inp) : p.u = p.tiny + p.s.V * (p.s.G + p.z) := by
  rw [u, mul_add]
  rfl

theorem Good.error_bound (g : p.Good slow r) (hx : x ∈ plain.dom) :
    ‖(p.s.V * p.z) x‖ ≤ tight * ‖p.s.P x‖ := by
  rw [TrigonometricField.mul_apply, norm_mul, Reed.P_norm, mul_left_comm tight]
  exact mul_le_mul_of_nonneg_left (g.z_bound x hx) (norm_nonneg _)

theorem Good.u_close (g : p.Good slow r) (hx : x ∈ plain.dom) :
    ‖p.u x - p.s.P x‖ ≤ tight * max 1 ‖p.s.P x‖ := by
  rw [u, TrigonometricField.add_apply, TrigonometricField.add_apply,
    add_comm (p.s.P x), ← add_assoc, add_sub_cancel_right]
  trop [g.error_bound hx, (p.tiny.norm_apply_le x).trans g.tiny_bound]

theorem Good.u_bound (g : p.Good slow r) (hx : x ∈ plain.dom) :
    ‖p.u x‖ ≤ max 1 ‖p.s.P x‖ := by
  rw [← sub_add_cancel (p.u x) (p.s.P x)]
  trop [g.u_close hx]

abbrev vel (p : Inp) := p.h.vel p.u

theorem vel_build : Built vel := u_build.vel

theorem Good.vel_close (g : p.Good slow r) (hx : x ∈ plain.dom) :
    ‖p.vel x - p.s.P x‖ ≤ tight * max 1 ‖p.s.P x‖ := by
  rw [vel, Co.vel, add_mul, one_mul, add_assoc,
    TrigonometricField.add_apply, TrigonometricField.add_apply,
      TrigonometricField.mul_apply, add_sub_right_comm]
  trop [g.u_close hx, g.u_bound hx, (p.h.a.norm_apply_le x).trans g.an,
    (p.h.b.norm_apply_le x).trans g.bn]

omit [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [ReadySlot] in
private theorem flux (p : Inp) :
    p.h.flux p.u = p.h.flux p.tiny +
      (half • (p.s.P * p.s.P) + p.s.V * (p.s.P * p.z + bend p p.z)) := by
  rw [u_eq]
  exact expand ..

omit [ReadySlot] in
private theorem residual_formula (g : p.Good slow r) :
    lhs p.u (p.h.flux p.u) =
      lhs p.s.P (half • (p.s.P * p.s.P)) +
      p.s.V * lhs p.z (p.s.P * p.z + bend p p.z) := by
  rw [flux, u, lhs_add, lhs_add, g.tiny_lhs, zero_add, lhs_pick]

theorem Good.live (g : p.Good slow r) (hx : x ∈ plain.dom) (l : p.s.Live x) :
    lhs p.u (p.h.flux p.u) x = 0 := by
  rw [residual_formula g, TrigonometricField.add_apply, TrigonometricField.mul_apply, p.s.P_lhs hx l,
    p.s.lhs_felt g.rate_one g.rate_le (bend_build.ok g (z_build.clear g)) (z_eq g) hx l,
    mul_smul_comm, lhs_smul, TrigonometricField.smul_apply,
      p.s.J_lhs hx l, smul_zero, mul_zero, add_zero]

omit [ReadySlot] in
theorem Good.still (g : p.Good slow r) (v : p.s.V x = 0) :
    lhs p.u (p.h.flux p.u) x = 0 := by
  have k : Inp.half • (p.s.P * p.s.P) = p.s.V * (Inp.half • (p.s.G * p.s.P)) := by
    rw [mul_smul_comm, ← mul_assoc]
    rfl
  rw [residual_formula g, k, Reed.P, lhs_pick, TrigonometricField.add_apply,
    TrigonometricField.mul_apply, TrigonometricField.mul_apply, v,
    zero_mul, zero_mul, add_zero]

omit [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [ReadySlot] in
theorem at_zero (v : p.s.V x = 0) : p.u x = p.tiny x := by
  rw [u_eq, TrigonometricField.add_apply, TrigonometricField.mul_apply, v, zero_mul, add_zero]

private theorem z_fill (g : p.Good slow r) (m : Fiber) :
    fill (m.crop p.z) anchor = (p.c ^ 2 - 1) • (MovingLoop.len calm : 𝓒) := by
  rw [z_eq g, map_sub, map_sub, TrigonometricField.sub_apply,
    p.s.felt_fill g.rate_one g.rate_le (bend_build.ok g (z_build.clear g)) m,
    sub_zero, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, TrigonometricField.smul_apply, p.s.fill_J]

theorem Good.mass (g : p.Good slow r) {m : Fiber} {t : 𝓡} (ht : t ∈ hours.dom)
    (l : p.s.lit m t) (fast : 1 < ‖p.s.v m.q‖) :
    fill (m.crop p.u) t = (algebraMap 𝓡 𝓒) (p.c ^ 2 * p.s.v m.q * MovingLoop.len calm) := by
  have w : gamma p.s.b p.s.i m.q = 0 := by
    by_contra h
    exact fast.not_ge (SkylineLaw.gamma_speed m.hq h)
  rw [p.s.keep ht l (u_build.flux.ok g Clear.zero).period (fun _ => g.live), u_eq, map_add,
    map_add, TrigonometricField.add_apply, g.tiny_mass Reed.anchor_mem w, zero_add,
    fill_pick m p.s.vp, map_add, map_add, TrigonometricField.add_apply, p.s.fill_G, z_fill g,
    Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_add, ← map_mul]
  exact congrArg _ (by ring)

/-!
## Phase density

The density used on the day regions (and for phase construction).
It has conserved mass and tracks the geodesic Jacobian with small
relative error. We also solve for this density *off* these regions;
it satisfies continuity in late quiet as well.
-/

private def carry (p : Inp) (w : Plain) :=
  (p.vel - p.s.P) * (p.s.J - w)

private theorem carry_build : Build carry :=
  (vel_build.sub (Build.V.mul Build.G)).mul (Build.J.sub Build.trial)

private def weight (p : Inp) (w : Plain) := p.s.felt (carry p w)

private theorem weight_ok : Correction weight gain where
  toBuild := carry_build.felt
  weight := gain_mem
  push {slow r p w} g cw hw x hx := by
    refine p.s.felt_bound g.rate_one g.rate_le (carry_build.ok g cw) ?_ (Real.exp_pos _).le hx
    intro y hy
    have h : ‖w y‖ ≤ loose * ‖p.s.G y‖ := hw y hy
    unfold Reed.cost Reed.fee Reed.boost
    rw [carry, TrigonometricField.mul_apply,
      TrigonometricField.sub_apply, TrigonometricField.sub_apply]
    trop [g.vel_close hy, p.s.J_norm hy, h]

/-- Phase density. -/
def k (p : Inp) := p.s.J - correct weight p

theorem k_build : Built k := Build.J.sub weight_ok.built

private theorem k_eq (g : p.Good slow r) :
    p.k = p.s.J - p.s.felt ((p.vel - p.s.P) * p.k) :=
  congrArg (p.s.J - ·) (weight_ok.eq g)

private theorem fee_clear (g : p.Good slow r) :
    Clear slow r ((p.vel - p.s.P) * p.k) :=
  ((vel_build.clear g).sub (p.s.P_clear g.rate_one)).mul (k_build.clear g)

theorem Good.k_live (g : p.Good slow r) (hx : x ∈ plain.dom) (l : p.s.Live x) :
    lhs p.k (p.vel * p.k) x = 0 := by
  rw [← add_sub_cancel p.s.P p.vel, add_mul,
    p.s.lhs_felt g.rate_one g.rate_le (fee_clear g) (k_eq g) hx l, p.s.J_lhs hx l]

theorem Good.k_mass (g : p.Good slow r) {m : Fiber} {t} (ht : t ∈ hours.dom) (l : p.s.lit m t) :
    fill (m.crop p.k) t = MovingLoop.len calm := by
  rw [p.s.keep ht l ((vel_build.clear g).mul (k_build.clear g)).period
    (fun _ => g.k_live), k_eq g, map_sub, map_sub, TrigonometricField.sub_apply, p.s.fill_J,
    p.s.felt_fill g.rate_one g.rate_le (fee_clear g), sub_zero]

theorem Good.k_close (g : p.Good slow r) (hx : x ∈ plain.dom) :
    ‖p.k x - p.s.J x‖ ≤ tight * ‖p.s.J x‖ := by
  rw [k, TrigonometricField.sub_apply, norm_sub_rev, sub_sub_cancel, p.s.J_norm hx]
  exact weight_ok.bound g _ hx

private theorem density_pos (g : p.Good slow r) (hx : x ∈ plain.dom) :
    0 < cre (p.k x) ∧ ‖p.k x‖ = ‖p.s.J x‖ := by
  have pos := p.s.J_pos hx
  have d := g.k_close hx
  rw [p.s.J_apply hx, norm_algebraMap'] at d ⊢
  rw [p.s.J_apply hx, cre_ofReal] at pos
  exact near_real pos (d.trans_lt (mul_lt_of_lt_one_left
    (norm_pos_iff.mpr pos.ne') (by trop [])))

theorem Good.k_norm (g : p.Good slow r) (hx : x ∈ plain.dom) :
    ‖p.k x‖ = ‖p.s.G x‖ :=
  (density_pos g hx).2.trans (p.s.J_norm hx)

theorem Good.k_pos (g : p.Good slow r) (hx : x ∈ plain.dom) :
    0 < cre (p.k x) :=
  (density_pos g hx).1

end Inp
end HarmonicTransfer.LayerCharging.Mallet

end

end OAI.MathematicalPhysics.NavierStokes
