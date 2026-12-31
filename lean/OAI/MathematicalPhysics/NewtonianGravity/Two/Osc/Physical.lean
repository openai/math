module

public import OAI.MathematicalPhysics.NewtonianGravity.Regular
import OAI.MathematicalPhysics.NewtonianGravity.Remote
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.RegAlgebra
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.Join
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Oscillator
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.NC
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
open Set Filter Triple Geographic Symp NC
open scoped RealInnerProductSpace Topology Real FastNormed FastBox FastCoord FastExterior

-- Avoid unfolding some substantial formulas during elaboration.
attribute [local irreducible] Osc.rays Kepler.osc Kepler.Point.dilate RegSys.join Split.changeQ

/-- Action by R in the angular variables, at a given point. -/
structure Acts (R : V 3 →L[ℝ] V 3) (f : Z → Z) (z : Z) : Prop where
  norm (x) : ‖R x‖ = ‖x‖
  eqn : rays (f z) = mapRays R (rays z)

section
variable (z : Z)

lemma acts_equator : Acts (flipAxis 3 2) equator z :=
  ⟨isOrth_flipAxis _ _, rays_equator z⟩

lemma acts_meridian : Acts (flipAxis 3 1) meridian z :=
  ⟨isOrth_flipAxis _ _, rays_meridian z⟩

lemma acts_yaw (a : ℝ) : Acts (azimuth 3 a) (yaw a) z :=
  ⟨(isRot_azimuth (.inr rfl) _).norm_map, rays_yaw z _⟩

end

namespace Core

/-! ### Orthogonal changes of the compact formulas -/

section Acts
variable (s : Split) (u : Core) {R : V 3 →L[ℝ] V 3} {f : Z → Z} (h : Acts R f u.z)
include h

private lemma ν_map : (u.mapZ f).ν = R u.ν :=
  congrArg (fun p => p.1.1) h.eqn

private lemma lam_map : (u.mapZ f).lam = R u.lam :=
  congrArg (fun p => p.1.2) h.eqn

private lemma g_map : (u.mapZ f).g = R u.g :=
  congrArg (fun p => p.2.1) h.eqn

private lemma l_map : (u.mapZ f).l = R u.l :=
  congrArg (fun p => p.2.2) h.eqn

private lemma centrifugal_map : (u.mapZ f).centrifugal = u.centrifugal := by
  unfold centrifugal
  rw [lam_map u h, h.norm]

lemma a_map : (u.mapZ f).a s = u.a s := by
  unfold a A
  rw [centrifugal_map u h]
  rfl

private lemma delta_map : (u.mapZ f).delta = u.delta := by
  unfold delta Kepler.oscDelta
  rw [l_map u h, h.norm]
  rfl

lemma tau_map : (u.mapZ f).tau s = u.tau s := by
  unfold tau
  rw [delta_map u h, a_map s u h]
  rfl

private lemma q_map : (u.mapZ f).q s = R (u.q s) := by
  unfold q
  rw [delta_map u h, a_map s u h, g_map u h, l_map u h,
    map_smul, map_add, map_smul, map_smul]
  rfl

private lemma vel_map : (u.mapZ f).vel = R u.vel := by
  unfold vel
  rw [ν_map u h, lam_map u h, map_add, map_smul, map_smul]
  rfl

private lemma corr_map : (u.mapZ f).corr s = R.prodMap R (u.corr s) := by
  have he : ((0 : V 3), (u.mapZ f).vel) = R.prodMap R (0, u.vel) :=
    Prod.ext (map_zero R).symm (vel_map u h)
  rw [corr, outerVF, ν_map u h, tau_map s u h, he, Outer.flow_map R h.norm]
  rfl

lemma outer_map : (u.mapZ f).outer s = R.prodMap R (u.outer s) := by
  have he : R.prodMap R (u.r • u.ν, 0) = (u.r • R u.ν, 0) :=
    Prod.ext (map_smul R _ _) (map_zero R)
  unfold outer
  rw [ν_map u h, corr_map s u h, map_add, he]
  rfl

private lemma scaled_map : (u.mapZ f).scaled s = R (u.scaled s) := by
  unfold scaled
  rw [ν_map u h, corr_map s u h, map_add, map_smul]
  rfl

private lemma tide_map : (u.mapZ f).tide s = u.tide s := by
  unfold tide
  rw [scaled_map s u h, q_map s u h]
  exact congrArg Neg.neg (s.outerRem_mapQ u.m h.norm u.σ (u.scaled s, u.q s))

lemma F_map : (u.mapZ f).F s = u.F s := by
  unfold F factor rho
  rw [centrifugal_map u h, a_map s u h, delta_map u h, tide_map s u h]
  rfl

lemma K_map : (u.mapZ f).K s = u.K s := by
  unfold K
  rw [F_map s u h]
  rfl

end Acts

/-! ### Reversal -/

def reverse (u : Core) : Core :=
  (u.σ, (u.m, -u.p, u.L, rev u.z, u.b), u.c, -u.d)

variable (s : Split) (u : Core)

private lemma ν_rev : u.reverse.ν = u.ν :=
  congrArg (fun p => p.1.1) (rays_rev u.z)

private lemma lam_rev : u.reverse.lam = -u.lam :=
  congrArg (fun p => p.1.2) (rays_rev u.z)

private lemma g_rev : u.reverse.g = u.g :=
  congrArg (fun p => p.2.1) (rays_rev u.z)

private lemma l_rev : u.reverse.l = -u.l :=
  congrArg (fun p => p.2.2) (rays_rev u.z)

private lemma centrifugal_rev : u.reverse.centrifugal = u.centrifugal := by
  unfold centrifugal
  rw [lam_rev u, norm_neg]

private lemma p_rev : u.reverse.p = -u.p := rfl
private lemma d_rev : u.reverse.d = -u.d := rfl

lemma a_rev : u.reverse.a s = u.a s := by
  unfold a A
  rw [centrifugal_rev u, p_rev, neg_sq]
  rfl

private lemma delta_rev : u.reverse.delta = u.delta := by
  unfold delta Kepler.oscDelta
  rw [l_rev u, norm_neg]
  rfl

lemma tau_rev : u.reverse.tau s = -u.tau s := by
  unfold tau
  rw [delta_rev u, a_rev s u, d_rev, mul_neg, neg_div]

private lemma q_rev : u.reverse.q s = u.q s := by
  unfold q
  rw [delta_rev u, a_rev s u, g_rev u, l_rev u, d_rev, neg_smul_neg]
  rfl

private lemma vel_rev : u.reverse.vel = -u.vel := by
  unfold vel
  rw [ν_rev u, lam_rev u, p_rev, neg_add, neg_smul, smul_neg]
  rfl

private lemma corr_rev : u.reverse.corr s = ((u.corr s).1, -(u.corr s).2) := by
  rw [corr, outerVF, ν_rev u, tau_rev s u, vel_rev u]
  exact Outer.flow_rev _ _ (0, u.vel)

lemma outer_rev : u.reverse.outer s = ((u.outer s).1, -(u.outer s).2) := by
  rw [outer, ν_rev u, corr_rev s u]
  refine Prod.ext rfl ?_
  change 0 + -(u.corr s).2 = -(0 + (u.corr s).2)
  rw [zero_add, zero_add]

private lemma scaled_rev : u.reverse.scaled s = u.scaled s := by
  rw [scaled, ν_rev u, corr_rev s u]
  rfl

private lemma tide_rev : u.reverse.tide s = u.tide s := by
  rw [tide, scaled_rev s u, q_rev s u]
  rfl

lemma F_rev : u.reverse.F s = u.F s := by
  unfold F factor rho
  rw [centrifugal_rev u, a_rev s u, delta_rev u, tide_rev s u]
  rfl

lemma K_rev : u.reverse.K s = u.K s := by
  unfold K D
  rw [F_rev s u, p_rev, neg_sq]
  rfl

end Core

namespace Raw

def mapZ (y : Raw) (f : Z → Z) : Raw :=
  (y.1, (y.2.1.1, f y.z), y.2.2)

def reverse (y : Raw) : Raw :=
  ((y.r, -y.p), ((-y.θ, y.L), rev y.z), -y.t, y.b)

def shift (y : Raw) (n : ℤ) (b : ℝ) : Raw :=
  (y.1, ((y.θ + 2 * π * n, y.L), y.z), y.t + b, y.b)

variable (s : Split) (m : M) (y : Raw)

/-! ### Inserting a binary -/

lemma back (hm : m.Pos) (q : Pt 3) :
    Split.A.change s m (s.change .A m q) = q := by
  rw [s.change_change _ _ hm, s.change_self hm]

lemma rest_vacant (hm : m.Pos) :
    (sys m 3).rest s (y.vacant s m) = y.vacant s m := by
  have hz : (sys m 3).proj s (y.vacant s m) = 0 := by
    change Triple.binary _ (Split.A.change _ _ _) = _
    rw [vacant, back s m hm]
    rfl
  rw [RegSys.rest, hz, map_zero, sub_zero]

lemma put_vacant (hm : m.Pos) (q p : V 3) :
    (sys m 3).put s (y.vacant s m) (q, p) =
      s.change .A m (((y.outer s m).1, q), ((y.outer s m).2, p)) := by
  let z := y.outer s m
  have he : (((z.1, q), (z.2, p)) : Pt 3) =
      ((z.1, 0), (z.2, 0)) + ((0, q), (0, p)) :=
    (Prod.ext (Prod.ext (add_zero _) (zero_add _)) (Prod.ext (add_zero _) (zero_add _))).symm
  rw [RegSys.put, rest_vacant s m y hm, he, map_add]
  rfl

/-! ### Orthogonal changes in the decoder -/

section Acts
variable {R : V 3 →L[ℝ] V 3} {f : Z → Z} (h : Acts R f y.z)
include h

private lemma osc_map : (y.mapZ f).osc = y.osc.map R := by
  have hz : (y.mapZ f).z = f y.z := rfl
  unfold osc
  rw [hz, h.eqn, Kepler.map_osc h.norm]
  rfl

private lemma binary_map : (y.mapZ f).binary s m = (y.binary s m).map R := by
  have ha : ((y.mapZ f).toCore m).a s = (y.toCore m).a s :=
    (y.toCore m).a_map s h
  unfold binary
  rw [osc_map y h, ha, Kepler.Point.map_dilate]

lemma outer_map : (y.mapZ f).outer s m = R.prodMap R (y.outer s m) :=
  (y.toCore m).outer_map s h

lemma state_map : (y.mapZ f).state s m = mapPt R (y.state s m) := by
  rw [state, binary_map s m y h, outer_map s m y h,
    Kepler.Point.q_map, Kepler.Point.p_map]
  rfl

lemma decode_map (hm : m.Pos) : (y.mapZ f).decode s m = mapR R (y.decode s m) := by
  unfold decode
  rw [binary_map s m y h]
  refine (RegSys.map_join (mapR_write hm h.norm) (fun q p => ?_) _).symm
  rw [put_vacant _ _ _ hm, put_vacant _ _ _ hm, outer_map s m y h, ← Split.change_mapPt]
  rfl

end Acts

/-! ### Reversal in the decoder -/

lemma core_reverse : y.reverse.toCore m = (y.toCore m).reverse := by
  have he : trig (-y.θ) = ((trig y.θ).1, -(trig y.θ).2) :=
    Prod.ext (Real.cos_neg _) (Real.sin_neg _)
  exact Prod.ext rfl (Prod.ext rfl he)

private lemma osc_rev : y.reverse.osc = y.osc.rev := by
  have h : y.reverse.z = rev y.z := rfl
  unfold osc
  rw [h, rays_rev y.z, Kepler.rev_osc]
  rfl

private lemma binary_rev : y.reverse.binary s m = (y.binary s m).rev := by
  unfold binary
  rw [osc_rev y, core_reverse, Core.a_rev s (y.toCore m), Kepler.Point.rev_dilate]

lemma outer_rev :
    y.reverse.outer s m = ((y.outer s m).1, -(y.outer s m).2) := by
  rw [outer, core_reverse]
  exact (y.toCore m).outer_rev s

lemma decode_rev (hm : m.Pos) : y.reverse.decode s m = revR 3 (y.decode s m) := by
  unfold decode
  rw [binary_rev s m y]
  refine (RegSys.rev_join (revR_write hm) (fun q p => ?_) _).symm
  rw [put_vacant _ _ _ hm, put_vacant _ _ _ hm, outer_rev s m y, ← Split.change_rev]
  rfl

lemma clock_rev : y.reverse.clock s m = -y.clock s m := by
  unfold clock
  rw [core_reverse, Core.tau_rev s (y.toCore m), neg_add]
  rfl

end Raw

/-! ### Periodicity -/

lemma trig_add (θ : ℝ) (n : ℤ) : trig (θ + 2 * π * n) = trig θ := by
  unfold trig
  rw [mul_comm (2 * π), Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

namespace Raw

variable (s : Split) (m : M) (y : Raw) (n : ℤ) (b : ℝ)

lemma core_shift : (y.shift n b).toCore m = y.toCore m :=
  Prod.ext rfl (Prod.ext rfl (trig_add _ _))

private lemma osc_shift : (y.shift n b).osc = y.osc := by
  change Kepler.osc (y.θ + 2 * π * n) _ _ _ = _
  rw [mul_comm _ (n : ℝ)]
  exact (Kepler.periodic_osc _ _ _).int_mul n y.θ

lemma decode_shift : (y.shift n b).decode s m = y.decode s m := by
  unfold decode vacant binary outer
  rw [core_shift, osc_shift]

lemma clock_shift : (y.shift n b).clock s m = y.clock s m + b := by
  unfold clock
  rw [core_shift]
  exact add_right_comm ..

end Raw

/-!
## Pointwise interpretation of the oscillator

Here we show how the normalized constraint relates to the actual
energy shell (including contacts), and give the regularity and geometric
identities for the decoding map. This stops short of symplecticity, actual
motion along a path and identification of the apocenter *test*: these will be
treated in `Paths`.

Notation and conventions are as in `Coordinates`. In particular `K` is the
constraint, `σ` the inverse radius **before** the compensating flow of length
`tau`. The actual outer Jacobi coordinates `outer` are after that flow.
-/

namespace Outer

variable {d : ℕ}

def energy (k : ℝ) (z : Pair d) := Kepler.energy k z.1 z.2

lemma energy_ham (k : ℝ) (z : Pair d) (hz : z ∈ (grav k).dom) :
    HasFDerivAt (energy k) (canon (V d) ((grav k).vec z)) z := by
  rw [grav_vec]
  exact Kepler.hasFDerivAt_energy _ (grav_mem.mp hz)

lemma energy_flow (k t : ℝ) (z : Pair d) :
    energy k ((grav k).flow t z) = energy k z := by
  refine (grav k).eq_of_first_integral
    (fun x hx => (energy_ham k x hx).differentiableAt) (fun x hx => ?_) t z
  rw [grav_vec]
  exact Kepler.fderiv_energy_vec _ (grav_mem.mp hx)

def polar (r p : ℝ) (ν lam : V d) : Pair d :=
  (r • ν, p • ν + r⁻¹ • lam)

lemma energy_polar {ν lam : V d} (hn : ‖ν‖ = 1) (hp : ⟪ν, lam⟫ = 0)
    {r : ℝ} (hr : 0 < r) (k p b : ℝ) :
    energy k (polar r p ν lam) + b =
      p ^ 2 / 2 + b - k * r⁻¹ + (r⁻¹) ^ 2 * (‖lam‖ ^ 2 / 2) := by
  unfold energy Kepler.energy polar
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hp,
    norm_smul, norm_smul, norm_smul, hn, mul_one, mul_one, Real.norm_of_nonneg hr.le,
    mul_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, div_eq_mul_inv k]
  est

lemma wedge_polar {ν lam : V d} {r : ℝ} (hr : 0 < r) (p : ℝ)
    (h : IsRay (ν, lam)) :
    wedge (polar r p ν lam).1 (polar r p ν lam).2 = wedge ν lam := by
  rw [← wedge_ray]
  exact congrArg (fun z => wedge z.1 z.2) (ray_of_ray hr h p)

end Outer

/-- Binary energy on shell, expressed even at contact. -/
def Core.innerEnergy (s : Split) (u : Core) :=
  -(u.a s ^ 2) / 2 - u.σ ^ 3 * u.tide s

/-- Eccentricity on shell. -/
def Core.innerEcc (s : Split) (u : Core) :=
  (u.k s)⁻¹ • ((u.innerEnergy s + u.a s ^ 2 / 2) • u.q s - (u.a s * u.delta) • u.g)

lemma Core.ray (u : Core) : IsRay (u.ν, u.lam) := (rays_valid u.z).1

namespace Core.Valid

variable {s : Split} {u : Core}
variable (hu : Valid s u)
include hu

lemma elem : Kepler.OscElem u.L u.g u.l :=
  ⟨(rays_valid u.z).2.1, (rays_valid u.z).2.2, hu.momentum⟩

lemma delta_pos : 0 < u.delta := hu.elem.delta_pos

end Core.Valid

namespace Raw

/-- Outer state *before* the compensating flow. -/
def direct (y : Raw) : Outer.Pair 3 :=
  Outer.polar y.r y.p (rays y.z).1.1 (rays y.z).1.2

lemma r_core (m : M) (y : Raw) : (y.toCore m).r = y.r := inv_inv y.r

variable {s : Split} {m : M} {y : Raw}

namespace Good

variable (hy : Good s m y)
include hy

lemma energy_direct :
    Outer.energy (s.kappa m) y.direct + y.b = (y.toCore m).A s :=
  Outer.energy_polar (y.toCore m).ray.1 (y.toCore m).ray.2 hy.pos _ _ _

lemma outer_flow :
    (y.toCore m).tau s ∈ (Outer.grav (s.kappa m)).times y.direct ∧
    y.outer s m = (Outer.grav (s.kappa m)).flow ((y.toCore m).tau s) y.direct := by
  have he : y.direct = ((y.toCore m).σ⁻¹ • (y.toCore m).ν, (y.toCore m).vel) :=
    Prod.ext (congrArg (· • (y.toCore m).ν) (r_core m y).symm) rfl
  have hb := Outer.bridge hy.σ_pos hy.valid.time
  rw [he]
  exact ⟨hb.1, hb.2.symm⟩

lemma energy_outer :
    Outer.energy (s.kappa m) (y.outer s m) + y.b = (y.toCore m).A s := by
  rw [hy.outer_flow.2, Outer.energy_flow, hy.energy_direct]

lemma wedge_outer :
    wedge (y.outer s m).1 (y.outer s m).2 = wedge (y.toCore m).ν (y.toCore m).lam := by
  rewrite [hy.outer_flow.2, Outer.wedge_flow]
  exact Outer.wedge_polar hy.pos _ (y.toCore m).ray

lemma outer_direct (hs : Real.sin y.θ = 0) : y.outer s m = y.direct := by
  have ht : (y.toCore m).tau s = 0 := by
    have : (y.toCore m).d = 0 := hs
    rw [Core.tau, this, mul_zero, zero_div]
  rw [hy.outer_flow.2, ht, VF.flow_zero]

/-! ### Binary quantities

At zero radius the formulas for velocity are just conventions.
Angular momentum and the dilation moment still give the right answer. -/

lemma osc_valid : y.osc.Valid := hy.valid.elem.valid_osc _

lemma binary_valid : (y.binary s m).Valid :=
  hy.osc_valid.dilate hy.valid.a_pos

lemma binary_q : (y.binary s m).q = (y.toCore m).q s := by
  rw [binary, hy.osc_valid.q_dilate hy.valid.a_pos]
  exact congrArg (_ • ·) (hy.valid.elem.q_osc _)

lemma binary_radius : (y.binary s m).radius = (y.toCore m).rho s := by
  rw [binary, hy.osc_valid.radius_dilate hy.valid.a_pos]
  exact congrArg (· / _) (hy.valid.elem.radius_osc _)

lemma wedge_binary :
    wedge (y.binary s m).q (y.binary s m).p = wedge (y.toCore m).g (y.toCore m).l := by
  rw [hy.binary_valid.wedge_q_p, binary, hy.osc_valid.J_dilate hy.valid.a_pos]
  exact hy.valid.elem.J_osc _

omit hy in
lemma osc_D : y.osc.D = -((y.toCore m).delta * Real.sin y.θ) := Kepler.D_osc ..

lemma radial_moment :
    ⟪(y.state s m).1.2, (y.state s m).2.2⟫ = -((y.toCore m).delta * Real.sin y.θ) := by
  change ⟪(y.binary s m).q, (y.binary s m).p⟫ = _
  rw [hy.binary_valid.inner_q_p, binary, Kepler.Point.D_dilate]
  exact osc_D

lemma angular_state : J (y.state s m) = mom y.z :=
  (congrArg₂ (· + ·) hy.wedge_outer hy.wedge_binary).trans (totalJ_rays y.z)

/-! ### Apse specialization -/

lemma radius_pos (hc : Real.cos y.θ ≠ -1) : 0 < (y.binary s m).radius := by
  rw [binary, hy.osc_valid.radius_dilate hy.valid.a_pos]
  refine div_pos (hy.osc_valid.radius_nonneg.lt_of_ne ?_) hy.valid.a_pos
  exact fun he => hc (hy.valid.elem.radius_osc_eq_zero.mp he.symm).2

lemma radius_pos_apse (hc : Real.cos y.θ = 1) : 0 < (y.binary s m).radius :=
  hy.radius_pos (hc ▸ (by norm_num : (1 : ℝ) ≠ -1))

omit hy in
lemma sin_eq_zero (hc : Real.cos y.θ = 1) : Real.sin y.θ = 0 := by
  est [hc, Real.sin_sq_add_cos_sq y.θ]

lemma radius_pos_sin (hs : Real.sin y.θ ≠ 0) : 0 < (y.binary s m).radius := by
  refine hy.radius_pos ?_
  est [hs, Real.sin_sq_add_cos_sq y.θ]

lemma apse_radius (hc : Real.cos y.θ = 1) :
    (y.binary s m).radius = (y.L + (y.toCore m).delta) / (y.toCore m).a s := by
  rw [hy.binary_radius, Core.rho, show (y.toCore m).c = 1 from hc, mul_one]
  rfl

private lemma apse_q (hc : Real.cos y.θ = 1) :
    (y.binary s m).q = (y.binary s m).radius • (y.toCore m).g := by
  have h₁ : (y.toCore m).c = 1 := hc
  have h₂ : (y.toCore m).d = 0 := sin_eq_zero hc
  rw [hy.binary_q, hy.binary_radius, Core.q, Core.rho, h₁, h₂, zero_smul, add_zero,
    smul_smul, mul_one, mul_one, div_eq_inv_mul]

private lemma apse_p (hc : Real.cos y.θ = 1) :
    (y.binary s m).p = (y.binary s m).radius⁻¹ • (y.toCore m).l := by
  rw [hy.apse_radius hc, binary, hy.osc_valid.p_dilate hy.valid.a_pos]
  have hp := hy.valid.elem.p_osc y.θ
  change y.osc.p = _ at hp
  rw [hp, hc, sin_eq_zero hc, mul_zero, zero_smul, one_smul, sub_zero, smul_smul,
    mul_one, inv_div, div_eq_mul_inv]
  rfl

lemma apse_state (hc : Real.cos y.θ = 1) :
    y.state s m = apoState (rays y.z) y.1 (y.binary s m).radius := by
  rw [state, hy.apse_q hc, hy.apse_p hc, hy.outer_direct (sin_eq_zero hc)]
  rfl

lemma apse_outer (hc : Real.cos y.θ = 1) :
    outerRad (y.state s m) = y.1 := by
  rw [hy.apse_state hc]
  exact outerRad_apoState (rays_valid y.z) hy.pos _

lemma apse_rays (hc : Real.cos y.θ = 1) :
    Triple.rays (y.state s m) = rays y.z := by
  rw [hy.apse_state hc]
  exact rays_apoState (rays_valid y.z) hy.pos (hy.radius_pos_apse hc)

/-! ### Positions and separation in other modes -/

lemma outer_scaled : (y.toCore m).σ • (y.outer s m).1 = (y.toCore m).scaled s := by
  change _ • ((y.toCore m).σ⁻¹ • (y.toCore m).ν + _) = _
  rw [smul_add, smul_smul, mul_inv_cancel₀ hy.σ_pos.ne', one_smul]
  rfl

lemma outer_close :
    |‖(y.outer s m).1‖ - y.r| ≤ ‖((y.toCore m).corr s).1‖ := by
  let X := (y.toCore m).r • (y.toCore m).ν
  have hX : ‖X‖ = y.r := by
    unfold X
    rw [norm_smul, (y.toCore m).ray.1, mul_one, r_core, Real.norm_of_nonneg hy.pos.le]
  have h := abs_norm_sub_norm_le (X + ((y.toCore m).corr s).1) X
  rw [hX, add_sub_cancel_left] at h
  exact h

lemma outer_norm :
    ‖(y.outer s m).1‖ = y.r * ‖(y.toCore m).scaled s‖ := by
  rw [← hy.outer_scaled, norm_smul, Real.norm_of_nonneg hy.σ_pos.le,
    ← mul_assoc, show (y.toCore m).σ = y.r⁻¹ from rfl, mul_inv_cancel₀ hy.pos.ne', one_mul]

lemma outer_far : 1 < ‖(y.outer s m).1‖ := by
  rw [hy.outer_norm, ← inv_lt_iff_one_lt_mul₀' hy.pos]
  exact hy.nice.far

lemma sep (t : Split) (ht : t ≠ s) :
    1 < ‖(s.changeQ t m (y.state s m).1).2‖ := by
  apply lt_of_mul_lt_mul_left _ hy.σ_pos.le
  have h : (y.toCore m).σ • (y.state s m).1 =
      ((y.toCore m).scaled s, (y.toCore m).σ • (y.toCore m).q s) :=
    Prod.ext hy.outer_scaled (congrArg (_ • ·) hy.binary_q)
  have hs : (y.toCore m).σ • (s.changeQ t m (y.state s m).1).2 = _ :=
    congrArg Prod.snd ((map_smul (s.changeQ t m) _ (y.state s m).1).symm.trans
      (congrArg (s.changeQ t m) h))
  rw [mul_one, ← Real.norm_of_nonneg hy.σ_pos.le, ← norm_smul, hs,
    Real.norm_of_nonneg hy.σ_pos.le]
  exact hy.nice.other t ht

/-! ### In the regularized system -/

lemma sys_valid : (sys m 3).Valid := Triple.sys_valid hy.mass _

private lemma q_put (t : Split) :
    (sys m 3).q t ((sys m 3).put s (y.vacant s m) ((y.binary s m).q, 0)) =
      (s.changeQ t m (y.state s m).1).2 := by
  rw [put_vacant s m y hy.mass]
  change (Split.A.changeQ t m (s.changeQ .A m (y.state s m).1)).2 = _
  rw [s.changeQ_changeQ _ _ hy.mass]

lemma joinDom : (sys m 3).JoinDom s (y.vacant s m) (y.binary s m) := by
  refine ⟨hy.binary_valid, trivial, fun t ht => ?_⟩
  rw [hy.q_put]
  exact norm_pos_iff.mp (zero_lt_one.trans (hy.sep t ht))

lemma ordinary : (y.decode s m).Ordinary ↔ 0 < (y.binary s m).radius :=
  hy.joinDom.ordinary_join_iff hy.sys_valid

lemma phys :
    (sys m 3).phys (y.decode s m) = s.change .A m (y.state s m) :=
  (hy.joinDom.phys_join hy.sys_valid).trans (put_vacant s m y hy.mass ..)

lemma position : position s m (y.decode s m) = (y.state s m).1 := by
  rw [Two.position, hy.phys, back s m hy.mass]

lemma remote : Remote s m (y.decode s m) := by
  constructor
  · rw [hy.position]; exact hy.outer_far.le
  · intro t ht
    rw [Two.position, hy.phys, s.change_change _ _ hy.mass]
    exact (hy.sep t ht).le

lemma ord_state (hr : 0 < (y.binary s m).radius) : s.ord m (y.state s m) = y.decode s m := by
  rw [decode, RegSys.join_eq_ofOrd _ _ _ hr, put_vacant s m y hy.mass]
  rfl

lemma state_mem (hr : 0 < (y.binary s m).radius) : y.state s m ∈ s.dom m := by
  rw [← s.ordinary_ord hy.mass, hy.ord_state hr]
  exact hy.ordinary.mpr hr

lemma eq_of_ord {p : Pt 3} (hp : p ∈ s.dom m) (he : s.ord m p = y.decode s m) :
    0 < (y.binary s m).radius ∧ p = y.state s m := by
  have hr : 0 < (y.binary s m).radius :=
    hy.ordinary.mp (he ▸ (s.ordinary_ord hy.mass).mpr hp)
  exact ⟨hr, s.injOn_ord hy.mass _ hp (hy.state_mem hr)
    (he.trans (hy.ord_state hr).symm)⟩

/-! ### Normalized Hamiltonian -/

lemma tide_state :
    s.tide m (y.state s m).1 = (y.toCore m).σ ^ 3 * (y.toCore m).tide s := by
  let u := y.toCore m
  have he : (y.state s m).1 = (u.σ⁻¹ • u.scaled s, u.q s) := by
    refine Prod.ext ?_ hy.binary_q
    dsimp only [u]
    rw [← hy.outer_scaled, smul_smul, inv_mul_cancel₀ hy.σ_pos.ne', one_smul]
    rfl
  rw [he, Core.tide, mul_neg]
  exact s.tide_expansion (q := (u.scaled s, u.q s)) hy.mass hy.σ_pos hy.valid.scaled hy.valid.dom

private lemma H_put (p : V 3) :
    (sys m 3).H ((sys m 3).put s (y.vacant s m) ((y.binary s m).q, p)) =
      s.H m ((y.state s m).1, (y.outer s m).2, p) := by
  rw [put_vacant s m y hy.mass]
  exact s.H_change .A hy.mass _

private lemma rest_energy :
    (sys m 3).Hrest s ((sys m 3).put s (y.vacant s m) ((y.binary s m).q, 0)) =
      Outer.energy (s.kappa m) (y.outer s m) + s.tide m (y.state s m).1 := by
  -- Use the two splittings of the *totalized* potential, thus also at contact.
  have he := (sys m 3).H_eq s ((sys m 3).put s (y.vacant s m) ((y.binary s m).q, 0))
  rw [← eq_sub_iff_add_eq.mp he, hy.H_put, hy.q_put, s.changeQ_self hy.mass, s.H_eq hy.mass]
  simp only [Triple.K, norm_zero]
  unfold Outer.energy Kepler.energy
  rw [show (sys m 3).k s = s.k m from rfl, show (y.state s m).1.1 = (y.outer s m).1 from rfl]
  est

private lemma rest_normalized :
    -y.b - (sys m 3).Hrest s ((sys m 3).put s (y.vacant s m) ((y.binary s m).q, 0)) =
      -((y.toCore m).a s ^ 2) / 2 - (y.toCore m).σ ^ 3 * (y.toCore m).tide s := by
  rw [hy.rest_energy, hy.tide_state, hy.valid.a_sq, ← hy.energy_outer]
  est

private lemma binary_K :
    (y.binary s m).K (s.k m) (-((y.toCore m).a s ^ 2) / 2) = (y.toCore m).a s * y.L - s.k m := by
  rw [binary, hy.osc_valid.K_dilate hy.valid.a_pos,
    show y.osc.L = y.L from hy.valid.elem.L_osc _]

lemma K_join :
    y.K s m = (y.toCore m).factor s *
      (sys m 3).Kjoin s (-y.b) (y.vacant s m) (y.binary s m) := by
  have hc (x : Kepler.Point 3) (k e t : ℝ) :
      x.K k (e - t) = x.K k e + x.radius * t := by
    unfold Kepler.Point.K
    est
  rw [RegSys.Kjoin, hy.rest_normalized, hc,
    show (sys m 3).k s = s.k m from rfl, hy.binary_K, hy.binary_radius]
  exact hy.valid.K_eq

lemma good_iff :
    (sys m 3).Good (-y.b) (y.decode s m) ↔ y.K s m = 0 := by
  rw [decode, hy.joinDom.good_join_iff hy.sys_valid, hy.K_join,
    mul_eq_zero, or_iff_right hy.valid.factor_pos.ne']

lemma angular (hK : y.K s m = 0) :
    regJ (y.decode s m) = mom y.z := by
  rw [regJ_eq_phys hy.mass (hy.good_iff.mpr hK), hy.phys,
    s.J_change _ hy.mass, hy.angular_state]

lemma energy_iff (hr : 0 < (y.binary s m).radius) :
    s.H m (y.state s m) = -y.b ↔ y.K s m = 0 := by
  rw [← hy.good_iff, ← hy.ord_state hr, s.good_ord hy.mass, and_iff_right (hy.state_mem hr)]

lemma K_state (hr : 0 < (y.binary s m).radius) :
    y.K s m = (y.toCore m).factor s * (y.toCore m).rho s * (s.H m (y.state s m) + y.b) := by
  rw [hy.K_join, hy.joinDom.Kjoin_eq hy.sys_valid hr,
    hy.H_put, hy.binary_radius, sub_neg_eq_add, mul_assoc]
  rfl

lemma binary_energy (hK : y.K s m = 0) (hr : 0 < (y.binary s m).radius) :
    Kepler.energy (s.k m) (y.state s m).1.2 (y.state s m).2.2 = (y.toCore m).innerEnergy s := by
  rw [hy.K_join, mul_eq_zero, or_iff_right hy.valid.factor_pos.ne',
    RegSys.Kjoin, hy.rest_normalized,
    hy.binary_valid.K_eq hr, mul_eq_zero, or_iff_right hr.ne', sub_eq_zero] at hK
  exact hK

lemma binary_ecc (hK : y.K s m = 0) (hr : 0 < (y.binary s m).radius) :
    Kepler.ecc (s.k m) (y.state s m).1.2 (y.state s m).2.2 = (y.toCore m).innerEcc s := by
  rewrite [Core.innerEcc, ← hy.binary_energy hK hr, ← hy.binary_q]
  exact hy.valid.elem.ecc_dilate_osc' hy.valid.a_pos (θ := y.θ) (s.k m) hr

/-! ### Regularity -/

lemma eventually_joint : ∀ᶠ z in 𝓝 (m, y), Good s z.1 z.2 := by
  have hc : ContinuousAt (fun z => z.2.r) (m, y) :=
    (nc_r.comp NCAt.id.oscSnd).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hy.pos),
    hy.nc_toCore.continuousAt.eventually hy.nice.eventually]
  exact fun _ => Good.mk

lemma eventually : ∀ᶠ z in 𝓝 y, Good s m z :=
  (continuousAt_const.prodMk continuousAt_id).eventually hy.eventually_joint

lemma nc_rays : NCAt (fun y => rays y.z) y :=
  nc_z.oscPost hy.valid.lat.nc_rays

lemma nc_osc : NCAt osc y :=
  Kepler.ncAt_osc nc_θ nc_L hy.nc_rays.oscSnd.oscFst hy.nc_rays.oscSnd.oscSnd hy.valid.momentum

lemma nc_binary : NCAt (Function.uncurry (binary s)) (m, y) := by
  have ha := hy.nc_toCore.oscPost hy.valid.nc_a
  have ho := (NCAt.id (x := (m, y))).oscSnd.oscPost hy.nc_osc
  exact Kepler.Point.ncAt_dilate ha ho hy.valid.a_pos hy.osc_valid

lemma nc_state (hr : 0 < (y.binary s m).radius) :
    NCAt (Function.uncurry (state s)) (m, y) :=
  (hy.nc_outer.oscFst.oscPair (Kepler.Point.ncAt_q hy.nc_binary)).oscPair
    (hy.nc_outer.oscSnd.oscPair (Kepler.Point.ncAt_p hy.nc_binary hr))

lemma nc_vacant : NCAt (Function.uncurry (vacant s)) (m, y) := by
  have ho := hy.nc_outer
  have hc := (s.ncAt_change .A hy.mass 3).comp (NCAt.id (x := (m, y))).oscFst
  exact hc.clm_apply ((ho.oscFst.oscPair .zero).oscPair (ho.oscSnd.oscPair .zero))

lemma analytic_decode : AnalyticAt ℝ (Function.uncurry (decode s)) (m, y) := by
  have hm := (NCAt.id (x := (m, y))).oscFst.analyticAt
  have hv : ∀ᶠ z in 𝓝 (m, y), (z.2.binary s z.1).Valid :=
    hy.eventually_joint.mono fun _ h => h.binary_valid
  exact (Split.A.familyOn 3).analyticAt_join hm hy.nc_vacant.analyticAt
    hy.nc_binary.analyticAt hy.mass hy.joinDom hv

lemma open_radius (hr : 0 < (y.binary s m).radius) :
    ∀ᶠ z in 𝓝 y, 0 < (z.binary s m).radius := by
  have hu := hy.valid.nc_rho.continuousAt.comp hy.diff_toCore.continuousAt
  rw [hy.binary_radius] at hr
  filter_upwards [hy.eventually, hu.eventually (lt_mem_nhds hr)] with z hz hp
  rw [hz.binary_radius]
  exact hp

end Good
end Raw

/-! ## The edge σ = 0 -/

namespace Shape

abbrev m (x : Shape) := x.1
abbrev w (x : Shape) := x.2.1
abbrev L (x : Shape) := x.2.2.1
abbrev z (x : Shape) := x.2.2.2.1
abbrev b (x : Shape) := x.2.2.2.2

/-- Binary apse angular momentum variable. -/
def l (x : Shape) := (rays x.z).2.2

/-- Binary energy parameter at the edge. -/
def e (x : Shape) := -x.b - x.w ^ 2 / 2

def edge (x : Shape) (v : Pair) : Core := (0, x, v)

/-- Regularity conditions at the edge (open in shape). -/
structure Valid (x : Shape) : Prop where
  mass : x.m.Pos
  lat : LatitudeOK x.z
  momentum : ‖x.l‖ < x.L
  bound : x.e < 0

/-- Also on the constraint at the edge. -/
structure Limit (s : Split) (x : Shape) : Prop extends x.Valid where
  energy : (pole s).e x.m x.L = x.e

variable {s : Split} {x : Shape}

lemma Valid.nice (hx : x.Valid) (s : Split) (v : Pair) :
    (x.edge v).Nice s := by
  refine Core.nice_zero (u := x.edge v) rfl hx.mass hx.lat hx.momentum ?_
  have he : -x.b - x.w ^ 2 / 2 < 0 := hx.bound
  change 0 < x.w ^ 2 / 2 + x.b
  est [he]

lemma e_edge (x : Shape) (s : Split) (v : Pair) : x.e = -(x.edge v).A s := by
  rw [Core.A_zero rfl]
  rw [e, sub_eq_add_neg, neg_add_rev]
  rfl

lemma valid_of_edge {v : Pair} (hx : (x.edge v).Valid s) : x.Valid :=
  ⟨hx.mass, hx.lat, hx.momentum, by rw [e_edge x s v]; exact neg_neg_of_pos hx.pos⟩

lemma Valid.eventually (hx : x.Valid) : ∀ᶠ y in 𝓝 x, Valid y := by
  have hc : ContinuousAt (fun y => y.edge 0) x :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  exact (hc.eventually (hx.nice .A 0).toValid.eventually).mono fun _ hy => valid_of_edge hy

namespace Limit
variable (hx : x.Limit s)
include hx

lemma D (v) : (x.edge v).D s = 0 := by
  change x.w ^ 2 / 2 + ((pole s).e x.m x.L + x.b) = 0
  rw [hx.energy, e]
  est

lemma K (v) : (x.edge v).K s = 0 :=
  (Core.K_zero (u := x.edge v) rfl).trans (hx.D v)

lemma scale (v) :
    s.k x.m = (x.edge v).a s * x.L ∧
    x.e = -((x.edge v).a s ^ 2) / 2 := by
  have hu := (hx.toValid.nice s v).toValid
  have he := hu.K_eq
  rw [hx.K, show (x.edge v).σ = 0 from rfl, zero_pow (by decide), zero_mul,
    mul_zero, add_zero] at he
  have hk := (mul_eq_zero.mp he.symm).resolve_left hu.factor_pos.ne'
  refine ⟨(sub_eq_zero.mp hk).symm, ?_⟩
  rw [x.e_edge s v, hu.a_sq]
  est

lemma gamma (v) :
    Kepler.gamma (s.k x.m) x.e x.l = (x.edge v).delta / x.L := by
  have hu := (hx.toValid.nice s v).toValid
  rw [(hx.scale v).1, (hx.scale v).2]
  exact hu.elem.gamma_eq hu.a_pos

lemma noncirc : 0 < Kepler.gamma (s.k x.m) x.e x.l := by
  have hu := (hx.toValid.nice s 0).toValid
  rw [hx.gamma 0]
  exact div_pos hu.delta_pos hu.L_pos

lemma apo (v) :
    Kepler.apo (s.k x.m) x.e x.l =
      (x.L + (x.edge v).delta) / (x.edge v).a s := by
  have hu := (hx.toValid.nice s v).toValid
  rw [(hx.scale v).1, (hx.scale v).2]
  exact hu.elem.apo_eq hu.a_pos

lemma innerEnergy (v) : (x.edge v).innerEnergy s = x.e := by
  rw [Core.innerEnergy, (hx.scale v).2, show (x.edge v).σ = 0 from rfl,
    zero_pow (by decide), zero_mul, sub_zero]

lemma innerEcc (v) : (x.edge v).innerEcc s =
    -Kepler.gamma (s.k x.m) x.e x.l • (rays x.z).2.1 := by
  have hu := (hx.toValid.nice s v).toValid
  have hs : (x.edge v).k s = (x.edge v).a s * x.L := (hx.scale v).1
  rw [Core.innerEcc, innerEnergy hx, hx.gamma v, (hx.scale v).2, neg_div,
    neg_add_cancel, zero_smul, zero_sub, smul_neg, neg_smul, smul_smul, hs,
    inv_mul_eq_div, mul_div_mul_left _ _ hu.a_pos.ne']
  rfl

end Limit

/-- Collinear base data, parametrized by masses, (signed) outer speed, minus energy. -/
def axial (s : Split) (m : M) (w b : ℝ) : Shape :=
  (m, w, (pole s).action m b w, 0, b)

lemma axial_limit (s : Split) {m : M} {w b : ℝ} (hm : m.Pos)
    (hb : 0 < w ^ 2 + 2 * b) : (axial s m w b).Limit s where
  mass := hm
  lat := lat_zero
  bound := by
    change -b - w ^ 2 / 2 < 0
    est [hb]
  momentum := by
    change ‖(rays 0).2.2‖ < s.k m / _
    rw [rays_zero]
    exact lt_of_eq_of_lt (norm_zero) (div_pos (s.k_pos hm) (Real.sqrt_pos.mpr hb))
  energy := by
    change -(s.k m) ^ 2 / (2 * (s.k m / √(w ^ 2 + 2 * b)) ^ 2) = -b - w ^ 2 / 2
    rw [div_pow, Real.sq_sqrt hb.le]
    est [hb, s.k_pos hm]

end Shape

/-! ## Hitting collinear probes

The filter from `EscapeDefs` describes measurements along an outer collinear
axis, at binary stationarity with limiting binary radius the rectilinear
apocenter value. Thus a probe already gives enough information to assign
oscillator coordinates directly. At θ = 0 there is no compensating
flow. The probe energy equation then gives the oscillator shell exactly.
-/

def probeScale (s : Split) (m : M) (b : ℝ) (v : Probe) :=
  √(2 * (v.2.1 ^ 2 / 2 + b - s.kappa m * v.1⁻¹))

def probeL (s : Split) (m : M) (b : ℝ) (v : Probe) :=
  probeScale s m b v * v.2.2 / 2

def probeShape (s : Split) (m : M) (b : ℝ) (v : Probe) : Shape :=
  (m, v.2.1, probeL s m b v, 0, b)

/-- The raw oscillator point over a probe. For hits use arbitrary θ with cos θ = 1. -/
def probe (s : Split) (m : M) (b : ℝ) (v : Probe) (θ t : ℝ) : Raw :=
  ((v.1, v.2.1), ((θ, probeL s m b v), 0), t, b)

lemma probe_core (s : Split) (m : M) (b : ℝ) (v : Probe) (θ t : ℝ) (hc : Real.cos θ = 1) :
    (probe s m b v θ t).toCore m = (v.1⁻¹, probeShape s m b v, 1, 0) := by
  have hs : Real.sin θ = 0 := by est [hc, Real.sin_sq_add_cos_sq θ]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext hc hs))

namespace Probing
variable {s : Split} {m : M} {b w : ℝ}

local notation "P" => Probe.filter 3 s m (-b) w

lemma tendsto_r : Tendsto (·.1) P atTop := tendsto_fst.mono_left inf_le_left

lemma tendsto_σ : Tendsto (fun v => v.1⁻¹) P (𝓝 0) := tendsto_r.inv_tendsto_atTop

private lemma tendsto_snd :
    Tendsto (·.2) P (𝓝 w ×ˢ 𝓝 (2 * s.k m / (w ^ 2 + 2 * b))) := by
  unfold Probe.filter
  rw [mul_neg, sub_neg_eq_add, nhds_prod_eq]
  exact Filter.tendsto_snd.mono_left inf_le_left

lemma tendsto_p : Tendsto (·.2.1) P (𝓝 w) := tendsto_snd.fst

lemma tendsto_L (hb : 0 < w ^ 2 + 2 * b) :
    Tendsto (probeL s m b) P (𝓝 ((pole s).action m b w)) := by
  have h : Tendsto (probeScale s m b) P (𝓝 (√(w ^ 2 + 2 * b))) := by
    have he : w ^ 2 + 2 * b = 2 * (w ^ 2 / 2 + b - s.kappa m * 0) := by est
    rw [he]
    exact ((((tendsto_p.pow 2).div_const 2).add_const b).sub
      (tendsto_σ.const_mul _)).const_mul 2 |>.sqrt
  have he : (pole s).action m b w =
      √(w ^ 2 + 2 * b) * (2 * s.k m / (w ^ 2 + 2 * b)) / 2 := by
    change s.k m / √(w ^ 2 + 2 * b) = _
    est [hb]
  rw [he]
  exact (h.mul tendsto_snd.snd).div_const 2

lemma tendsto_shape (hb : 0 < w ^ 2 + 2 * b) :
    Tendsto (probeShape s m b) P (𝓝 (Shape.axial s m w b)) :=
  tendsto_const_nhds.prodMk_nhds (tendsto_p.prodMk_nhds
    ((tendsto_L hb).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)))

private lemma axial {u : Core} (hu : u.Valid s) (hz : u.z = 0) :
    u.a s = √(2 * (u.p ^ 2 / 2 + u.b - u.κ s * u.σ)) ∧ u.delta = u.L := by
  have ho : u.lam = 0 := by rw [Core.lam, hz, rays_zero]
  have hi : u.l = 0 := by rw [Core.l, hz, rays_zero]
  constructor
  · rw [Core.a, Core.A, Core.centrifugal, ho, norm_zero, sq (0 : ℝ), zero_mul,
      zero_div, mul_zero, add_zero]
  · rw [Core.delta, Kepler.oscDelta, hi, norm_zero, sq (0 : ℝ), zero_mul, sub_zero,
      Real.sqrt_sq hu.L_pos.le]

private lemma radius {v : Probe} {θ t : ℝ}
    (hy : Raw.Good s m (probe s m b v θ t)) (hc : Real.cos θ = 1) :
    ((probe s m b v θ t).binary s m).radius = v.2.2 := by
  let u := (probe s m b v θ t).toCore m
  have ha := axial hy.valid rfl
  rw [hy.apse_radius hc, ha.2]
  change (probeScale s m b v * v.2.2 / 2 + probeScale s m b v * v.2.2 / 2) / u.a s = _
  have he : u.a s = probeScale s m b v := ha.1
  rw [← he]
  exact (div_eq_iff hy.valid.a_pos.ne').mpr (by est)

private lemma state {v : Probe} {θ t : ℝ}
    (hy : Raw.Good s m (probe s m b v θ t)) (hc : Real.cos θ = 1) :
    (probe s m b v θ t).state s m = Probe.pt 3 v := by
  rw [hy.apse_state hc, radius hy hc, show (probe s m b v θ t).z = 0 from rfl, rays_zero]
  simp only [apoState, smul_zero, add_zero]
  rfl

lemma hits (hm : m.Pos) (hb : 0 < w ^ 2 + 2 * b) :
    ∀ᶠ v in P, 0 ≤ v.2.1 ∧ ∀ θ t, Real.cos θ = 1 →
      let y := probe s m b v θ t
      y.Good s m ∧ y.K s m = 0 ∧ y.decode s m = s.ord m (Probe.pt 3 v) := by
  have hc : Tendsto (fun v => (v.1⁻¹, probeShape s m b v, 1, 0)) P
      (𝓝 ((Shape.axial s m w b).edge (1, 0))) :=
    tendsto_σ.prodMk_nhds ((tendsto_shape hb).prodMk_nhds tendsto_const_nhds)
  have hn := ((Shape.axial_limit s hm hb).toValid.nice s (1, 0)).eventually
  filter_upwards [tendsto_r.eventually (eventually_gt_atTop 0), hc.eventually hn,
    (show _ ∈ P from (inf_le_right : P ≤ _) (mem_principal_self _))] with v hr hs hv
  refine ⟨hv.1, fun θ t he => ?_⟩
  have hy : Raw.Good s m (probe s m b v θ t) :=
    ⟨hr, by rw [probe_core _ _ _ _ _ _ he]; exact hs⟩
  have hp := hy.radius_pos_apse he
  dsimp only
  refine ⟨hy, ?_, ?_⟩
  · rw [← hy.energy_iff hp, state hy he]
    exact hv.2.2
  · rw [← hy.ord_state hp, state hy he]

end Probing
end OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
