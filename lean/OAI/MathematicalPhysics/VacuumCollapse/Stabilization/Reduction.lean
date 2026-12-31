module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWardProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Damping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.GateEinsteinScale
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reduction

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Reading the reduced variables as in Ha2.1 of IV

Bridge lemmas (at the level of general setup data; independent of the constructions).

* `x_integrand`, `C_formula`: literal constraint, X-sensors linear in γ.
* `B_formula`: stress-density version of the B operator.
* `F_formula`: residual, via its pushforward to g; normalized so coefficient
  of ∂t² is identity (see also `psym_decode`).

For auxiliary and linearized equations see `Ha.WardAPI`, `GeometryAPI`,
`ReducedAPI`, `ListenOK.evalξ`.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Matrix SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced Stabilization.Branching.Ha
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

variable {s : Scene} {c : Cyl.Ch} {u : Ground G} {x : X}

open SmoothBranching.PDE.Ein (Settings damping background contractGamma)

/-- The X-sensor pairing, wherever computed on good chart data, is a
linear sensor on the unit-determinant shape. -/
public theorem x_integrand {a : Setup} {pad} (h : a.Timed pad)
    (hg : Good (u.uncurry x)) (i) :
    (a.recvX i).uncurry x ⬝ᵥ u.uncurry x =
      (a.recvX i).uncurry x ⬝ᵥ shapeL (unitDet (met u x)) := by
  rw [met, ← encode_sub_scale, encode_decode hg, dotProduct_sub, dotProduct_smul,
    scale, dotProduct_single, Ground.uncurry, h.scale, zero_mul, smul_zero, sub_zero]

private theorem after (s : Scene) (u : Ground G) (x : X) :
    ((s.env u).uncurry x).1.1 = s.setup.localS.uncurry x +
      PDE.Ein.target ((push s.setup.span s.setup.nx s.setup.sendX (s.setup.readX u)).uncurry x) :=
  orthodox.env_S s u _ _

private theorem scale_derivs (hp : s.paint = Paint.basic c.sgn) (u : Ground G) (x : X) :
    ((s.env u).uncurry x).2.1.1 = grad (seam c) x := by
  have h (m) : s.actDell m = 0 := by
    rw [Scene.actDell, hp]
    funext t
    exact smul_zero _
  exact (orthodox.env_dell s u (x 0) (sp x)).trans (by
    rw [h, Pi.zero_apply, Pi.zero_apply, add_zero, hp, grad_seam]; rfl)

/-- Literal constraint. `m` is the physical metric, `g` the rescaled
metric at the evaluation point. The fixed density factor is absorbed into T.
See `x_integrand` for the sensor. -/
public theorem C_formula [ReducedAPI]
    (hp : s.paint = Paint.basic c.sgn)
    (hu : DifferentiableAt ℝ u.uncurry x) (hg : Good (u.uncurry x)) :
    let g := met u x
    let m := fun y => mat (gland c u y)
    let Γ := fun a => of fun i j => Coord.christ m x a i j
    let l := s.setup.localS.uncurry x
    let ICov := push s.setup.span s.setup.nx s.setup.sendX (s.setup.readX u)
    (s.C u).uncurry x =
      g *ᵥ (contractGamma g Γ - contractGamma g (background l) - damping l g) +
        l.1 + ICov.uncurry x := by
  intro g m Γ l ix
  rw [Scene.C_point_pb, constraint, Reduced.C_phys
      (s := fun _ => l + PDE.Ein.target (ix.uncurry x)) (after ..)
      (scale_derivs hp ..) ((seam_cd (n := 1) c).differentiableAt one_ne_zero) hu hg]
  change PDE.Ein.gauge _ (m x) (grad m x) = _
  rw [PDE.Ein.gauge, PDE.Ein.gaugePrincipal_eq (g := m) (isSymm_mat _) (gland_det c hg),
    gaugeBase_add_target, PDE.Ein.gaugeBase]
  have e : m x = Real.exp (seam c x) • g := mat_gland ..
  have h := Real.exp_pos (seam c x)
  rw [e, PDE.Ein.contractGamma_smul h, PDE.Ein.contractGamma_smul h, PDE.Ein.damping_smul h,
    ← smul_add, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_smul, smul_inv_smul₀ h.ne',
    smul_inv_smul₀ h.ne', mulVec_add, mulVec_sub, mulVec_sub]
  abel

@[expose] public section

/-- Local part of Ha2.1 B, covariant convention. -/
def localB (l : Settings) (g : M) (j : Jet1 X) : G :=
  let deriv := PDE.Ein.symGrad j.2 - ∑ k, j.1 k • background l k
  (-rev (ten g) (ten deriv)) +
    (2⁻¹ : ℝ) • (symGauge (g *ᵥ damping l g) *ᵥ j.1)

/-- Ha2.1 B, including C-delays. -/
def covB (s : Scene) (u : Ground G) (w : Ground X) (x : X) : G :=
  localB (s.setup.localS.uncurry x) (met u x) (j1 w.uncurry x) +
    (push s.setup.span s.setup.nc s.setup.sendC (s.setup.readC w)).uncurry x

end

private theorem ten_feed (l : Settings) {g : G} (hg : (mat g).det ≠ 0) (w : X) :
    ten (PDE.Ein.feed l (mat g) w) = ten (∑ k, w k • background l k) +
      (2⁻¹ : ℝ) • rev g (symGauge (mat g *ᵥ damping l (mat g)) *ᵥ w) := by
  have e (v : X) :
      symmMat (vecMulVec v w) = (2⁻¹ : ℝ) • mat (symGauge v *ᵥ w) := by
    rw [symmMat_apply]
    congr 1
    ext i j
    rw [mat_apply, symGauge_ix]
    rfl
  rw [feed_formula, map_add, map_sub, e, map_smul, symmMat_of_isSymm (isSymm_mat _),
    map_sub, map_smul, map_smul, ten_mat, ten_mat, rev, tr_symGauge,
    inv_mv hg, dotProduct_comm w]
  module

private theorem rev_sub (g h k) : rev g (h - k) = rev g h - rev g k :=
  eq_sub_iff_add_eq.mpr (by rw [← rev_add, sub_add_cancel])

private theorem Bfun_formula (l : Settings) {g : G} (hg : (mat g).det ≠ 0) (j) :
    Bfun l g j = raise g *ᵥ localB l (mat g) j := by
  rw [Bfun, dewitt_mulVec, smul_smul, neg_mul, mul_inv_cancel₀ two_ne_zero, neg_one_smul,
    ← mulVec_neg]
  congr 1
  rw [map_sub, ten_feed l hg, sub_add_eq_sub_sub, rev_sub, rev_smul, rev_rev hg, neg_sub',
    sub_neg_eq_add, localB]
  rw [ten_mat, map_sub]

private theorem localB_congr {l k : Settings} (e : l.2 = k.2)
    (g : G) {r : ℝ} (hr : 0 < r) (j) :
    localB l (mat g) j = localB k (r • mat g) j := by
  simp only [localB, map_smul, rev_smul_left hr.ne', PDE.Ein.damping_smul hr]
  rw [smul_mulVec, mulVec_smul, smul_inv_smul₀ hr.ne']
  simp only [background, damping, e]

/-- Internal B is converted to a dual tensor density. -/
public theorem B_formula (hg : Good (u.uncurry x)) (s : Scene) (w : Ground X) :
    (s.B u w).uncurry x = raise (body (u.uncurry x)) *ᵥ covB s u w x := by
  have he : ((s.env u).uncurry x).1.1.2 = (s.setup.localS.uncurry x).2 := by
    rw [after]; exact add_zero _
  rw [covB, mulVec_add, ← Ground.uncurry_j1]
  change Bfun ((s.env u).uncurry x).1.1 (body (u.uncurry x)) (w.j1.uncurry x) +
    sendRaise (u.uncurry x) _ = _
  rw [Bfun_formula _ hg.det_ne, localB_congr he _ (Real.exp_pos (2 * size (u.uncurry x))),
    sendRaise_apply]
  rfl

private theorem undo_density {u : G} (hg : Good u) (f t)
    (h : normE u *ᵥ f = raise (body u) *ᵥ t) :
    fderiv ℝ decode u f =
      ((-2 : ℝ) / (decode u)⁻¹ 0 0) • mat (rev (ten (decode u)) t) := by
  rw [normE, smul_mulVec, ← mulVec_mulVec, dewitt_mulVec, smul_smul, ← mulVec_smul] at h
  rw [← mv_inj (raise_det hg.det_ne) h, fderiv_decode, decode, map_smul, ten_mat,
    rev_smul_left (Real.exp_ne_zero _), rev_smul, rev_rev hg.det_ne, map_smul, smul_smul,
    PDE.Ein.mat_inv_smul (Real.exp_pos _), Matrix.smul_apply, smul_eq_mul]
  rw [show (mat (body u))⁻¹ 0 0 = -(den u) from (neg_neg _).symm]
  congr 1
  field_simp [Real.exp_ne_zero, hg.den_pos.ne']

/-- Pushforward of the residual in the internal coordinates U. -/
public theorem F_formula [GeometryAPI] [ReducedAPI]
    (h : Shape 4 s) (hp : s.paint = Paint.basic c.sgn) (hn : s.setup.na = 0)
    (hu : ContDiffAt ℝ 2 u.uncurry x) (hg : Good (u.uncurry x)) :
    let g := met u x
    let m := fun y => mat (gland c u y)
    let E := ten (Coord.einstein m x)
    (dmet u (s.F u)) x =
      ((-2 : ℝ) / g⁻¹ 0 0) • mat (rev (ten g) (E + covB s u (s.C u) x)) := by
  apply undo_density hg
  rw [← NE_point_pb, Scene.ward_two h hp hu hg, Scene.alloc_eq_zero hn]
  change weft _ _ _ + _ - 0 = _
  rw [sub_zero, weft, ein_einstein (gland_cd _ hu) (gland_det _ hg), zero_smul, add_zero,
    B_formula hg, mulVec_add]
  have e : raise (gland c u x) = raise (body (u.uncurry x)) := raise_smul (Real.exp_ne_zero _) _
  rw [e]

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reduction
