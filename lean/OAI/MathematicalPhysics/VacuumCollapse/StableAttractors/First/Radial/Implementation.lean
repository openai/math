module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Config
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Model.Light
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.IrreducibleDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionGasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Packing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality

/-!
# Spherical equations

Verifies the two differential equations on the spacetime constructed
from radial ODEs:

* The Ricci components in a null frame are as prescribed by the
  matter functionals, with trace zero. (The identification with
  spacetime gas moments follows separately, at the end of this file.)
* Transport of the gas in the spacetime metric.

For both we enter radial null coordinates on overlapping charts:
we use C³ coordinates; the metric is a conformal multiple of a
product. The equations hold through (including) both horizons.

For gas moments see `Spot.moment_probe` (computation in lowered
frame) and finally `Good.equation`. For transport see
`Photon.radial` and `Good.bright_tr`.

Finally make parameter choices, to be passed to the APIs.
See [V].
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false
open scoped Accelerate FastAdditive
set_option synthInstance.maxSize 512
@[expose] public section
noncomputable section

section
namespace Model
open scoped Entries Est Price

open Set Filter Real Red
open Cyl (Side)
open scoped Topology Rules

variable {m : Model} {i : Side} {x u : X 4} {F : Axle}

/-! ## Radial null chart

In coordinates `(u,y,θ,ϕ)` set

    τ = u − height y,   Ω = exp τ.

Via `Ψ` these correspond to −log r and 1/r. The metric here is

    Ω⁻² [2q du² − 2 du dy + dθ² + cos² θ dϕ²].

Thus u is null. We work on `Patch` (y in domain for this side);
at a point of interest we can arrange θ,ϕ = 0 (`Equator`).
-/

def τ (m : Model) (i : Side) (u : X 4) :=
  u 0 - m.height i (u 1)

def dτ (m : Model) (i : Side) (u v : X 4) :=
  v 0 - (m.st i (u 1)).l * v 1

def Ω (m : Model) (i : Side) (u : X 4) := exp (m.τ i u)

lemma Ω_ne (m : Model) (i u) : m.Ω i u ≠ 0 := exp_ne_zero _

private lemma moveCos {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : D → ℝ} {x v : D} {y w : ℝ} (h : Moves g x v y w) :
    Moves (fun x => cos (g x)) x v (cos y) (w * -sin y) :=
  h.deriv (hasDerivAt_cos y)

private lemma moveSin {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : D → ℝ} {x v : D} {y w : ℝ} (h : Moves g x v y w) :
    Moves (fun x => sin (g x)) x v (sin y) (w * cos y) :=
  h.deriv (hasDerivAt_sin y)

attribute [local est] moveCos moveSin

namespace Axle

def angle (F : Axle) (u : X 4) :=
  cos (u 2) • (cos (u 3) • F.n + sin (u 3) • F.f) + sin (u 2) • F.e

def dangle (F : Axle) (u v : X 4) :=
  (-v 2 * sin (u 2)) • (cos (u 3) • F.n + sin (u 3) • F.f)
  + (cos (u 2) * v 3) • (-sin (u 3) • F.n + cos (u 3) • F.f)
  + (v 2 * cos (u 2)) • F.e

lemma angle_sq (F : Axle) (u) : F.angle u ⬝ᵥ F.angle u = 1 := by
  entries (defs := [angle])
    [F.nn, F.ne', F.nf, F.ee, F.ef, F.ff, sin_sq_add_cos_sq (u 3), sin_sq_add_cos_sq (u 2)]

lemma move_angle (F : Axle) (u v) :
    Moves F.angle u v (F.angle u) (F.dangle u v) := by
  unfold angle dangle; est_core <;> entries

lemma angle_reg (F : Axle) (u) :
    CAt 3 F.angle u := by unfold angle; est

lemma angle_unit (F : Axle) (u) : len (F.angle u) = 1 := by
  price only [len_sq_dot (F.angle u), len_nonneg (F.angle u), F.angle_sq u]

lemma dot_dangle (F : Axle) (u v w) :
    F.dangle u v ⬝ᵥ F.dangle u w = v 2 * w 2 + cos (u 2)^2 * v 3 * w 3 := by
  entries (defs := [dangle])
    [F.nn, F.ne', F.nf, F.ee, F.ef, F.ff, sin_sq_add_cos_sq (u 3), sin_sq_add_cos_sq (u 2)]

end Axle

/-- Coordinates to spacetime. -/
def Ψ (m : Model) (i : Side) (F : Axle) (u : X 4) :=
  m.event (m.τ i u) (axis i (u 1)) (F.angle u)

structure Patch (m : Model) (i : Side) (u : X 4) : Prop extends m.Good where
  patch_mem : u 1 < m.top i

def Equator (u : X 4) := u 2 = 0 ∧ u 3 = 0

lemma Spot.patch (h : m.Spot i x F) :
    ∃ u, m.Patch i u ∧ Equator u ∧ m.Ψ i F u = x := by
  let u : X 4 := ![m.σ x + m.height i (m.rel i x), m.rel i x, 0, 0]
  refine ⟨u, ⟨h.toGood, h.mem⟩, ⟨rfl, rfl⟩, ?_⟩
  unfold Ψ
  rw [show m.τ i u = m.σ x by entries +deep (defs := [τ, u])]
  simp [u, Axle.angle, ← h.normal_eq, h.rebuild]

namespace Patch
variable (h : m.Patch i u)
include h

lemma evPatch : ∀ᶠ v in 𝓝 u, m.Patch i v :=
  ((continuous_apply (1 : Fin 4)).continuousAt.eventually (gt_mem_nhds h.patch_mem)).mono
    fun _ hv => ⟨h.toGood, hv⟩

lemma τ_reg : CAt 3 (m.τ i) u := by
  have a : CAt 3 (m.height i) (u 1) :=
    space 3 (h.family.height (t := 0) h.patch_mem).1 (by decide)
  unfold τ; est

lemma Ω_reg : CAt 2 (m.Ω i) u := by unfold Ω; est [h.τ_reg]

lemma Ψ_reg (F) : CAt 3 (m.Ψ i F) u := by
  have a : CAt 3 m.T (axis i (u 1)) := space 3 (h.family.T 0 _) (by decide)
  have b : CAt 3 m.L (axis i (u 1)) := space 3 (h.family.L 0 _) (by decide)
  unfold Ψ event axis
  unfold axis at a b
  est [h.τ_reg, F.angle_reg]

lemma coord_Ψ (F) : m.coord (m.Ψ i F u) = axis i (u 1) :=
  h.coord_event _ _ (F.angle_unit u)

lemma normal_Ψ (F) : normal (m.Ψ i F u) = F.angle u :=
  h.normal_event _ _ (F.angle_unit u)

lemma rel_Ψ (F) : m.rel i (m.Ψ i F u) = u 1 := by
  rw [rel, h.coord_Ψ, axis_axis]

lemma here_Ψ (F) : m.here i (m.Ψ i F u) = m.st i (u 1) := by
  rw [here, h.rel_Ψ]

lemma r_Ψ (F) : m.r (m.Ψ i F u) = (m.Ω i u)⁻¹ := by
  rw [r, Ψ, h.σ_event _ _ (F.angle_unit u), exp_neg, Ω]

lemma on_Ψ (F) : m.On i (m.Ψ i F u) :=
  ⟨h.at_event _ _ (F.angle_unit u), (h.rel_Ψ F).symm ▸ h.patch_mem⟩

lemma tan (F v) : normal (m.Ψ i F u) ⬝ᵥ F.dangle u v = 0 := by
  rw [h.normal_Ψ]
  exact tangent (F.move_angle ..) (.of_forall F.angle_unit)

lemma move_τ (v) :
    Moves (m.τ i) u v (m.τ i u) (m.dτ i u v) := by
  unfold τ dτ
  have a := (Moves.id u v).apply 1
  est_core [a.deriv (h.family.height (t := 0) h.patch_mem).2] <;> entries

lemma jacobian (F v) :
    (jac (m.Ψ i F) u).mv v = (m.Ω i u)⁻¹ • m.frame i (m.Ψ i F u)
      (dir i * (v 1 - (m.st i (u 1)).q * v 0)) (dir i * v 0) (F.dangle u v) := by
  rw [frame, enc, h.coord_Ψ, h.normal_Ψ, h.here_Ψ, Ω, ← exp_neg, jac_mv]
  unfold Ψ
  rw [(h.event (h.move_τ v)
    (Rules.moveAxis (i := i) ((Moves.id u v).apply 1))
    (F.move_angle ..)).velocity]
  entries (defs := [vec, dτ]) [dir_sq i]

end Patch

def nullform : Mat 4 :=
  ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

def azimuth : Mat 4 :=
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1]]

def productMetric (m : Model) (i : Side) (u : X 4) : Mat 4 :=
  gram + (2*(m.st i (u 1)).q) • nullform + (cos (u 2)^2 - 1) • azimuth

def localMetric (m : Model) (i : Side) (u : X 4) :=
  ((m.Ω i u)⁻¹)^2 • m.productMetric i u

/-- The local form of the metric. -/
lemma Patch.pull (h : m.Patch i u) (F) :
    pullMetric (m.Ψ i F) m.g u = m.localMetric i u := by
  unfold pullMetric
  apply Mat.ext_bil; intro v w
  rw [Mat.pull_bil, h.jacobian, h.jacobian]
  rw [Mat.bil_smul_left, Mat.bil_smul_right,
    (h.on_Ψ F).metric_frame _ _ _ _ (h.tan ..) (h.tan ..), F.dot_dangle]
  entries (defs := [localMetric, productMetric, gram, nullform, azimuth]) [dir_sq i]

/-- Null frame, normalized for product metric; in chart coordinates at equator. -/
def liftFrame (m : Model) (i : Side) (u : X 4) : Mat 4 :=
  ![![0, dir i, 0, 0], ![dir i, dir i*(m.st i (u 1)).q, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

lemma Patch.lift (h : m.Patch i u) (e : Equator u) (F) :
    (jac (m.Ψ i F) u).mm (m.liftFrame i u) = (m.Ω i u)⁻¹ • m.basis i (m.Ψ i F u) F := by
  apply Mat.ext_mv; intro v
  rw [Mat.mm_mv, h.jacobian, Mat.smul_mv, basis_mv]
  congr 2
  · entries (defs := [liftFrame]) [dir_sq i]
  · entries (defs := [liftFrame]) [dir_sq i]
  · simp only [Axle.dangle, e.1, e.2, sin_zero, cos_zero]
    entries (defs := [liftFrame, Axle.planar])

lemma Equator.product (e : Equator u) (m : Model) (i) :
    m.productMetric i u = gram + (2*(m.st i (u 1)).q) • nullform := by
  simp [productMetric, e.1]

lemma Patch.metricAt (h : m.Patch i u) (e : Equator u) : MetricAt 2 (m.productMetric i) u := by
  refine ⟨?_, .of_forall fun _ => ?_, ?_⟩
  · have a : CAt 2 (fun y => (m.st i y).q) (u 1) :=
      space 2 (h.family.reg (t := 0) h.patch_mem).q (by decide)
    have b : CAt 2 (fun y => (m.st i (y 1)).q) u :=
      a.comp (f := fun y => y 1) u (by fun_prop)
    unfold productMetric; est
  · entries (defs := [productMetric, gram, nullform, azimuth])
  · have : (m.productMetric i u).det = -1 := by
      rw [e.product]; entries (defs := [gram, nullform])
    rw [this]; norm_num

lemma Patch.regular (h : m.Patch i u) (e : Equator u) (F) :
    (jac (m.Ψ i F) u).det ≠ 0 := by
  suffices a : (m.localMetric i u).det ≠ 0 by
    rw [← h.pull F, pullMetric, Mat.det_pull] at a
    exact mt (by intro eq; rw [eq]; simp) a
  exact ((h.metricAt e).isMetric.smul (pow_ne_zero _ (inv_ne_zero (m.Ω_ne i u)))).det

lemma Patch.pull_germ (h : m.Patch i u) (F) :
    pullMetric (m.Ψ i F) m.g =ᶠ[𝓝 u] m.localMetric i :=
  h.evPatch.mono fun _ hv => hv.pull F

/-! ## Curvature

Second jets of Ω and product metric at equator, using q′ = −k and
the ODEs for l and k (RHSs `dl`, `dk`).
-/

def ddΩ (m : Model) (i : Side) (u v w : X 4) :=
  (m.dτ i u v * m.dτ i u w - (m.st i (u 1)).dl * v 1 * w 1) * m.Ω i u

def dProd (m : Model) (i : Side) (u v : X 4) :=
  (-2 * (m.st i (u 1)).k * v 1) • nullform +
    (-2 * cos (u 2) * sin (u 2) * v 2) • azimuth

def ddProd (m : Model) (i : Side) (u v w : X 4) :=
  (-2 * (m.st i (u 1)).dk * v 1 * w 1) • nullform +
    (-2 * v 2 * w 2) • azimuth

namespace Patch
variable (h : m.Patch i u)
include h

lemma move_Ω (v) :
    Moves (m.Ω i) u v (m.Ω i u) (m.dτ i u v * m.Ω i u) :=
  Rules.moveExp (h.move_τ v)

lemma pd_Ω (j : Fin 4) : pd j (m.Ω i) u = m.dτ i u (Pi.single j 1) * m.Ω i u :=
  (h.move_Ω _).velocity

lemma move_prod (v) :
    Moves (m.productMetric i) u v (m.productMetric i u) (m.dProd i u v) := by
  have a := ((Moves.id u v).apply 1).deriv (h.sound h.patch_mem).dq
  unfold productMetric dProd
  est_core <;> entries

lemma pd_prod (j : Fin 4) :
    pd j (m.productMetric i) u = m.dProd i u (Pi.single j 1) :=
  (h.move_prod _).velocity

variable (t : m.through i (u 1)) (e : Equator u)
include t

lemma pd_pd_Ω (j k : Fin 4) :
    pd j (pd k (m.Ω i)) u = m.ddΩ i u (Pi.single j 1) (Pi.single k 1) := by
  have b (v w) : Moves (fun u => m.dτ i u w * m.Ω i u) u v (m.dτ i u w * m.Ω i u)
      (m.ddΩ i u v w) := by
    have a := ((Moves.id u v).apply 1).deriv ((h.sound h.patch_mem).dl t)
    unfold dτ
    est_core [h.move_Ω v] <;> entries (defs := [ddΩ, dτ])
  exact ((b ..).congr (h.evPatch.mono fun _ hv => hv.pd_Ω k)).velocity

include e

lemma pd_pd_prod (j k : Fin 4) :
    pd j (pd k (m.productMetric i)) u =
      m.ddProd i u (Pi.single j 1) (Pi.single k 1) := by
  have b (v w) : Moves (fun u => m.dProd i u w) u v (m.dProd i u w) (m.ddProd i u v w) := by
    have a := ((Moves.id u v).apply 1).deriv ((h.sound h.patch_mem).dk t)
    unfold dProd ddProd
    est_core
    · rfl
    rw [e.1, sin_zero, cos_zero]
    entries
  exact ((b ..).congr (h.evPatch.mono fun _ hv => hv.pd_prod k)).velocity

end Patch

lemma Equator.inverse (e : Equator u) (m : Model) (i) :
    (m.productMetric i u).inv =
      ![![0, -1, 0, 0], ![-1, -2*(m.st i (u 1)).q, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  apply Mat.inv_eq_left_inv
  rw [e.product]
  entries (defs := [gram, nullform])

lemma On.metricAt (h : m.On i x) : MetricAt 2 m.g x :=
  ⟨(h.g_reg h.ne).of_le (by decide), h.evAt.mono fun _ ha => ha.symm, h.lorentz.det⟩

def source (s : State) : Mat 4 :=
  ![![2*s.D, s.c, 0, 0], ![s.c, 2*s.j, 0, 0], ![0, 0, s.c, 0], ![0, 0, 0, s.c]]

/-- Ricci components in null frame via conformal transformation,
direct evaluation for product metric, and the constraints. -/
lemma Patch.ric (h : m.Patch i u) (e : Equator u) (t : m.through i (u 1)) :
    (StableAttractors.ric (m.localMetric i) u).pull (m.liftFrame i u) = source (m.st i (u 1)) := by
  have b := (h.sound h.patch_mem).exact' t
  have c : cos (u 2) = 1 := by rw [e.1, cos_zero]
  have s : sin (u 2) = 0 := by rw [e.1, sin_zero]
  have a := h.metricAt e
  unfold localMetric
  rw [ric_conformal a h.Ω_reg (m.Ω_ne i u), Nat.cast_ofNat]
  entries (gb := 1)
    (defs := [box, hess, gradCov, christ, productMetric, gram, azimuth, nullform,
      dτ, dProd, ddΩ, ddProd, liftFrame, source, State.dp, State.p, State.dl])
    (rw := [ric_riem a.det, riem_formula a, h.pd_pd_prod t e, h.pd_prod, h.pd_pd_Ω t,
      h.pd_Ω, e.inverse m i, c, s])
    [m.Ω_ne i u, dir_sq i, b.dk_eq, b.dp_eq, b.q_dp]

/-- Transfer across chart. -/
lemma Spot.curvature (h : m.Spot i x F) (t : x 0 ≤ lip * len x) :
    (ric m.g x).pull (m.basis i x F) = ((m.r x)^2)⁻¹ • source (m.here i x) := by
  obtain ⟨u, p, e, rfl⟩ := h.patch
  have a := h.through.mp t
  rw [p.rel_Ψ] at a
  rw [p.here_Ψ, ← p.ric e a, ← ric_congr (p.pull_germ F),
    ric_pull h.metricAt (p.Ψ_reg F) (p.regular e F), ← Mat.pull_mm, p.lift e F, ← p.r_Ψ F]
  unfold Mat.pull
  rw [Mat.tp_smul, Mat.smul_mm, Mat.mm_smul, Mat.mm_smul, smul_smul (m.r _), ← pow_two,
    inv_smul_smul₀ (pow_ne_zero 2 (m.r_pos _).ne')]

lemma Spot.scal_zero (h : m.Spot i x F) (t : x 0 ≤ lip * len x) :
    scal m.g x = 0 := by
  have a : gram.inv = gram := Mat.inv_eq_left_inv (by entries (defs := [gram]))
  rw [scal, ← Mat.trace_pull _ _ h.reg, h.pull, h.curvature t]
  entries (defs := [source, gram]) (rw := [a])

lemma Spot.einstein (h : m.Spot i x F) (t : x 0 ≤ lip * len x) :
    (ein m.met x).pull (m.basis i x F) = ((m.r x)^2)⁻¹ • source (m.here i x) := by
  rw [ein_congr (met_lip m h.ne t), ein, h.scal_zero t, zero_div, zero_smul, sub_zero]
  exact h.curvature t

private lemma flat_ein (a : Mat 4) (x) :
    ein (fun _ => a) x = 0 := by
  have : christ (fun _ => a) = fun _ => 0 := by
    funext y i j k
    simp [christ, pd]
  have r : ric (fun _ => a) x = 0 := by
    funext i j
    simp [ric, this, curvature, pd]
  rw [ein, scal, r]
  entries

lemma Good.ein_center (h : m.Good) (hx : x ≠ 0) (hc : x.tail = 0)
    (t : x 0 ≤ lip * len x) :
    ein m.met x = 0 := by
  obtain ⟨i, a⟩ := center_split hx hc
  exact (ein_congr ((met_lip m hx t).trans
    ((h.deep hc a).mono fun _ hu => h.g_flat hu))).trans (flat_ein _ _)

/-! ## Radial momentum equations

For `flow`, a multiple of the phase wind, express the momentum
equation in the radial chart. This gives the evolution of `charge`
and `vb` (`Photon.radial`).
-/

variable {z : RayPt}

def lapse (m : Model) (i : Side) (z : RayPt) := dir i * m.r z.1 * m.kick z 0

/-- Flow in product metric affine parameter, past-directed in reversed orientation. -/
def flow (m : Model) (i : Side) (z : RayPt) := m.lapse i z • wind m.met z.1 z.2

def covector (m : Model) (z : RayPt) := Ray.cov (m.g z.1) 0 z.2

/-- The (non product) null equation in spacetime coordinates. -/
private lemma Photon.nullAt {w : ℝ → RayPt} (h : m.Photon i (w 0))
    (d : HasDerivAt w (m.flow i (w 0)) 0) :
    Coord.NullAt m.g (fun t => (w t).1) (fun t => m.covector (w t))
      (dir i * (m.r (w 0).1)^2) univ 0 := by
  rw [flow, wind_met] at d
  have v := Moves.of_deriv d
  have a : Ray.AlongAt m.g 0 (fun t => (w t).1 0)
      (fun t => ((w t).1.tail, (w t).2)) (m.lapse i (w 0)) univ 0 := by
    refine ⟨h.ray, (v.fst.apply 0).to_deriv.hasDerivWithinAt.congr_deriv ?_,
      (v.fst.tail.pair v.snd).to_deriv.hasDerivWithinAt.congr_deriv ?_⟩
    · entries (defs := [wind])
    · apply Prod.ext <;> entries (defs := [wind])
  have b := a.nullAt
  simp only [Ray.momentum, Ray.tick, Ray.event, X.cons_tail, Pi.zero_apply,
    Ray.clock_eq (h.temporal h.ne)] at b
  convert! b using 1
  entries (defs := [lapse, kick, vel]) [h.forward.ne']

/-- Pulled momentum. -/
def localP (m : Model) (i : Side) (F : Axle) (u : X 4) (z : RayPt) :=
  (jac (m.Ψ i F) u).tp.mv (m.covector z)

lemma Patch.momentum (h : m.Patch i u) (e : z.1 = m.Ψ i F u) :
    m.charge i z = -dir i * m.localP i F u z 0 ∧
    m.vb i z = -dir i * m.localP i F u z 1 := by
  have a := h.on_Ψ F
  have c : (m.g (m.Ψ i F u)).mv (m.vel z) = m.covector z := by
    rw [vel, covector, e, Ray.mv_vel (a.temporal a.ne)]
  have k : (m.Ω i u)⁻¹ • m.vel z = m.kick z := by rw [kick, e, h.r_Ψ]
  have col (v) : v ⬝ᵥ m.localP i F u z =
      -dir i * (m.charge i z * v 0 + m.vb i z * v 1) + m.θ z.1 (m.kick z) ⬝ᵥ F.dangle u v := by
    rw [localP, Mat.dot_tp_mv, ← c, dotProduct_comm, ← Mat.bil_eq_dot, a.symm.bil,
      h.jacobian, Mat.bil_smul_right, ← Mat.bil_smul_left, k,
      a.metric_right _ _ _ (h.tan ..), charge, va, vb, e, h.here_Ψ]
    entries
  entries (defs := [Axle.dangle]) (gb := 1)
    [col (Pi.single 0 1), col (Pi.single 1 1), dir_sq i]

section
variable {P q : ℝ → X 4} {w : ℝ → RayPt}

/-- The two radial Hamilton equations in chart coordinates. -/
private lemma Patch.hamilton (h : m.Patch i (q 0)) (e : Equator (q 0))
    (p : Coord.NullAt (m.localMetric i) q P (dir i * (m.Ω i (q 0))⁻¹ ^ 2) univ 0) :
    HasDerivAt (fun t => P t 0) 0 0 ∧
    HasDerivAt (fun t => P t 1) (-dir i * (m.st i (q 0 1)).k * P 0 1 ^ 2) 0 := by
  -- Use the null equation in the product metric.
  have g : MetricAt 1 (m.productMetric i) (q 0) := (h.metricAt e).lower (by decide)
  have d : CAt 1 (fun u => (m.Ω i u)⁻¹ ^ 2) (q 0) :=
    ((h.Ω_reg.lower (by decide)).inv (m.Ω_ne i _)).pow 2
  rw [mul_comm] at p
  have b := (Coord.nullAt_conf g d (pow_ne_zero 2 (inv_ne_zero (m.Ω_ne i _)))).mp p
  have c := hasDerivWithinAt_univ.mp (Coord.hamAt_iff.mp b.toHamAt)
  have a (j) := ((Moves.of_deriv c).snd.apply j).to_deriv
  refine ⟨(a 0).congr_deriv ?_, (a 1).congr_deriv ?_⟩
  all_goals
    rw [Prod.smul_snd, Pi.smul_apply, Coord.fullRhs_snd g, h.pd_prod, e.inverse]
    entries (defs := [dProd, nullform])

lemma Patch.along (h : m.Patch i (q 0)) (e : Equator (q 0)) (h₀ : m.Photon i (w 0))
    (d : HasDerivAt w (m.flow i (w 0)) 0) (dq : DifferentiableAt ℝ q 0)
    (base : ∀ t, (w t).1 = m.Ψ i F (q t)) :
    HasDerivAt (fun t => m.charge i (w t)) 0 0 ∧
    HasDerivAt (fun t => m.vb i (w t)) ((m.here i (w 0).1).k * m.vb i (w 0) ^ 2) 0 := by
  -- Pull the null equation back.
  have g : MetricAt 1 m.g (m.Ψ i F (q 0)) := (h.on_Ψ F).metricAt.lower (by decide)
  have J : CAt 2 (m.Ψ i F) (q 0) := (h.Ψ_reg F).lower (by decide)
  have inv := h.regular e F
  have eq := h.pull_germ F
  have a := h₀.nullAt d
  simp only [base, h.r_Ψ] at a
  have p : Coord.NullAt (m.localMetric i) q (fun t => m.localP i F (q t) (w t))
      (dir i * (m.Ω i (q 0))⁻¹^2) univ 0 :=
    (a.pull dq J inv g).congr_metric eq.self_of_nhds eq.fderiv_eq
  -- Hence the radial equations.
  obtain ⟨c, b⟩ := h.hamilton e p
  have ev := dq.continuousAt.eventually h.evPatch
  rw [base 0, h.here_Ψ, (h.momentum (base 0)).2]
  constructor
  · exact ((c.const_mul (-dir i)).congr_deriv (mul_zero _)).congr_of_eventuallyEq
      (ev.mono fun t ht => (ht.momentum (base t)).1)
  · exact ((b.const_mul (-dir i)).congr_deriv (by ring)).congr_of_eventuallyEq
      (ev.mono fun t ht => (ht.momentum (base t)).2)

end

namespace Photon
variable (h : m.Photon i z)
include h

lemma lapse_ne : m.lapse i z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by price only [dir_sq i]) (m.r_pos _).ne') h.kick_pos.ne'

lemma flow_base : (m.flow i z).1 = (dir i * m.r z.1) • m.kick z := by
  rw [flow, lapse, Prod.smul_fst, h.wind_base, smul_smul,
    mul_assoc, mul_inv_cancel₀ h.kick_pos.ne', mul_one]

/-- The radial momentum evolution. -/
lemma radial :
    Moves (m.charge i) z (m.flow i z) (m.charge i z) 0 ∧
    Moves (m.vb i) z (m.flow i z) (m.vb i z) ((m.here i z.1).k * m.vb i z ^ 2) := by
  -- A path w with velocity the phase flow, over the chart path q.
  obtain ⟨F, spot⟩ := h.spot
  obtain ⟨u, p, e, b⟩ := spot.patch
  obtain ⟨v, hv⟩ := Mat.mv_surjective (p.regular e F) (m.flow i z).1
  let q (t : ℝ) := u + t • v
  let w (t : ℝ) := (m.Ψ i F (q t), z.2 + t • (m.flow i z).2)
  have dq : Moves q 0 1 u v := by unfold q; est_core <;> entries
  have j : Moves (m.Ψ i F) u v z.1 (m.flow i z).1 :=
    ⟨(p.Ψ_reg F).diff (by decide), b, by rw [← jac_mv, hv]⟩
  have dw : Moves w 0 1 z (m.flow i z) := by
    refine (dq.trans j).pair ?_
    est_core <;> entries
  have a := Patch.along (show m.Patch i (q 0) by rwa [dq.value]) (by rwa [dq.value])
    (show m.Photon i (w 0) by rwa [dw.value]) (by rw [dw.value]; exact dw.to_deriv)
    dq.diff (F := F) (fun _ => rfl)
  rw [dw.value] at a
  have transfer {G : RayPt → ℝ} {r} (d : HasDerivAt (fun t => G (w t)) r 0) (g : CAt 1 G z) :
      Moves G z (m.flow i z) (G z) r :=
    ⟨g.diff le_rfl, rfl, (dw.trans (Moves.of_diff (g.diff le_rfl))).to_deriv.unique d⟩
  have k := h.family.kinetic (k := 1) (by decide) (t := 0) h
  exact ⟨transfer a.1 k.1.contDiffAt, transfer a.2 k.2.1.contDiffAt⟩

/-! ## The radial characteristic flow -/

lemma evPhoton : ∀ᶠ w in 𝓝 z, m.Photon i w :=
  (continuousAt_const.prodMk continuousAt_id).eventually
    (h.family.evPhoton (t := 0) h)

lemma diff_vel : DifferentiableAt ℝ m.vel z :=
  (h.family.vel (k := 1) (by decide) h.ne h.p 0).contDiffAt.differentiableAt (by decide)

lemma flow_fst :
    Moves Prod.fst z (m.flow i z) z.1 ((dir i * m.r z.1) • m.kick z) :=
  (Moves.id _ _).fst.change rfl h.flow_base

lemma flow_y :
    Moves (fun z => m.rel i z.1) z (m.flow i z) (m.rel i z.1) (m.vy z) :=
  (Rules.moveAxis (h.flow_fst.trans (h.coords _).2.1)).change rfl
    (by rw [Y_smul, vy]; entries [dir_sq i, (m.r_pos z.1).ne'])

lemma flow_r :
    Moves (fun z => m.r z.1) z (m.flow i z) (m.r z.1)
      (-m.r z.1 * (m.vb i z - (m.here i z.1).l * m.vy z)) :=
  (Rules.moveExp (h.flow_fst.trans (h.coords _).1).neg).change rfl (by
    rw [← r, S_smul, m.S_split i, vb, vy]
    entries [dir_sq i, (m.r_pos z.1).ne'])

lemma flow_vy : Moves m.vy z (m.flow i z) (m.vy z) (-(m.here i z.1).k * m.ℒ z) := by
  have e : m.vy = fun z => m.charge i z + 2 * (m.here i z.1).q * m.vb i z := by
    funext z; rw [m.vy_split i z, charge]; entries
  rw [e]
  have q := h.flow_y.deriv (h.sound h.mem).dq
  obtain ⟨c, b⟩ := h.radial
  refine (c.add (((Moves.const _ _ (2:ℝ)).mul q).mul b)).change rfl ?_
  rw [m.vy_split i z, h.ang_sq]; unfold here; entries

lemma ang_factor : m.ℒ z = m.vb i z * (m.vy z + m.charge i z) := by
  rw [h.ang_sq, charge, m.vy_split i z]; entries

lemma flow_ang : Moves m.ℒ z (m.flow i z) (m.ℒ z) 0 := by
  obtain ⟨c, b⟩ := h.radial
  refine ((b.mul (h.flow_vy.add c)).change h.ang_factor.symm ?_).congr
    (h.evPhoton.mono fun _ hw => hw.ang_factor)
  rw [h.ang_factor]; entries

end Photon

/-! ## Strict turning

Before the first horizon, at a stationary point for y along a ray we
have ℒ positive; then y speed strictly increases since k is negative. -/

lemma Photon.rate_diff (h : m.Photon i z) : DifferentiableAt ℝ m.rateY z :=
  (((h.flow_fst.len h.ne).div h.flow_r (m.r_pos _).ne').div
    ((h.flow_r.smul (Moves.of_diff h.diff_vel)).apply 0) h.kick_pos.ne').diff

lemma Photon.turn (h : m.Photon .inner z)
    (hy : m.rel .inner z.1 < m.c .inner) (de : m.polar.dy m.met z = 0) :
    0 < fderiv ℝ (m.polar.dy m.met) z (rayField m.met z) := by
  rw [h.dy] at de
  have v := (mul_eq_zero.mp de).resolve_left h.rate_pos.ne'
  have e : 0 < m.ℒ z := by
    rw [m.vy_split .inner] at v
    price only [v, h.components, h.ang_sq, h.signsHere.zero.not.mpr hy.ne]
  have a := ((Moves.of_diff h.rate_diff).mul h.flow_vy).congr
    (h.evPhoton.mono fun _ hw => hw.dy)
  have rel : rayField m.met z = m.rateY z • m.flow .inner z := by
    rw [rayField, flow, smul_smul, lapse, dir, rateY]
    congr 1
    entries [h.kick_pos.ne', (m.r_pos z.1).ne']
  rw [rel, map_smul, a.velocity, v, smul_eq_mul]
  price only [e, h.rate_pos, h.signsHere.slope hy.le]

lemma Good.motion (h : m.Good) : m.polar.Motion m.met m.bright where
  center ht hc := h.center_bright (by rintro rfl; simp at ht) hc
  turn z hx hp hy de := by
    have a : m.rel .inner z.1 < m.c .inner := by rw [rel_inner]; exact hy
    have p : m.Photon .inner z :=
      ⟨⟨⟨h, hx⟩, show _ < -m.c .outer by price only [a, h.span]⟩, hp⟩
    exact p.turn a de
  exterior := h.exterior
  gap := h.motion_gap

/-! ## Transport

For lit photons we now have

    (y,v)' = amp • (v,-k),

so transport of rW follows from that of W. Both ℒ and charge are
constant along the flow. -/

/-- Unscaled square-root brightness. -/
def actual (m : Model) (z : RayPt) := (len z.1)⁻¹ * m.root z

def reducedW (m : Model) (i : Side) (z : RayPt) :=
  (m.here i z.1).W (m.optic i z)

lemma Photon.actual (h : m.Photon i z) :
    m.actual z = (√π)⁻¹ * ((m.r z.1 * m.reducedW i z) / m.ℒ z) := by
  rw [Model.actual, h.root_light]
  entries (defs := [reducedW, light, weight]) [(len_pos.mpr h.ne).ne']

private lemma move_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v y w} (h : Moves f x v y w) (a : ℝ) :
    Moves f x (a • v) y (a * w) :=
  ⟨h.diff, h.value, by rw [map_smul, h.velocity]; rfl⟩

namespace Lit
variable (h : m.Lit i z)
include h

lemma flow_optic :
    Moves (m.optic i) z (m.flow i z) (m.optic i z)
      (m.amp i z * -(m.here i z.1).k) := by
  have d := h.flow_ang.inv h.ang_pos.ne'
  have c := h.radial.1
  have e : Moves (fun z => (m.ratio i z).1) z (m.flow i z) (m.ratio i z).1 0 :=
    (d.mul (c.pow 2)).change rfl (by entries)
  have s := e.trans (Moves.zero ((smooth_sqr (n := 1)).differentiable (by decide) _))
  refine ((d.mul (h.flow_vy.mul c)).div s (sqr_pos _).ne').change rfl ?_
  rw [amp]; entries [(sqr_pos (m.ratio i z).1).ne', h.ang_pos.ne']

variable (t : z.1 0 ≤ lip * len z.1)
include t

lemma flow_reduced_weight :
    Moves (fun w => m.r w.1 * m.reducedW i w) z (m.flow i z)
      (m.r z.1 * m.reducedW i z) 0 := by
  have a := (h.sound h.mem).tr (h.through.mp t) (m.optic i z)
  rw [one_mul, neg_one_mul] at a
  have b := h.flow_y
  rw [← h.amp_optic] at b
  have w := (b.pair h.flow_optic).trans (move_scale a (m.amp i z))
  refine (h.flow_r.mul w).change rfl ?_
  rw [State.W_eq, ← h.amp_optic, ← h.vb_z]
  unfold here; entries

lemma flow_actual : Moves m.actual z (m.flow i z) (m.actual z) 0 :=
  (((Moves.const _ _ (√π)⁻¹).mul
    ((h.flow_reduced_weight t).div h.flow_ang h.ang_pos.ne')).change
      h.actual.symm (by entries)).congr (h.evPhoton.mono fun _ hw => hw.actual)

lemma wind_actual : Moves m.actual z (wind m.met z.1 z.2) (m.actual z) 0 := by
  have a := move_scale (h.flow_actual t) (m.lapse i z)⁻¹
  rwa [flow, inv_smul_smul₀ h.lapse_ne, mul_zero] at a

end Lit

lemma Good.transport (h : m.Good) (hx : z.1 ≠ 0) (hp : z.2 ≠ 0)
    (t : z.1 0 ≤ lip * len z.1) :
    Moves m.actual z (wind m.met z.1 z.2) (m.actual z) 0 := by
  by_cases hz : m.root z = 0
  · have a : IsLocalMin m.actual z := .of_forall fun w => by
      rw [actual, hz, mul_zero]
      exact mul_nonneg (inv_nonneg.mpr (len_nonneg _)) (h.root_nonneg _)
    refine ⟨?_, rfl, by rw [a.fderiv_eq_zero]; rfl⟩
    exact (((Moves.id z 0).fst.len hx).inv (len_pos.mpr hx).ne').diff.mul
      ((h.root_reg hx hp).diff (by decide))
  · have a : m.At z.1 := ⟨h, fun e => hz (m.root_axis e)⟩
    exact Lit.wind_actual ⟨⟨a.on_pick, hp⟩, hz⟩ t

lemma Good.bright_tr (h : m.Good) (x : X 4) (p : X 3)
    (t : x 0 ≤ lip * len x) : tr m.met m.bright x p = 0 := by
  unfold tr
  split
  · rfl
  rename_i hp
  by_cases hx : x = 0
  · simp [hx]
  have a := (h.transport (z := (x, p)) hx hp t).pow 2
  simp only [bright, Prod.mk.eta, ← mul_pow]
  change len x ^ 3 * fderiv ℝ (fun z => m.actual z ^ 2) (x, p) (wind m.met x p) = 0
  rw [a.velocity, zero_mul, mul_zero]

/-! ## Einstein moment

We test the moment integral with covectors lowered from the null frame.
We change variables in momentum to optical speed, angle and radial
amplitude. The amplitude integral normalizes the shell, the angular
integral gives a polynomial in the signed-speed variables, and the
last integrals are exactly the radial functionals.
-/

open MeasureTheory

/-! ### Triple integral -/

private def three : X 3 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma preserve : MeasurePreserving three := by
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id _).prod (volume_preserving_finTwoArrow ℝ)

private lemma three_symm (x) : three.symm x = ![x.1, x.2.1, x.2.2] := by
  apply three.injective
  rw [three.apply_symm_apply]
  rfl

def domain (A B C : Set ℝ) := {v : X 3 | v 0 ∈ A ∧ v 1 ∈ B ∧ v 2 ∈ C}

private lemma triple {A B C} {g : X 3 → ℝ} (hg : IntegrableOn g (domain A B C)) :
    (∫ v in domain A B C, g v) = ∫ x in A, ∫ y in B, ∫ z in C, g ![x, y, z] := by
  have p := preserve.symm three
  have a := (p.integrableOn_comp_preimage three.symm.measurableEmbedding).mpr hg
  have b : three.symm ⁻¹' domain A B C = A ×ˢ (B ×ˢ C) := by
    ext v
    simp [domain, three_symm]
  rw [← p.setIntegral_preimage_emb three.symm.measurableEmbedding]
  unfold IntegrableOn Function.comp at a
  rw [b, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.volume_eq_prod, ← Measure.prod_restrict] at a ⊢
  rw [integral_prod _ a]
  apply integral_congr_ae
  filter_upwards [a.prod_right_ae] with x hx
  simpa only [three_symm] using integral_prod _ hx

private lemma changeVars {A B C} {P : X 3 → X 3} {g : X 3 → ℝ}
    (h : MeasurableSet (domain A B C))
    (d : ∀ v ∈ domain A B C, DifferentiableAt ℝ P v)
    (i : InjOn P (domain A B C))
    (s : ∀ v ∉ P '' domain A B C, g v = 0) (hg : Integrable g) :
    (∫ p, g p) = ∫ x in A, ∫ y in B, ∫ z in C,
      |(jac P ![x, y, z]).det| * g (P ![x, y, z]) := by
  have a : ∀ v ∈ domain A B C, HasFDerivWithinAt P (fderiv ℝ P v) (domain A B C) v :=
    fun v hv => (d v hv).hasFDerivAt.hasFDerivWithinAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero s,
      integral_image_eq_integral_abs_det_fderiv_smul _ h a i, triple
        ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ h a i _).mp hg.integrableOn)]
  simp only [fderiv_det_eq, smul_eq_mul]

/-! ### Amplitude normalization -/

private lemma window_integral {c : ℝ} (hc : 0 < c) :
    (∫ l in Ioi (0 : ℝ), c * (window (l*c)^2 / (l*c))) = 1 := by
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero,
    Measure.integral_comp_mul_right (fun r => window r^2 / r), window_spec.2.2,
    abs_of_pos (inv_pos.mpr hc), smul_eq_mul, mul_one, mul_inv_cancel₀ hc.ne']
  intro l hl
  have : window (l*c) = 0 :=
    by_contra fun ne => hl (by price only [hc, window_spec.2.1 _ ne])
  simp [this]

lemma shell_integral {p : X 3} (hp : p ≠ 0) :
    (∫ l in Ioi (0 : ℝ), Red.shell (l • p) / l) = 1 := by
  have c := len_pos.mpr hp
  refine (setIntegral_congr_fun measurableSet_Ioi ?_).trans (window_integral c)
  intro l hl
  dsimp only [Red.shell]
  rw [len_smul, abs_of_pos hl]
  entries [c.ne']

/-! ### Angular integral

A trig-polynomial primitive. -/

private def mode (a b c : ℝ) (x : ℝ) := a + b*cos x + c*sin x

private lemma angular_mode (a b c d e f : ℝ) :
    (∫ x in arc, mode a b c x * mode d e f x) =
      π * (2*a*d + b*e + c*f) := by
  let g (x) := (2*a*d + b*e + c*f) * x/2 + (a*e+b*d)*sin x - (a*f+c*d)*cos x +
    (b*e-c*f)*(sin x * cos x)/2 + (b*f+c*e)*(sin x)^2/2
  have h (x) : HasDerivAt g (mode a b c x * mode d e f x) x := by
    apply Moves.to_deriv (y := g x)
    unfold g mode
    est_core <;> first | positivity | entries [sin_sq_add_cos_sq x]
  rw [arc, ← intervalIntegral.integral_of_le (by price only [pi_pos]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)]
  · simp only [g, sin_neg, cos_neg, sin_pi, cos_pi]
    entries
  · apply Continuous.intervalIntegrable
    unfold mode; fun_prop

def projection (s : State) (u : X 4) (v a : ℝ) :=
  gram.bil (beam s v a) u

/-- Result of averaging (factor π removed). -/
def angular (s : State) (u w : X 4) (v : ℝ) :=
  2 * u 0 * w 0 +
  (u 0 * w 1 + u 1 * w 0 + u 2 * w 2 + u 3 * w 3) * (s.z v)^2 +
  2 * u 1 * w 1 * ((s.z v)^4 / 4)

lemma angular_proj (s u w v) :
    (∫ a in arc, projection s u v a * projection s w v a) =
      π * angular s u w v := by
  have pr (u) :
      projection s u v =
        mode (-u 0 - s.z v ^ 2 / 2 * u 1) (s.z v * u 2) (s.z v * u 3) := by
    funext a
    entries (defs := [projection, mode, gram, beam])
  rw [pr, pr, angular_mode]
  entries (defs := [angular])

lemma angular_has (s : State) (u w) :
    s.Has ((source s).bil u w) (angular s u w) := by
  convert! (((s.has_D.mul (2*u 0*w 0)).add
    (s.has_c.mul (u 0*w 1 + u 1*w 0 + u 2*w 2 + u 3*w 3))).add
    (s.has_j.mul (2*u 1*w 1))) using 1
  · entries (defs := [source])
  · funext v; entries (defs := [angular])

lemma angular_speed {s : State} (h : s.Physical) (hq : s.q ≤ 32) (u w) :
    (∫ v in active s, angular s u w v * ((s.B v)^2 / s.e v)) =
      (source s).bil u w := by
  rw [← (angular_has s u w).eq h.cont, State.avg, intervalIntegral.integral_of_le State.range_le]
  have all (S) (hyp : ∀ v, s.B v ≠ 0 → v ∈ S) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := S)
      (f := fun v => angular s u w v * ((s.B v)^2 / s.e v))
      fun v hv => by simp [show s.B v = 0 from by_contra fun ne => hv (hyp v ne)]
  rw [all _ (fun _ => active_support h),
    all _ (fun _ ne => Ioo_subset_Ioc_self (h.small hq ne))]

/-! ### Original integrand -/

def distribution (m : Model) (x : X 4) (p : X 3) :=
  (Red.shell p * m.bright x p) • kernel (m.g x) p

lemma On.integrable (h : m.On i x) : Integrable (m.distribution x) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Angular.belt) ?_
    (fun p hp => by rw [distribution, Angular.shell_zero hp, zero_mul, zero_smul])
  apply ContinuousOn.integrableOn_compact Angular.compact
  intro p hb
  apply ContinuousAt.continuousWithinAt
  have hp := Angular.ne_zero hb
  have a : m.Photon i (x, p) := ⟨h, hp⟩
  have v : ContinuousAt (fun p => m.vel (x, p)) p :=
    a.diff_vel.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have r : ContinuousAt (m.bright x) p :=
    (h.bright_reg (z := (x, p)) h.ne hp).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  refine (Angular.shell_cont.continuousAt.mul r).smul (continuousAt_pi.mpr fun j =>
    continuousAt_pi.mpr fun k => ?_)
  have c := continuousAt_pi.mp v
  exact ((c j).mul (c k)).div (c 0) a.forward.ne'

private def contraction (u w : X 4) : Mat 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun g => g.bil u w
    map_add' := fun _ _ => Mat.add_bil ..
    map_smul' := fun _ _ => Mat.smul_bil .. }

/-- Lowered frame. -/
def probe (m : Model) (i : Side) (x : X 4) (F : Axle) (u : X 4) :=
  (m.g x).mv ((m.basis i x F).mv u)

/-- Integrand for moment in lowered frame. -/
def sample (m : Model) (i : Side) (x : X 4) (F : Axle) (u w : X 4) (p : X 3) :=
  (m.distribution x p).bil (m.probe i x F u) (m.probe i x F w)

lemma sample_eq (m : Model) (i x F u w p) :
    m.sample i x F u w p = Red.shell p * m.root (x, p)^2 / m.vel (x, p) 0 *
      ((m.g x).bil (m.vel (x, p)) ((m.basis i x F).mv u) *
       (m.g x).bil (m.vel (x, p)) ((m.basis i x F).mv w)) := by
  rw [sample, distribution, bright, Mat.bil_eq_dot (m.g x), Mat.bil_eq_dot (m.g x)]
  entries (stop := [Mat.mv]) (defs := [Red.kernel, vel, probe])

/-! ### Change variables -/

/-- New integrand (for speed v, angle a and amplitude l). -/
def weighted (m : Model) (i : Side) (x : X 4) (F : Axle) (u w : X 4)
    (v a l : ℝ) :=
  |(jac (m.mapP i x F) ![v, a, l]).det| * m.sample i x F u w (m.launchP i x F v a l)

/-- Target normalization in lowered frame, from definition of E with Einstein ∼ 1/r². -/
def momentScale (m : Model) (x : X 4) :=
  (len x ^ 2 * √|(m.g x).det|) * ((m.r x)^2)⁻¹

namespace Spot
variable (h : m.Spot i x F)
include h

lemma moment_integral (u w) :
    (mom m.g m.bright x).bil (m.probe i x F u) (m.probe i x F w) =
      ∫ v in active (m.here i x), ∫ a in arc, ∫ l in Ioi (0 : ℝ), m.weighted i x F u w v a l := by
  let L := contraction (m.probe i x F u) (m.probe i x F w)
  have e : (mom m.g m.bright x).bil (m.probe i x F u) (m.probe i x F w) =
      ∫ p, m.sample i x F u w p := (L.integral_comp_comm h.integrable).symm
  rw [e]
  have d : MeasurableSet (domain (active (m.here i x)) arc (Ioi 0)) :=
    ((active_open _).measurableSet.preimage (measurable_pi_apply 0)).inter
      ((measurableSet_Ioc.preimage (measurable_pi_apply 1)).inter
        (measurableSet_Ioi.preimage (measurable_pi_apply 2)))
  refine changeVars (P := m.mapP i x F) (g := m.sample i x F u w) d
    (fun _ hv => mapP_diff _ hv.1) ?_ ?_ (L.integrable_comp h.integrable)
  · rintro v ⟨hv, ha, hl⟩ w ⟨hv', ha', hl'⟩ eq
    entries [h.injective hv ha hl hv' ha' hl' eq]
  · intro p hp
    have a : m.root (x, p) = 0 := by
      by_contra ne
      obtain ⟨v, hv, a, ha, l, hl, e⟩ := h.covers ne
      exact hp ⟨![v, a, l], ⟨hv, ha, hl⟩, e⟩
    rw [sample_eq, a]; simp

variable {v : ℝ}

/-! ### Integrate: amplitude, angle, speed -/

lemma amplitude (hv : v ∈ active (m.here i x)) (u w a) :
    (∫ l in Ioi (0 : ℝ), m.weighted i x F u w v a l) =
      (m.momentScale x / π) * ((m.here i x).B v ^ 2 / (m.here i x).e v) *
        (projection (m.here i x) u v a * projection (m.here i x) w v a) := by
  -- At fixed angle, dependence on l only through shell / l, of integral 1.
  refine Eq.trans ?_ (mul_one _)
  rw [← shell_integral (h.sent hv a zero_lt_one).ne, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro l hl
  change 0 < l at hl
  have scale : l • m.launchP i x F v a 1 = m.launchP i x F v a l := by
    entries (defs := [launchP, momentum, particle])
  have proj (u) :
      (m.g x).bil (m.particle i x F v a l) ((m.basis i x F).mv u) =
        l * projection (m.here i x) u v a := by
    rw [particle, ← Mat.pull_bil, h.pull, Mat.bil_smul_left]
    rfl
  dsimp only
  rw [weighted, sample_eq, scale, h.jacobian (u := ![v, a, l]) hv hl,
    h.root_launch hv a hl, (h.sent hv a hl).vel, proj, proj, State.W_eq]
  entries +deep (defs := [momentScale, weight])
    [congrArg Inv.inv (sq_sqrt pi_pos.le), hl.ne', hv.2, (h.particle_time v a hl).ne',
     (m.r_pos x).ne']

lemma averaged (hv : v ∈ active (m.here i x)) (u w) :
    (∫ a in arc, ∫ l in Ioi (0 : ℝ), m.weighted i x F u w v a l) =
      m.momentScale x *
        (angular (m.here i x) u w v * ((m.here i x).B v ^ 2 / (m.here i x).e v)) := by
  simp only [h.amplitude hv]
  rw [integral_const_mul, angular_proj]
  entries [pi_pos.ne']

lemma moment_probe (u w) :
    (mom m.g m.bright x).bil (m.probe i x F u) (m.probe i x F w) =
      m.momentScale x * (source (m.here i x)).bil u w := by
  rw [h.moment_integral,
      setIntegral_congr_fun (active_open _).measurableSet (fun v hv => h.averaged hv u w),
      integral_const_mul, angular_speed h.phys h.bound]

lemma probe_surj : Function.Surjective (m.probe i x F) :=
  (Mat.mv_surjective h.lorentz.det).comp (Mat.mv_surjective h.reg)

lemma equation (t : x 0 ≤ lip * len x) :
    E m.met x = mom m.met m.bright x := by
  have a := (met_lip m h.ne t).self_of_nhds
  have b : mom m.met m.bright x = mom m.g m.bright x := by unfold mom; rw [a]
  rw [b, E, dens, a]
  refine Mat.ext_bil fun y z => ?_
  obtain ⟨u, rfl⟩ := h.probe_surj y
  obtain ⟨w, rfl⟩ := h.probe_surj z
  rw [h.moment_probe, Mat.smul_bil, Mat.pull_bil, probe, probe]
  rw [Mat.inv_mv_mv h.lorentz.det, Mat.inv_mv_mv h.lorentz.det, ← Mat.pull_bil,
      h.einstein t, Mat.smul_bil, momentScale, smul_eq_mul, smul_eq_mul, ← mul_assoc]

end Spot

lemma Good.equation (h : m.Good) (x : X 4) (t : x 0 ≤ lip * len x) :
    E m.met x = mom m.met m.bright x := by
  by_cases hc : x.tail = 0
  · have r : m.bright x = 0 := by
      funext p
      rw [bright, m.root_axis hc]
      simp
    simp only [mom, r, E, dens, Pi.zero_apply, mul_zero, zero_smul, integral_zero]
    by_cases hx : x = 0
    · simp [hx]
    rw [h.ein_center hx hc t]
    entries
  · have a : m.At x := ⟨h, hc⟩
    obtain ⟨F, s⟩ := a.on_pick.spot
    exact s.equation t

end Model
end

/-!
# Radial implementation

Instantiate the solution constructed above.
-/

open Passage

lemma Config.slack (cfg : Config) : 10 ≤ cfg.reg + 1 := by unfold reg; omega

def Config.models (cfg : Config) : ℝ → Model := (Model.build cfg.slack cfg.pos).choose

lemma Config.family (cfg : Config) : Model.Family (cfg.reg + 1) cfg.models :=
  (Model.build cfg.slack cfg.pos).choose_spec.1

lemma Config.range (cfg : Config) : ∀ δ > 0, ∃ t, (cfg.models t).rate .inner < δ :=
  (Model.build cfg.slack cfg.pos).choose_spec.2.2

def Seed.model (s : Seed) := s.cfg.models s.param

lemma Seed.sound (s : Seed) : s.model.Good := s.cfg.family.good s.param

lemma Seed.small (s : Seed) : s.model.rate .inner < s.cfg.κmax :=
  (Model.build s.cfg.slack s.cfg.pos).choose_spec.2.1 s.param

namespace Seed

/-- Data passed to the API; `record` provides an opacity
barrier, avoiding potentially expensive unfolding of solutions
during kernel replay of downstream files. -/
structure Record where
  g : Met
  root : Br
  κ : ℝ
  χ : ℝ
  polar : Polar
  profile : Profile

irreducible_def record (s : Seed) : Record :=
  ⟨s.model.met, s.model.gas, s.model.rate .inner, s.model.rate .outer,
   s.model.polar, s.model.profile⟩

end Seed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
