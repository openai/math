module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGLocal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Stress calculation in geodesic defining gauge

Expansion and conservation (Preferred gauge and Weyl prescription).
Provider of HemAPI (last section: cylinder curvature and smooth second jet); provider
of FGAPI, finishing the geodesic defining gauge construction.

* First a local curvature calculation in preferred coordinates.
* Then divided Weyl is extended and the stress obtained via its electric
  part satisfies the Ward identities and the third coefficient formula.
* Finally invariance.

## In preferred coordinates

Here we work in a local FG chart. Write z for depth (coordinate zero).
g is the compact metric; in particular |dz|²=1.

* On z>0: z is an Einstein scale. Thus dz is a Weyl kernel at the face,
  so Weyl vanishes.
* Gauss geometry + Cotton give expansion through the cubic coefficient.
* Given a regular extension of divided Weyl, Bianchi gives conservation
  of its electric part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

section
namespace Gauss

open _root_.Set _root_.Filter Topology _root_.Matrix
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open Coord

local notation "I" => Fin 4
local notation "J" => Fin 3

def z (p : V 4) : ℝ := p 0

variable {p : V 4} {x : V 3}

lemma cd_z {k : ℕ∞ω} : ContDiffAt ℝ k z p :=
  (contDiffAt_pi.mp contDiffAt_id) _

lemma z_tx (t : ℝ) (x : V 3) : z (tx t x) = t := rfl

/-- Pass through face by continuity. -/
lemma reach {E : Type} [TopologicalSpace E] [T2Space E]
    {f g : V 4 → E} (hf : ContinuousAt f (tx 0 x)) (hg : ContinuousAt g (tx 0 x))
    (he : ∀ᶠ p in 𝓝 (tx 0 x), 0 < z p → f p = g p) :
    f (tx 0 x) = g (tx 0 x) := by
  have t := ((continuous_id'.tx (continuous_const (y := x))).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp t) (hg.tendsto.comp t) ?_
  filter_upwards [t.eventually he, self_mem_nhdsWithin] with _ h hp using h hp

lemma pd_z (i : I) (p : V 4) : pd i z p = if i = 0 then 1 else 0 := by
  unfold z; simp only [pd_proj, eq_comm]

def lower : Mat 4 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun g := g.submatrix Fin.succ Fin.succ
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma lo (g : Mat 4 4) (i j : J) : lower g i j = g i.succ j.succ := rfl

structure Chart (g : V 4 → Mat 4 4) (p : V 4) : Prop where
  met : IsMetricAt 6 g p
  shape : ∀ᶠ q in 𝓝 p, ∀ i, g q 0 i = if i = 0 then 1 else 0
  vacuum : ∀ᶠ q in 𝓝 p, 0 < z q → ∃ h, IsMetricAt 2 h q ∧
    (∀ᶠ r in 𝓝 q, g r = z r ^ 2 • h r) ∧ ricci h q = (-3 : ℝ) • h q

variable {g : V 4 → Mat 4 4}

namespace Chart

lemma soon (c : Chart g p) : ∀ᶠ q in 𝓝 p, Chart g q := by
  filter_upwards [c.met.eventually (by decide), c.shape.eventually_nhds,
    c.vacuum.eventually_nhds] with _ a b d using ⟨a, b, d⟩

lemma soon_face (c : Chart g (tx 0 x)) : ∀ᶠ y in 𝓝 x, Chart g (tx 0 y) :=
  ((continuous_const.tx continuous_id').tendsto _).eventually c.soon

lemma dg (c : Chart g p) : DifferentiableAt ℝ g p :=
  c.met.contDiffAt.differentiableAt (by decide)

lemma g0 (c : Chart g p) (i : I) : g p 0 i = if i = 0 then 1 else 0 :=
  c.shape.self_of_nhds i

lemma g0' (c : Chart g p) (i : I) : g p i 0 = if i = 0 then 1 else 0 :=
  (c.met.isSymm.apply _ _).trans (c.g0 i)

lemma h0' (c : Chart g p) (i : I) : (g p)⁻¹ i 0 = if i = 0 then 1 else 0 := by
  simpa [c.g0'] using inv_mul_delta c.met.det_ne i 0

lemma h0 (c : Chart g p) (i : I) : (g p)⁻¹ 0 i = if i = 0 then 1 else 0 :=
  (c.met.isSymm.inv.apply _ _).trans (c.h0' i)

lemma linv (c : Chart g p) : lower (g p)⁻¹ * lower (g p) = 1 := by
  ext i j
  simpa [Fin.sum_univ_succ, c.h0', lo, Matrix.mul_apply, Matrix.one_apply] using
    inv_mul_delta c.met.det_ne i.succ j.succ

lemma jump (c : Chart g p) : lower (g p)⁻¹ = (lower (g p))⁻¹ :=
  (Matrix.inv_eq_left_inv c.linv).symm

lemma hh (c : Chart g p) (i j : J) : (g p)⁻¹ i.succ j.succ = (lower (g p))⁻¹ i j := by
  rw [← lo (g p)⁻¹, c.jump]

lemma dg0 (c : Chart g p) (i j : I) : pd i g p 0 j = 0 := by
  have e : (fun y => g y 0 j) =ᶠ[𝓝 p] fun _ => if j = 0 then 1 else 0 :=
    c.soon.mono fun _ d => d.g0 j
  rw [← pd_matrix_elem c.dg, e.pd_eq, pd_const]

lemma dg0' (c : Chart g p) (i j : I) : pd i g p j 0 = 0 := by
  have e : (fun y => g y j 0) =ᶠ[𝓝 p] fun _ => if j = 0 then 1 else 0 :=
    c.soon.mono fun _ d => d.g0' j
  rw [← pd_matrix_elem c.dg, e.pd_eq, pd_const]

lemma up (c : Chart g p) (i : I) : gradUp g z p i = if i = 0 then 1 else 0 := by
  simp [gradUp_apply, pd_z, c.h0']

lemma slot (c : Chart g p) : scaleSlot g z (-3) p = 0 := by
  unfold scaleSlot; simp [pd_z, c.up]

lemma hess (c : Chart g p) : hessian g z p = (2⁻¹ : ℝ) • pd 0 g p := by
  ext i j
  rw [hessian_apply, show pd j z = _ from funext (pd_z j)]
  simp [pd_const, pd_z, christ, c.h0, c.dg0']

lemma two (c : Chart g p) : IsMetricAt 2 g p := c.met.of_le (by decide)

lemma three (c : Chart g p) : IsMetricAt 3 g p := c.met.of_le (by decide)

lemma sch (c : Chart g p) : ContDiffAt ℝ 4 (schouten g) p :=
  c.met.schouten_contDiffAt le_rfl

lemma pcont (c : Chart g p) (i j : I) :
    ContinuousAt (fun y => schouten g y i j) p :=
  (c.sch.matrix_elem i j).continuousAt

lemma ccont (c : Chart g p) (i j k : I) :
    ContinuousAt (fun y => cotton g y i j k) p :=
  contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (c.met.cotton_contDiffAt (t := 3) le_rfl) i) j) k |>.continuousAt

variable [CurvatureAPI]

lemma scale (c : Chart g p) (h : 0 < z p) : EinsteinScaleAt g z 0 p := by
  refine ⟨c.three, cd_z, contDiffAt_const, ?_⟩
  filter_upwards [c.vacuum, c.soon,
    (cd_z (k := 0)).continuousAt.eventually (lt_mem_nhds h)] with y hv d hy
  obtain ⟨_, m, e, r⟩ := hv hy
  rw [(d.two.conformal_ricci_iff m cd_z hy.ne' e _).mp r, d.slot, Pi.zero_apply]

lemma first_interior (c : Chart g p) (h : 0 < z p) :
    pd 0 g p = z p • (-2 : ℝ) • schouten g p := by
  rw [← smul_right_inj (show (2⁻¹ : ℝ) ≠ 0 by norm_num), ← c.hess,
    (c.scale h).eq.self_of_nhds]
  simp only [Pi.zero_apply, zero_smul]
  module

lemma first (c : Chart g (tx 0 x)) : pd 0 g (tx 0 x) = 0 := by
  have l := (c.met.contDiffAt.pd 0 (m := 5) le_rfl).continuousAt
  have r := (cd_z (k := 0)).continuousAt.smul
    ((continuousAt_const (y := (-2 : ℝ))).smul c.sch.continuousAt)
  rw [reach l r (c.soon.mono fun _ d => d.first_interior)]
  rw [Pi.smul_apply', z_tx, zero_smul]

lemma christ0 (c : Chart g (tx 0 x)) (i j : I) :
    christ g (tx 0 x) 0 i j = 0 := by
  simp [christ, c.h0, c.dg0', c.first]

lemma christ1 (c : Chart g (tx 0 x)) (i j : I) :
    christ g (tx 0 x) i 0 j = 0 := by
  simp [christ, c.dg0, c.first]

lemma christ2 (c : Chart g (tx 0 x)) (i j : I) :
    christ g (tx 0 x) i j 0 = 0 := by
  simp [christ, c.dg0, c.dg0', c.first]

variable [BianchiAPI]

lemma P0 (c : Chart g (tx 0 x)) (i : I) : schouten g (tx 0 x) 0 i = 0 := by
  refine reach (c.pcont ..) continuousAt_const (c.soon.mono fun y d hy => ?_)
  simpa [d.up, show pd i (0 : V 4 → ℝ) y = 0 from pd_const 0] using ((d.scale hy).ds i).symm

lemma P0' (c : Chart g (tx 0 x)) (i : I) : schouten g (tx 0 x) i 0 = 0 :=
  (c.two.isSymm_schouten.apply _ _).trans (c.P0 i)

lemma cotton_electric (c : Chart g (tx 0 x)) (i : I) (j : J) :
    cotton g (tx 0 x) i 0 j.succ = pd 0 (schouten g) (tx 0 x) i j.succ := by
  have e : (fun y => schouten g (tx 0 y) i 0) =ᶠ[𝓝 x] fun _ => 0 :=
    c.soon_face.mono fun _ d => d.P0' i
  have d := c.sch.differentiableAt (by decide)
  have h : pd j.succ (schouten g) (tx 0 x) i 0 = 0 := by
    rw [← pd_matrix_elem d, ← pd_tx_right (d.matrix_elem i 0), e.pd_eq, pd_const]
  simp [cotton, nabla, h, c.christ1, c.christ2, c.P0']

lemma w0 (c : Chart g (tx 0 x)) (i j k : I) : weyl g (tx 0 x) 0 i j k = 0 := by
  have l := (cd_z (k := 0)).continuousAt.mul (c.ccont i j k)
  have r := contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (c.met.weyl_contDiffAt (s := 4) le_rfl) 0) i) j) k
  have e := reach l r.continuousAt (c.soon.mono fun _ d hy => by
    simpa [d.up] using (d.scale hy).cotton_eq i j k)
  simpa [z_tx] using e.symm

end Chart

/-- In dimension four, a non-null kernel kills tracefree curvature.
Wedge on the second pair; contraction injects in bidegree (2, 3). -/
lemma dead {m : Mat 4 4} (hs : m.IsSymm) (hd : m.det ≠ 0) (hne : m 0 0 ≠ 0)
    {W : T4 4} (left : ∀ i j k l, W i j k l = -W j i k l)
    (right : ∀ i j k l, W i j k l = -W i j l k)
    (swap : ∀ i j k l, W i j k l = W k l i j)
    (trace : ∀ j l, ∑ k, ∑ i, m⁻¹ k i * W i j k l = 0)
    (h : ∀ i j k, W 0 i j k = 0) : W = 0 := by
  let R i j k l := ∑ u, ∑ v, m⁻¹ i u * m⁻¹ j v * W u v k l
  have L i j k l : R i j k l = -R j i k l := by
    unfold R; tensor_ring [left]
  have D i j k l : R i j k l = -R i j l k := by
    unfold R; tensor_ring [right]
  have tr j l : ∑ i, R i j i l = 0 := by
    unfold R; tensor_ring [trace]
  let z a := m a 0
  have kernel j k l : ∑ i, z i * R i j k l = 0 := by
    unfold z R
    calc
      _ = ∑ v, m⁻¹ j v * W 0 v k l := by tensor_ring! [hs.inv.apply, inv_mul_delta hd]
      _ = 0 := by simp [h]
  have e := DoubleForm.trace_free_23
    (fun i j a b c => z a * R i j b c + z b * R i j c a + z c * R i j a b)
    (by intros; tensor_ring [L]) (by intros; tensor_ring [D])
    (by intros; ring) (by intros; tensor_ring [D, tr, kernel])
  have spare i j k : R i j 0 k = 0 := by
    have van i' j' : W i' j' 0 k = 0 := (swap ..).trans (h ..)
    simp [R, van]
  have van i j k l : R i j k l = 0 := by
    specialize e i j 0 k l
    rw [D i j l 0, spare, spare] at e
    simpa [z, hne] using e
  funext i j k l
  calc W i j k l
    _ = ∑ u, ∑ v, m u i * m v j * R u v k l := by
      unfold R; tensor_ring! [hs.inv.apply, inv_mul_delta hd]
    _ = 0 := by simp [van]

lemma Chart.zero [CurvatureAPI] [BianchiAPI] (c : Chart g (tx 0 x)) :
    weyl g (tx 0 x) = 0 :=
  dead c.met.isSymm c.met.det_ne (by simp [c.g0])
    c.two.weyl_skew_left c.two.weyl_skew_right c.two.weyl_swap c.met.trace_weyl c.w0

/-! ## Intrinsic metric -/

def face (g : V 4 → Mat 4 4) (x : V 3) := lower (g (tx 0 x))

namespace Chart

lemma induced (c : Chart g (tx 0 x)) : IsMetricAt 6 (face g) x where
  contDiffAt := lower.contDiff.contDiffAt.comp _ (c.met.contDiffAt.comp _
    (contDiffAt_const.tx contDiffAt_id))
  eventually_isSymm := c.soon_face.mono fun _ d => d.met.isSymm.submatrix _
  det_ne := by
    have e := congrArg Matrix.det c.linv
    rw [det_mul, det_one] at e
    exact right_ne_zero_of_mul_eq_one e

lemma pd_face (c : Chart g (tx 0 x)) (i : J) :
    pd i (face g) x = lower (pd i.succ g (tx 0 x)) := by
  rw [← pd_tx_right c.dg]
  exact pd_clm_comp lower (c.dg.comp _ ((differentiableAt_const _).tx differentiableAt_id))

lemma connection (c : Chart g (tx 0 x)) (i j k : J) :
    christ g (tx 0 x) i.succ j.succ k.succ = christ (face g) x i j k := by
  unfold christ
  rw [Fin.sum_univ_succ]
  simp [c.pd_face, c.h0', lo, c.hh]
  rfl

private def restrict : T3 4 →L[ℝ] T3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun s i j k := s i.succ j.succ k.succ
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma pd_connection (c : Chart g (tx 0 x)) (a i j k : J) :
    pd a.succ (christ g) (tx 0 x) i.succ j.succ k.succ = pd a (christ (face g)) x i j k := by
  have e : christ (face g) =ᶠ[𝓝 x] fun y => restrict (christ g (tx 0 y)) :=
    c.soon_face.mono fun _ d => (funext fun _ => funext fun _ =>
      funext fun _ => d.connection ..).symm
  have d := (c.met.christ_contDiffAt (s := 5) le_rfl).differentiableAt (by decide)
  rw [e.pd_eq, pd_clm_comp (f := fun y => christ g (tx 0 y)) restrict
    (d.comp _ ((differentiableAt_const _).tx differentiableAt_id)), pd_tx_right d]
  rfl

variable [CurvatureAPI]

lemma curvature (c : Chart g (tx 0 x)) (i j k l : J) :
    riemann g (tx 0 x) i.succ j.succ k.succ l.succ = riemann (face g) x i j k l := by
  have e (a : J) : riemannUp g (tx 0 x) a.succ j.succ k.succ l.succ =
      riemannUp (face g) x a j k l := by
    unfold riemannUp; rw [Fin.sum_univ_succ]
    simp [c.connection, c.christ2, c.pd_connection]
  unfold riemann; rw [Fin.sum_univ_succ]; simp [e, c.g0']; rfl

variable [BianchiAPI]

/-- Second coefficient, intrinsic identification. -/
lemma schouten_face (c : Chart g (tx 0 x)) :
    lower (schouten g (tx 0 x)) =
      ricci (face g) x - (scalar (face g) x / 4) • face g x := by
  have e : riemann (face g) x = kulkarni (face g x) (lower (schouten g (tx 0 x))) := by
    funext i j k l
    rw [← c.curvature, sub_eq_zero.mp c.zero]; rfl
  have m := c.induced
  ext j l
  simp only [Matrix.sub_apply, Matrix.smul_apply, Coord.scalar, ricci_eq m.det_ne, e, kulkarni]
  tensor_ring! [m.isSymm.apply, m.isSymm.inv.apply, inv_mul_delta m.det_ne]

end Chart

/-! ## Normal derivatives -/

private lemma coefficients
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u h : V 4 → E}
    (cu : ContDiffAt ℝ 2 u (tx 0 x)) (ch : ContDiffAt ℝ 2 h (tx 0 x))
    (eq : ∀ᶠ p in 𝓝 (tx 0 x), 0 < z p → u p = z p • h p) :
    pd 0 u (tx 0 x) = h (tx 0 x) ∧
    pd 0 (pd 0 u) (tx 0 x) = (2 : ℝ) • pd 0 h (tx 0 x) := by
  have dz (y) := (cd_z (p := y) (k := 1)).differentiableAt one_ne_zero
  let v := h + z • pd 0 h
  have e : ∀ᶠ p in 𝓝 (tx 0 x), 0 < z p → pd 0 u p = v p := by
    filter_upwards [eq.eventually_nhds, ch.eventually (by decide)] with p a b hp
    have ev : u =ᶠ[𝓝 p] z • h := ((dz p).continuousAt.eventually (lt_mem_nhds hp)).mp a
    rw [ev.pd_eq, pd_smul (dz p) (b.differentiableAt (by decide)), pd_z, ite_eq_left rfl, one_smul]
    rfl
  have a := cu.pd 0 (m := 1) le_rfl
  have b := ch.pd 0 (m := 1) le_rfl
  have cv : ContDiffAt ℝ 1 v (tx 0 x) :=
    (ch.of_le (by decide)).add (cd_z.smul b)
  constructor
  · rw [reach a.continuousAt cv.continuousAt e]
    simp [v, z_tx]
  rw [reach (a.pd 0 (m := 0) le_rfl).continuousAt (cv.pd 0 (m := 0) le_rfl).continuousAt ?_]
  · have d := b.differentiableAt one_ne_zero
    unfold v
    rw [pd_add (ch.differentiableAt (by decide)) ((dz _).smul d), pd_smul (dz _) d,
      pd_z, ite_eq_left rfl, z_tx, one_smul, zero_smul, add_zero, two_smul]
  · filter_upwards [e.eventually_nhds] with p ep hp using
      Filter.EventuallyEq.pd_eq (((dz p).continuousAt.eventually (lt_mem_nhds hp)).mp ep)

def gamma (g : V 4 → Mat 4 4) (x : V 3) (t : ℝ) := lower (g (tx t x))

namespace Chart

lemma cd_gamma (c : Chart g (tx 0 x)) : ContDiffAt ℝ 6 (gamma g x) 0 :=
  lower.contDiff.contDiffAt.comp _ (c.met.contDiffAt.comp (f := fun t => tx t x) 0
    (contDiffAt_id.tx contDiffAt_const))

lemma deriv_gamma {t : ℝ} (d : DifferentiableAt ℝ g (tx t x)) :
    deriv (gamma g x) t = lower (pd 0 g (tx t x)) :=
  (lower.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_tx_left d)).deriv

lemma gamma_d (c : ContDiffAt ℝ 1 g (tx 0 x)) :
    deriv (gamma g x) =ᶠ[𝓝 0] gamma (pd 0 g) x :=
  ((hasDerivAt_tx_left' 0 x).continuousAt.eventually (c.eventually (by decide))).mono
    fun _ b => deriv_gamma (b.differentiableAt one_ne_zero)

variable [CurvatureAPI]

lemma stationary (c : Chart g (tx 0 x)) : deriv (gamma g x) 0 = 0 := by
  rw [deriv_gamma c.dg, c.first, map_zero]

lemma coeff (c : Chart g (tx 0 x)) :
    pd 0 (pd 0 g) (tx 0 x) = (-2 : ℝ) • schouten g (tx 0 x) ∧
    pd 0 (pd 0 (pd 0 g)) (tx 0 x) = (-4 : ℝ) • pd 0 (schouten g) (tx 0 x) := by
  have e := coefficients (h := (-2 : ℝ) • schouten g)
    (c.met.contDiffAt.pd 0 (by decide))
    (contDiffAt_const.smul (c.sch.of_le (by decide)))
    (c.soon.mono fun _ d => d.first_interior)
  refine ⟨e.1, ?_⟩
  rw [e.2, pd_const_smul, smul_smul]
  norm_num

lemma expansion [BianchiAPI] (c : Chart g (tx 0 x)) :
    iteratedDeriv 2 (gamma g x) 0 = (2 : ℝ) •
      ((Coord.scalar (face g) x / 4) • face g x - ricci (face g) x) ∧
    iteratedDeriv 3 (gamma g x) 0 = (-4 : ℝ) • lower (pd 0 (schouten g) (tx 0 x)) := by
  have a := c.met.contDiffAt.pd 0 (m := 2) (by decide)
  have b := a.pd 0 (m := 1) le_rfl
  have d : iteratedDeriv 2 (gamma g x) =ᶠ[𝓝 0] gamma (pd 0 (pd 0 g)) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (gamma_d (c.met.contDiffAt.of_le (by decide))).deriv.trans
      (gamma_d (a.of_le (by decide)))
  constructor
  · rw [d.self_of_nhds, gamma, c.coeff.1, map_smul, c.schouten_face, neg_smul, ← smul_neg, neg_sub]
  · rw [iteratedDeriv_succ, d.deriv_eq, deriv_gamma (b.differentiableAt one_ne_zero),
      c.coeff.2, map_smul]

end Chart

/-! ## Electric conservation -/

/-- electric part restricted to tangent indices. -/
def electric : T4 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun r := of fun i j => r 0 i.succ 0 j.succ
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

def flux (R : V 4 → T4 4) (x : V 3) := electric (R (tx 0 x))

variable {R : V 4 → T4 4}

structure Extends (g : V 4 → Mat 4 4) (R : V 4 → T4 4) (p : V 4) : Prop
    extends Chart g p where
  reg : ContDiffAt ℝ 1 R p
  eq : ∀ᶠ q in 𝓝 p, 0 < z q → R q = (z q)⁻¹ • weyl g q

namespace Extends

lemma nearby (c : Extends g R p) : ∀ᶠ q in 𝓝 p, Extends g R q := by
  filter_upwards [c.soon, c.reg.eventually (by decide), c.eq.eventually_nhds]
    with _ a b d using ⟨a, b, d⟩

lemma cont (c : Extends g R p) (i j k l : I) :
    ContinuousAt (fun q => R q i j k l) p :=
  (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    c.reg i) j) k) l).continuousAt

variable [CurvatureAPI] [BianchiAPI]

lemma current (c : Extends g R (tx 0 x)) (i j k : I) :
    R (tx 0 x) 0 i j k = cotton g (tx 0 x) i j k := by
  symm
  refine reach (c.ccont ..) (c.cont ..) ?_
  filter_upwards [c.eq, c.soon] with q e d h
  simpa [d.up] using (d.scale h).cotton_divided h.ne' (e h) i j k

lemma electric_eq (c : Extends g R (tx 0 x)) :
    flux R x = lower (pd 0 (schouten g) (tx 0 x)) :=
  Matrix.ext fun _ _ => (c.current ..).trans (c.cotton_electric ..)

omit [BianchiAPI] in
lemma symm (c : Extends g R (tx 0 x)) : (flux R x).IsSymm := by
  ext i j
  refine reach (c.cont 0 j.succ 0 i.succ) (c.cont 0 i.succ 0 j.succ) ?_
  filter_upwards [c.eq, c.soon] with q e d h
  simp only [e h, Pi.smul_apply]
  rw [d.two.weyl_swap]

lemma trace (c : Extends g R (tx 0 x)) : ((face g x)⁻¹ * flux R x).trace = 0 := by
  have h := c.three.trace_cotton 0
  have f i j : cotton g (tx 0 x) i.succ j.succ 0 = -flux R x i j := by
    rw [cotton_skew, ← c.current]; rfl
  have v i : cotton g (tx 0 x) i 0 0 = 0 := sub_self _
  rw [Fin.sum_univ_succ] at h
  simp only [v, mul_zero, Finset.sum_const_zero, zero_add] at h
  simp only [Fin.sum_univ_succ (n := 3), c.h0', Fin.succ_ne_zero, ↓reduceIte,
    zero_mul, zero_add, c.hh, f, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  simpa only [Matrix.trace, diag_apply, mul_apply, face] using h

omit [CurvatureAPI] [BianchiAPI] in
lemma cont_d (c : Extends g R p) (a i j k l : I) :
    ContinuousAt (fun q => nabla4 g R q a i j k l) p :=
  (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (c.met.nabla4_contDiffAt (t := 0) (by decide) c.reg) a) i) j) k) l).continuousAt

omit [BianchiAPI] in
lemma skew_d (c : Extends g R (tx 0 x)) (a i j k l : I) :
    nabla4 g R (tx 0 x) a i j k l = -nabla4 g R (tx 0 x) a j i k l := by
  refine reach (c.cont_d ..) (c.cont_d ..).neg (c.nearby.mono fun q d h => ?_)
  refine nabla4_skew_left g (d.reg.differentiableAt one_ne_zero) ?_ a i j k l
  filter_upwards [d.eq, d.soon, (cd_z (k := 0)).continuousAt.eventually (lt_mem_nhds h)]
    with y e m hy _ _ _ _
  simp only [e hy, Pi.smul_apply]
  rw [m.two.weyl_skew_left, smul_neg]

lemma div_r (c : Extends g R (tx 0 x)) (j k l : I) :
    ∑ a, ∑ i, (g (tx 0 x))⁻¹ a i * nabla4 g R (tx 0 x) a i j k l = 0 := by
  have co : ContinuousAt (fun q =>
      ∑ a, ∑ i, (g q)⁻¹ a i * nabla4 g R q a i j k l) (tx 0 x) :=
    tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
      ((c.met.inv_contDiffAt.matrix_elem _ _).continuousAt).mul (c.cont_d ..)
  refine reach co continuousAt_const (c.nearby.mono fun q d h => ?_)
  refine (d.scale h).div_divided h.ne' ?_ j k l
  filter_upwards [d.eq, (cd_z (k := 0)).continuousAt.eventually (lt_mem_nhds h)]
    with _ e hy using e hy

omit [BianchiAPI] in
lemma flux_current (c : Extends g R (tx 0 x)) (a i j : J) :
    nabla4 g R (tx 0 x) a.succ i.succ 0 0 j.succ = -nabla (face g) (flux R) x a i j := by
  have d := c.reg.differentiableAt one_ne_zero
  have e : pd a (flux R) x = electric (pd a.succ R (tx 0 x)) := by
    rw [← pd_tx_right d]
    exact pd_clm_comp electric (d.comp _ ((differentiableAt_const _).tx differentiableAt_id))
  rw [c.skew_d, nabla4, nabla, e, Fin.sum_univ_succ]
  simp only [c.connection, c.christ0, c.christ2, zero_mul, zero_add, add_zero]
  rfl

lemma conserved (c : Extends g R (tx 0 x)) : Coord.div (face g) (flux R) x = 0 := by
  funext j
  have v a : nabla4 g R (tx 0 x) a 0 0 0 j.succ = 0 :=
    neg_eq_self.mp (c.skew_d ..).symm
  have h := c.div_r 0 0 j.succ
  simp only [Fin.sum_univ_succ (n := 3), v, mul_zero, c.h0, Fin.succ_ne_zero, ↓reduceIte,
    zero_mul, Finset.sum_const_zero, zero_add, c.flux_current, c.hh, mul_neg, Finset.sum_neg_distrib,
    neg_eq_zero] at h
  exact h

end Extends

end Gauss
end

/-! ## Extension of divided Weyl and stress calculation -/

section

open _root_.Set _root_.Filter Topology _root_.Matrix
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {M : Mfd 4} {W : Wall M} {U : Set M} {k r : ℕ∞ω} {q : cyl}
variable {c : Collar M}

abbrev Back (T : M → T4 4) (f : V 4 → M) (p : V 4) :=
  pull4 (T (f p)) (jac (flat 4) M f p)

open Collar

namespace Collar.Valid

variable {p : V 4}

lemma third (hc : c.Valid W r U) (hp : p ∈ c.room q) :
    CdAt (flat 4) M 3 (c.entry q) p :=
  (hc.cd_entry hp).of_le (add_le_add_left hc.lo 1)

lemma omega_pos (hc : c.Valid W r U) (hp : p ∈ c.room q) (hz : 0 < Gauss.z p) :
    0 < W.Ω (c.entry q p) :=
  pos_of_mul_pos_right ((hc.depth_entry hp).symm ▸ (show 0 < p 0 from hz)) (hc.pos_entry hp).le

variable [CurvatureAPI]

lemma chart (hc : c.Valid W r U) (w : W.Local k U) (hp : p ∈ c.room q) :
    Gauss.Chart (c.table W q) p where
  met := (hc.metric_table hp).of_le hc.low
  shape := by
    filter_upwards [(hc.open_room q).mem_nhds hp] with y hy i
    have h := hc.dual_table hy (Pi.single i 1)
    rw [bil_single_left] at h
    simpa [mulVec, dotProduct, Pi.single_apply, eq_comm] using h
  vacuum := by
    filter_upwards [(hc.open_room q).mem_nhds hp] with y hy hz
    have i := w.interior_iff.mpr ⟨hc.maps_entry hy hz.le, hc.omega_pos hy hz⟩
    suffices pp : BoundaryLaw.Phys (c.table W q) Gauss.z
        ((flat 4).pullback M (c.entry q) W.g.mat) y from ⟨_, pp.metric, pp.eq, pp.ric⟩
    refine w.pull_phys ⟨(hc.metric_table hy).of_le hc.lo, Gauss.cd_z⟩
      (hc.third hy) (hc.det_entry hy) i hz.ne' ?_
    filter_upwards [(hc.open_room q).mem_nhds hy,
      (Gauss.cd_z (k := 0)).continuousAt.eventually (lt_mem_nhds hz)]
      with t ht h
    rw [hc.table_eq ht, Mfd.pullback, compactMat_eq (hc.omega_pos ht h),
      smul_pull, smul_smul, ← mul_pow, hc.depth_entry ht]; rfl

variable [ConformalAPI]

lemma back_weyl (hc : c.Valid W r U) (w : W.Local k U) (hp : p ∈ c.room q)
    (hz : 0 ≤ p 0) :
    Coord.weyl (c.table W q) p = c.tint q p ^ 2 • Back (M.weyl W.h.mat) (c.entry q) p := by
  have m := (w.isMetricAt (hc.maps_entry hp hz)).of_le w.low
  rw [Back, ← m.weyl_pullback (M := flat 4) (x := p) (f := c.entry q) (hc.third hp)
      (hc.det_entry hp), Mfd.weyl_flat]
  exact ((hc.metric_table hp).of_le hc.lo).conformal_weyl (Mfd.isMetricAt_flat_iff.mp
    (m.pullback (M := flat 4) (x := p) (f := c.entry q) (hc.third hp)
      (hc.det_entry hp))) ((hc.cd_tint hp).of_le hc.lo)
    (hc.pos_entry hp).ne' (((hc.open_room q).eventually_mem hp).mono fun _ => hc.table_eq)

end Collar.Valid

variable {x : M}

lemma eval_scaled (s : ℝ) (R : T4 4) (a b c d : V 4) :
    eval4 (s • R) a b c d = s * eval4 R a b c d := by
  simp only [eval4, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma pull_scaled (s : ℝ) (R : T4 4) (A : Mat 4 4) :
    pull4 (s • R) A = s • pull4 R A := by
  funext i j k l; exact eval_scaled ..

lemma zero_pull (A : Mat 4 4) : pull4 0 A = 0 := by
  simpa using pull_scaled 0 0 A

section
variable [CurvatureAPI] [ConformalAPI] [BianchiAPI]

namespace Local

lemma zero (w : W.Local k U) (hi : 16 ≤ k) (hx : x ∈ W.face U) :
    M.weyl W.h.mat x = 0 := by
  obtain ⟨c, hc, -, -, hq, e⟩ := Collar.exists_collar w le_rfl
    (le_trans (by decide) hi) hx
  have hp := floor_mem hq
  have z := (hc.chart w hp)
  have v : Coord.weyl (c.table W (W.mark x)) (floor (W.mark x)) = 0 := by
    rw [floor, box_apply] at z ⊢; exact z.zero
  rw [hc.back_weyl w hp (floor_time _).ge, Back, at_floor, e] at v
  have v' := (smul_eq_zero.mp v).resolve_left (pow_ne_zero _ (hc.pos_entry hp).ne')
  rw [← pull4_one (M.weyl W.h.mat x), ← mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (hc.det_entry hp)), pull4_mul, v', zero_pull]

lemma represent (w : W.Local k U) (hi : 16 ≤ k) (hx : x ∈ U) :
    M.weyl W.h.mat x = W.Ω x • W.rWeyl x := by
  by_cases z : W.Ω x = 0
  · rw [z, zero_smul]; exact w.zero hi ⟨hx, z⟩
  · simp [rWeyl, z, smul_inv_smul₀ z]

open BoundaryLaw

omit [BianchiAPI] in
lemma outward (w : W.Local k U) (hx : x ∈ W.face U) :
    fderiv ℝ (W.Ω ∘ (M.chart x).symm) (M.chart x x) (W.normal x) = 1 := by
  have a := w.chart_fields hx.1 (M.mem x)
  have b := a.bil_normal (W.normal x)
  rw [M.inChart_center] at b
  change bil _ _ (W.normal x) = _ at b
  rw [(w.equations hx.1).2, hx.2] at b
  rw [fderiv_apply_eq_sum_pd]
  simpa [smul_eq_mul, mul_comm] using b.symm

omit [BianchiAPI] [ConformalAPI] in
lemma nearby_weyl (w : W.Local k U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, Coord.weyl (M.inChart W.h.mat (M.chart x)) (M.chart x y) =
      pull4 (M.weyl W.h.mat y) (jac (flat 4) M (M.chart x).symm (M.chart x y)) := by
  obtain ⟨O, s, r⟩ := w.regularNear
  filter_upwards [r.isOpen.mem_nhds (s hx), (M.chart x).open_source.mem_nhds (M.mem x),
    w.reg.eventually hx] with y hy hm hd
  exact ((r.isMetricAt hy).of_le w.low).weyl_inChart (M.isChart x) hm
    ((cdAt_chart_symm hd hm).of_le (by
      have h := add_le_add_left w.low 1
      norm_num at h
      exact h))

omit [BianchiAPI] in
lemma recognize (w : W.Local k U) (hx : x ∈ W.face U) {T : M → T4 4}
    (cd : DifferentiableAt ℝ (Back T (M.chart x).symm) (M.chart x x))
    (e : ∀ᶠ y in 𝓝 x, M.weyl W.h.mat y = W.Ω y • T y) :
    W.rWeyl x = T x := by
  have l : Coord.weyl (M.inChart W.h.mat (M.chart x)) =ᶠ[𝓝 (M.chart x x)]
      fun p => (W.Ω ∘ (M.chart x).symm) p • Back T (M.chart x).symm p := by
    rw [← (M.chart x).map_nhds_eq (M.mem x)]
    refine eventually_map.mpr ?_
    filter_upwards [w.nearby_weyl hx.1, e,
      (M.chart x).open_source.mem_nhds (M.mem x)] with y b a h
    rw [b, a, pull_scaled, Back, Function.comp_apply, (M.chart x).left_inv h]
  have d := ((w.chart_fields hx.1 (M.mem x)).cd.of_le w.low).differentiableAt (by decide)
  rw [rWeyl, ite_eq_left hx.2, l.fderiv_eq, fderiv_fun_smul d cd]
  simp [w.outward hx, Back, jac_chart_symm, (M.chart x).left_inv (M.mem x), hx.2, pull4_one]

end Local

namespace Local

def dye (x : M) (T : V 4 → T4 4) (y : M) :=
  pull4 (T (M.chart x y)) (jac M (flat 4) (M.chart x) y)

variable {f : V 4 → M} {p : V 4}

omit [CurvatureAPI] [ConformalAPI] [BianchiAPI] in
lemma transport (hf : CdAt (flat 4) M (r+1) f p) (hx : f p ∈ (M.chart x).source)
    (reg : CdAt M M (r+1) id (f p)) {T : V 4 → T4 4}
    (ht : ContDiffAt ℝ r T (M.chart x (f p))) :
    ContDiffAt ℝ r (Back (dye x T) f) p := by
  let b := M.chart x ∘ f
  have cd : ContDiffAt ℝ (r+1) b p := cdAt_flat_iff.mp
    ((cdAt_chart reg hx).comp (M := flat 4) (f := f) p hf)
  have col i : ContDiffAt ℝ r (fun y => (jacmat b y).col i) p :=
    contDiffAt_pi.mpr fun _ => (cd.jacmat le_rfl).matrix_elem _ _
  have ct := ht.comp p (cd.of_le le_self_add)
  have g : ContDiffAt ℝ r (fun y => pull4 (T (b y)) (jacmat b y)) p :=
    contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
      contDiffAt_pi.mpr fun _ => ct.eval4 (col _) (col _) (col _) (col _)
  refine g.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt ((M.chart x).open_source.mem_nhds hx),
    (hf.of_le le_add_self).eventually (flat _).reg_one M.reg_one (by decide)]
    with y hy d
  rw [Back, dye, ← pull4_mul, ← jac_comp (M := flat 4) (f := f) y ((M.isChart x).cdAt hy) d]; rfl

lemma patch (w : W.Local k U) (hi : 16 ≤ k) (hx : x ∈ U) :
    ∃ T : V 4 → T4 4,
      (∀ s, s+3 ≤ k → ContDiffAt ℝ s T (M.chart x x)) ∧
      W.rWeyl =ᶠ[𝓝 x] dye x T := by
  let e := M.chart x
  let A := Coord.weyl (M.inChart W.h.mat e)
  let z := W.Ω ∘ e.symm
  let T := Division.quot z A
  have m := w.chart_fields hx (M.mem x)
  have in_ : ∀ᶠ y in 𝓝 x, W.Ω y = 0 → y ∈ W.face U :=
    (w.eventually hx).mono fun _ s h => ⟨s.mpr h.ge, h⟩
  have van : ∀ᶠ t in 𝓝 (e x), z t = 0 → A t = 0 := by
    rw [← e.map_nhds_eq (M.mem x)]
    refine eventually_map.mpr ?_
    filter_upwards [in_, w.nearby_weyl hx, e.open_source.mem_nhds (M.mem x)]
      with y k h hy zy
    change W.Ω (e.symm (e y)) = 0 at zy
    rw [e.left_inv hy] at zy
    exact h.trans (by rw [w.zero hi (k zy), zero_pull])
  have factor : ∀ᶠ y in 𝓝 x, M.weyl W.h.mat y = W.Ω y • dye x T y := by
    filter_upwards [w.nearby_weyl hx, (e.continuousAt (M.mem x)).eventually van,
      e.open_source.mem_nhds (M.mem x)] with y h v hy
    have q : W.Ω y • T (e y) = A (e y) :=
      (show z (e y) = W.Ω y by simp only [z, Function.comp_apply, e.left_inv hy]) ▸
        Division.smul_quot v
    rw [dye, ← pull_scaled, q.trans h, ← pull4_mul, (M.isChart x).jac_symm hy,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ((M.isChart x).det_jac_ne hy)), pull4_one]
  have cd (s) (le : s+3 ≤ k) : ContDiffAt ℝ s T (e x) := by
    have a := m.metric.weyl_contDiffAt (s := s+1) (by rw [add_assoc]; exact le)
    have sk : s ≤ k := le_self_add.trans le
    by_cases h : z (e x) = 0
    · have one : s+1 ≤ k := le_trans (by gcongr; decide) le
      refine Division.contDiffAt_quot (sk.trans w.high) (m.cd.of_le one) a ?_ van
      simp only [z, Function.comp_apply, e.left_inv (M.mem x)] at h
      intro f
      have v := w.outward ⟨hx, h⟩
      rw [f] at v
      exact zero_ne_one v
    · exact Division.contDiffAt_quot_of_ne (m.cd.of_le sk) (a.of_le le_self_add) h
  refine ⟨T, cd, ?_⟩
  have often := (cd 1 (le_trans (by decide) hi)).eventually (by decide)
  filter_upwards [in_, factor.eventually_nhds, (e.continuousAt (M.mem x)).eventually often,
    e.open_source.mem_nhds (M.mem x)] with y inc fe d hy
  by_cases o : W.Ω y = 0
  · have reg := (w.reg.cdAt (inc o).1).of_le (show 2 ≤ k+1 from w.low.trans le_self_add)
    refine w.recognize (inc o) ((transport (cdAt_chart_symm reg (M.mem y)) ?_ ?_ ?_
      (r := 1)).differentiableAt one_ne_zero) fe <;>
      rwa [(M.chart y).left_inv (M.mem y)]
  · rw [rWeyl, ite_eq_right o, fe.self_of_nhds, inv_smul_smul₀ o]

lemma cd_back (w : W.Local k U) (hi : 16 ≤ k) (le : r+3 ≤ k)
    (hf : CdAt (flat 4) M (r+1) f p) (hx : f p ∈ U) :
    ContDiffAt ℝ r (Back W.rWeyl f) p := by
  obtain ⟨T, c, d⟩ := w.patch hi hx
  have lo := add_le_add_left (le_self_add.trans le) 1
  refine (transport hf (M.mem _) ((w.reg.cdAt hx).of_le lo) (c r le)).congr_of_eventuallyEq
    ((hf.continuousAt.eventually d).mono fun _ h => by rw [Back, Back, h])

lemma cd_r (w : W.Local k U) (hi : 16 ≤ k) (le : r+3 ≤ k)
    (hx : x ∈ U) {y} (hy : x ∈ (M.chart y).source) :
    ContDiffAt ℝ r (Back W.rWeyl (M.chart y).symm) (M.chart y x) :=
  w.cd_back hi le (cdAt_chart_symm ((w.reg.cdAt hx).of_le
    (add_le_add_left (le_self_add.trans le) _)) hy) (by rwa [(M.chart y).left_inv hy])

end Local

section
omit [CurvatureAPI] [ConformalAPI] [BianchiAPI]

lemma pairing {p} {g : V 4 → Mat 4 4} (hd : (g p).det ≠ 0) (u : V 4 → ℝ) (v) :
    bil (g p) v (Coord.gradUp g u p) = fderiv ℝ u p v := by
  rw [bil, Coord.gradUp, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec,
    fderiv_apply_eq_sum_pd]
  rfl

lemma normal_pair (hd : (W.h.mat x).det ≠ 0) (v) :
    bil (W.h.mat x) v (W.normal x) = mderiv M W.Ω x v := by
  rw [normal, Mfd.gradUp, ← M.inChart_center W.h.mat x, pairing (by rwa [M.inChart_center]), mderiv]

lemma lift_norm {f : V 4 → M} {p} (hf : CdAt (flat 4) M 1 f p)
    (hu : CdAt M line 1 W.Ω (f p)) (hd : (jac (flat 4) M f p).det ≠ 0)
    (hm : (W.h.mat (f p)).det ≠ 0)
    {v : V 4} (h : ∀ w, bil ((flat 4).pullback M f W.h.mat p) w v =
      fderiv ℝ (W.Ω ∘ f) p w) :
    jac (flat 4) M f p *ᵥ v = W.normal (f p) := by
  apply mulVec_injective_iff_det_ne.mpr hm
  funext i
  rw [← bil_single_left, ← bil_single_left, normal_pair hm]
  obtain ⟨w, e⟩ := mulVec_surjective_iff_det_ne.mpr hd (Pi.single i 1)
  rw [← e, ← Mfd.bil_pullback, h, ← jac_mulVec_line _ 0, mulVec_mulVec,
    ← jac_comp (M := flat 4) (f := f) p hu hf, jac_mulVec_line, mderiv_flat]

lemma eval_stress0 (W : Wall M) (x : M) (u v : V 4) :
    bil (W.stress0 x) u v =
      (-2/3 : ℝ) * eval4 (W.rWeyl x) (W.normal x) u (W.normal x) v := by
  simp only [stress0, bil, mulVec, dotProduct, Matrix.smul_apply, of_apply, eval4, Pi.single_apply]
  tensor_ring!

end

namespace Local

lemma tensor (w : W.Local k U) (hi : 16 ≤ k) (le : r+3 ≤ k)
    (hx : x ∈ U) : M.TensorAt r W.stress0 x := by
  intro p hp
  let e := M.chart p
  let n := Coord.gradUp (M.inChart W.h.mat e) (W.Ω ∘ e.symm)
  have a := w.chart_fields hx hp
  have c : ContDiffAt ℝ r n (e x) := a.cd_gradUp (le_trans (by gcongr; decide) le)
  have R := w.cd_r hi le hx hp
  have h : ∀ᶠ y in 𝓝 (e x),
      jac (flat 4) M e.symm y *ᵥ n y = W.normal (e.symm y) := by
    obtain ⟨O, s, r⟩ := w.regularNear
    rw [← e.map_nhds_eq hp]
    refine eventually_map.mpr ?_
    filter_upwards [e.open_source.mem_nhds hp, r.isOpen.mem_nhds (s hx),
      w.cdNear.eventually hx] with y hy my u
    have m := r.isMetricAt my
    refine lift_norm ((M.isChart p).symm_cdAt (e.map_source hy))
      (by rw [e.left_inv hy]; exact u.of_le (le_trans (by decide) hi))
      ((M.isChart p).det_jac_symm_ne (e.map_source hy))
      (by rw [e.left_inv hy]; exact m.det_ne)
      (pairing (m.chart hy).det_ne _)
  refine contDiffAt_matrix.mpr fun i j => ?_
  have d := R.eval4 c (contDiffAt_const (c := Pi.single i 1)) c
    (contDiffAt_const (c := Pi.single j 1))
  refine ((contDiffAt_const (c := (-2/3 : ℝ))).mul d).congr_of_eventuallyEq (h.mono fun _ q => ?_)
  beta_reduce
  rw [← bil_single (M.inChart _ _ _), Mfd.inChart, Mfd.bil_pullback, eval_stress0, Back, eval4_pull4, q]

lemma regular_in (w : W.Local k U) (hi : 16 ≤ k) (le : r+3 ≤ k)
    {D f} (p : W.IsParam k U D f) (hq : q ∈ D) :
    cyl.TensorAt r (W.stressIn f) q := by
  have m := w.isMetricAt (p.maps hq).1
  have cf : CdAt cyl M (r+1) f q := (p.cd.cdAt (p.isOpen.mem_nhds hq)).of_le
    (le_trans (by gcongr; decide) le)
  have cs := cdAt_scale (m.tensorAt.of_le (le_self_add.trans le)) cf (p.first_time_neg hq)
  have t := (w.tensor hi le (p.maps hq).1).pullback cf
  intro y hy
  have a := contDiffAt_pi.mp (cs.contDiffAt hy (line.mem _)) 0
  refine (a.smul (t y hy)).congr_of_eventuallyEq (.of_forall fun _ => ?_)
  rw [Mfd.inChart, Mfd.pullback, stressIn, smul_pull]; rfl

end Local

end

namespace Collar

def dye (c : Collar M) (W : Wall M) (q : cyl) (p : V 4) :=
  c.tint q p • Back W.rWeyl (c.entry q) p

abbrev page (q : cyl) := cyl.chart q

variable {t : ℝ} {y : V 3} {p : V 4}

lemma block (T : Mat 4 4) (a b : V 3) :
    bil (Gauss.lower T) a b = bil T (tx 0 a) (tx 0 b) := by
  simp [bil, mulVec, dotProduct, Fin.sum_univ_succ (n := 3), Gauss.lo]

lemma gamma_table (c : Collar M) (W : Wall M)
    (hy : y ∈ (page q).target) (t : ℝ) :
    Gauss.gamma (c.table W q) y t =
      cyl.inChart (fun b => c.gamma W b t) (page q) y := by
  have m := (box_target q (tx t y)).mpr (by rwa [sp_tx])
  apply bil_ext
  intro a b
  rw [Gauss.gamma, block, table, Mfd.inChart, Mfd.bil_pullback, box_jac m,
    box_jac m, box_symm, Mfd.inChart, Mfd.bil_pullback]
  simp only [tx_zero, sp_tx, ← block]
  rfl

lemma seat (hp : tx 0 y ∈ c.room q) :
    y ∈ (page q).target ∧ (page q).symm y ∈ c.base := by
  have m := (box_target _ _).mp hp.1
  have d := hp.2
  rw [sp_tx] at m
  rw [mem_preimage, box_symm, sp_tx] at d
  exact ⟨m, d⟩

lemma rim (c : Collar M) (q : cyl) :
    c.entry q ∘ tx 0 = c.edge ∘ (page q).symm := by
  funext y
  rw [Function.comp_apply, entry, Function.comp_apply, box_symm, sp_tx]; rfl

lemma sign (c : Collar M) (q : cyl) (y) :
    c.entry q (tx 0 y) = c.edge ((page q).symm y) :=
  congrFun (c.rim q) y

namespace Valid

lemma face (hc : c.Valid W r U) (hp : tx 0 y ∈ c.room q) :
    Gauss.face (c.table W q) y = cyl.inChart cylMetric (page q) y := by
  change Gauss.gamma _ y 0 = _
  rw [gamma_table c W (seat hp).1]
  simp only [Mfd.inChart, Mfd.pullback, hc.gamma_zero _ (seat hp).2]

lemma tangential (hc : c.Valid W r U) (hp : tx 0 y ∈ c.room q) (v : V 3) :
    jac (flat 4) M (c.entry q) (tx 0 y) *ᵥ tx 0 v =
      jac cyl M c.edge ((page q).symm y) *ᵥ (jac (flat 3) cyl (page q).symm y *ᵥ v) := by
  have e := congrArg (fun f => jac (flat 3) M f y *ᵥ v) (c.rim q)
  rw [jac_comp (M := flat 3) (N := flat 4) y ((hc.cd_entry hp).of_le le_add_self)
    (cdAt_flat_iff.mpr (contDiffAt_const.tx contDiffAt_id)),
    jac_comp (M := flat 3) (N := cyl) y ((hc.param.cdAt (seat hp).2).of_le le_add_self)
      ((cyl.isChart q).symm_cdAt (seat hp).1), ← mulVec_mulVec, ← mulVec_mulVec] at e
  rw [← jacmat_tx_mulVec 0 y v]
  exact e

open Collar.Drift

lemma lift (hc : c.Valid W r U) (w : W.Local k U) (hp : p ∈ c.room q) (hz : p 0 = 0) :
    c.tint q p • (jac (flat 4) M (c.entry q) p *ᵥ N) = W.normal (c.entry q p) := by
  have m := hc.maps_entry hp hz.ge
  have e := (hc.cd_entry hp).of_le le_add_self
  have u := (w.cdNear.cdAt m).of_le (le_trans (by decide : (1 : ℕ∞ω) ≤ 2) w.low)
  have d := ((cdAt_iff_contDiffAt (flat 4) line).mp
    (u.comp (M := flat 4) (N := M) (f := c.entry q) p e)).differentiableAt one_ne_zero
  have da := ((hc.cd_tint hp).of_le hc.lo).differentiableAt (by decide)
  have ne := (hc.pos_entry hp).ne'
  have at0 : (W.Ω ∘ c.entry q) p = 0 := (mul_eq_zero.mp
    ((hc.depth_entry hp).trans hz)).resolve_left ne
  have eq : Gauss.z =ᶠ[𝓝 p] fun t => c.tint q t * (W.Ω ∘ c.entry q) t :=
    ((hc.open_room q).eventually_mem hp).mono fun _ h => (hc.depth_entry h).symm
  rw [← mulVec_smul]
  refine lift_norm e u (hc.det_entry hp) (w.isMetricAt m).det_ne (fun v => mul_left_cancel₀ ne ?_)
  calc
    _ = bil (c.table W q p) v N := by
      rw [hc.table_eq hp, smul_bil, bil_smul_right, ← mul_assoc, ← sq]; rfl
    _ = v 0 := by rw [bil_comm (hc.metric_table hp).isSymm, hc.dual_table hp]
    _ = fderiv ℝ Gauss.z p v := by rw [fderiv_apply_eq_sum_pd]; simp [Gauss.pd_z]
    _ = _ := by rw [eq.fderiv_eq, fderiv_fun_mul da d, at0, zero_smul, add_zero]; rfl

private lemma outer (a : ℝ) (R : T4 4) (n u v : V 4) :
    eval4 R (a • n) u (a • n) v = a * (a * eval4 R n u n v) := by
  simp only [eval4, Pi.smul_apply]
  tensor_ring

lemma scale (hc : c.Valid W r U) (hp : tx 0 y ∈ c.room q) :
    W.scale c.edge ((page q).symm y) * c.tint q (tx 0 y) = 1 := by
  rw [mul_comm, tint, Function.comp_apply, box_symm, sp_tx]
  exact hc.scale_eq (seat hp).2

lemma stress (hc : c.Valid W r U) (w : W.Local k U) (hp : tx 0 y ∈ c.room q) :
    cyl.inChart (W.stressIn c.edge) (page q) y =
      (-2/3 : ℝ) • Gauss.flux (c.dye W q) y := by
  ext i j
  rw [← bil_single (cyl.inChart _ _ _), Mfd.inChart, Mfd.bil_pullback, stressIn,
    smul_bil, Mfd.bil_pullback, ← hc.tangential hp, ← hc.tangential hp, ← sign,
    eval_stress0, ← hc.lift w hp rfl, tx_single_succ, tx_single_succ,
    outer, Matrix.smul_apply, smul_eq_mul]
  have z : Gauss.flux (c.dye W q) y i j = c.tint q (tx 0 y) * eval4
      (Back W.rWeyl (c.entry q) (tx 0 y)) N (Pi.single i.succ 1) N (Pi.single j.succ 1) := by
    rw [eval4_single]; rfl
  rw [z, Back, eval4_pull4, mul_left_comm, ← mul_assoc (W.scale _ _), hc.scale hp, one_mul]

variable [CurvatureAPI] [ConformalAPI] [BianchiAPI]

lemma extended (hc : c.Valid W r U) (w : W.Local k U) (hi : 16 ≤ k)
    (hp : tx 0 y ∈ c.room q) :
    Gauss.Extends (c.table W q) (c.dye W q) (tx 0 y) where
  toChart := hc.chart w hp
  reg := ((hc.cd_tint hp).of_le (le_trans (by decide) hc.lo)).smul
    (w.cd_back hi (le_trans (by decide) hi)
      ((hc.cd_entry hp).of_le (le_trans (by decide) (hc.lo.trans le_self_add)))
      (hc.maps_entry hp le_rfl))
  eq := by
    filter_upwards [(hc.open_room q).mem_nhds hp] with p h hz
    rw [eq_inv_smul_iff₀ hz.ne', hc.back_weyl w h hz.le, Back,
      w.represent hi (hc.maps_entry h hz.le), pull_scaled, dye, Back, smul_smul, smul_smul]
    unfold Gauss.z; rw [← hc.depth_entry h]
    congr 1; ring

end Collar.Valid

private lemma div_const (g h : V 3 → Mat 3 3) (x : V 3) (s : ℝ) :
    Coord.div g (fun y => s • h y) x = s • Coord.div g h x := by
  funext i
  simp only [Coord.div, Coord.nabla_fun_const_smul, Pi.smul_apply]
  tensor_ring!

def WardTest (τ : cyl → Mat 3 3) (q : cyl) :=
  (τ q).IsSymm ∧ ((cylMetric q)⁻¹ * τ q).trace = 0 ∧ cyl.div cylMetric τ q = 0

section
variable [CurvatureAPI] [ConformalAPI] [BianchiAPI]

lemma Collar.Valid.result (hc : c.Valid W r U) (w : W.Local k U) (hi : 16 ≤ k)
    (hq : q ∈ c.base) :
    c.Expansion W q ∧ WardTest (W.stressIn c.edge) q := by
  have hp := floor_mem hq
  rw [floor, box_apply] at hp
  let x := cyl.chart q q
  let e := cyl.chart q
  have near : ∀ᶠ y in 𝓝 x, tx 0 y ∈ c.room q :=
    (continuous_const.tx continuous_id').continuousAt ((hc.open_room q).mem_nhds hp)
  let g := c.table W q
  let F := Gauss.flux (c.dye W q)
  have a : Gauss.face g =ᶠ[𝓝 x] cyl.inChart cylMetric e :=
    near.mono fun _ => hc.face
  have b : cyl.inChart (W.stressIn c.edge) e =ᶠ[𝓝 x] fun y => (-2/3 : ℝ) • F y :=
    near.mono fun _ => hc.stress w
  have ax : Gauss.face g x = cylMetric q := a.self_of_nhds.trans (cyl.inChart_center ..)
  have bx : W.stressIn c.edge q = (-2/3 : ℝ) • Gauss.flux (c.dye W q) x :=
    (cyl.inChart_center ..).symm.trans b.self_of_nhds
  have strip : c.gamma W q = Gauss.gamma (c.table W q) x := funext fun t =>
    ((gamma_table c W (seat hp).1 t).trans (cyl.inChart_center ..)).symm
  have h := hc.extended w hi hp
  obtain ⟨second, third⟩ := h.expansion
  constructor
  · constructor <;> rw [strip]
    · exact h.cd_gamma
    · exact h.stationary
    · rw [second, ax, Coord.ricci_congr a, Coord.scalar_congr a]; rfl
    · rw [third, bx, h.electric_eq, smul_smul]
      norm_num
  · unfold WardTest; rw [bx, ← ax, Matrix.mul_smul, trace_smul, h.trace, smul_zero]
    refine ⟨h.symm.smul _, rfl, ?_⟩
    have v : Coord.div (Gauss.face g) F x = 0 := h.conserved
    rw [Mfd.div, Coord.div_congr a.symm b, div_const, v, smul_zero]

end

variable {D : Set cyl} {p : cyl → M}

lemma WardTest.congr {σ τ} (h : WardTest σ q) (e : σ =ᶠ[𝓝 q] τ) :
    WardTest τ q := by
  unfold WardTest
  rw [← cyl.div_congr .rfl e, ← e.self_of_nhds]
  exact h

lemma makeStress {τ} (o : IsOpen D)
    (h : ∀ q ∈ D, cyl.TensorAt r τ q ∧ WardTest τ q) :
    IsStress r D τ :=
  ⟨o, fun q hq => (h q hq).1, fun q hq => (h q hq).2.1,
    fun q hq => (h q hq).2.2.1, fun q hq => (h q hq).2.2.2⟩

section
variable [CurvatureAPI] [ConformalAPI]

lemma IsParam.collar (a : W.IsParam k U D p) (w : W.Local k U) (hi : 16 ≤ k) (hq : q ∈ D) :
    ∃ c : Collar M, c.Valid W 6 U ∧ q ∈ c.base ∧ c.edge =ᶠ[𝓝 q] p := by
  obtain ⟨c, hc, -, -, mem, eq⟩ :=
    Collar.exists_collar w le_rfl (le_trans (by decide) hi) (a.maps hq)
  rw [a.mark _ hq] at mem eq
  have l : 6+1 ≤ k := le_trans (by decide) hi
  exact ⟨c, hc, mem, hc.param.unique (w.of_le (by decide) l).toBasic (a.of_le l) mem hq eq⟩

variable [BianchiAPI]

lemma Local.ok (w : W.Local k U) (hi : 16 ≤ k) (le : r+3 ≤ k)
    (a : W.IsParam k U D p) (hq : q ∈ D) {τ} (e : W.stressIn p =ᶠ[𝓝 q] τ) :
    cyl.TensorAt r τ q ∧ WardTest τ q := by
  obtain ⟨c, hc, m, g⟩ := a.collar w hi hq
  have b := (hc.result w hi m).2
  have d : W.stressIn c.edge =ᶠ[𝓝 q] W.stressIn p :=
    g.eventuallyEq_nhds.mono fun _ => stressIn_congr
  exact ⟨(w.regular_in hi le a hq).congr e.symm, b.congr (d.trans e)⟩

omit [CurvatureAPI] [ConformalAPI] [BianchiAPI] in
lemma nonempty_of_mem (hq : q ∈ W.dom U) : Nonempty M :=
  by obtain ⟨x, _⟩ := hq; exact ⟨x⟩

lemma Good.make (w : W.Good k U) (hi : 16 ≤ k) (le : r+3 ≤ k) :
    IsStress r (W.dom U) (W.stress U) := by
  refine makeStress w.dom_open fun q hq => ?_
  have := nonempty_of_mem hq
  let a := w.isParam
  exact w.ok hi le a hq ((a.isOpen.eventually_mem hq).mono fun _ => a.stressIn_eq w.injOn)

end

/-! ## Covariance -/

section Imm

variable {N : Mfd 4} {X : Wall N} {T : Set N} {u : M → N} {d : Collar N}

lemma Collar.Valid.same_gamma
    (hc : c.Valid W r U) (hd : d.Valid X r T)
    (w : W.Local k U) (v : X.Local k T) (i : W.Imm X k U T u)
    (m : q ∈ c.base) (n : q ∈ d.base) (eq : u (c.edge q) = d.edge q) :
    c.gamma W q =ᶠ[𝓝[≥] 0] d.gamma X q := by
  obtain ⟨s, cs, conf⟩ := i.conformal w.toBasic v.toBasic
  have h := hc.compare hd w v i m n eq (cs.of_le w.low) False
    (fun y h => conf y (h.resolve_left id))
  have h' : ∀ᶠ p in 𝓝 ((0, q) : FGStrip), (0 : ℝ) < p.1 → (c.h W).mat p = (d.h X).mat p := by
    filter_upwards [h.eventually_nhds, hc.openD.mem_nhds m] with p hp pm z
    have ratio := (hp.self_of_nhds (.inr z.le)).2
    have e : d.e =ᶠ[𝓝 p] u ∘ c.e := by
      filter_upwards [hp, continuousAt_fst (Ioi_mem_nhds z)] with y hy hz using
        (hy (.inr (le_of_lt hz))).1.symm
    have inU := hc.maps p pm z.le
    have a : M.pullback N u X.h.mat (c.e p) = s (c.e p)^2 • W.h.mat (c.e p) :=
      congrArg Cone.g (conf _ inU).2.2
    rw [mat, mat, (Mfd.pullback_congr (M := FGStrip) (N := N) (f := d.e) e X.h.mat).self_of_nhds,
      Mfd.pullback_comp (i.cdAt_one inU) ((hc.cd_e pm).of_le le_add_self),
      Mfd.pullback, Mfd.pullback, a, smul_pull, smul_smul, ← mul_pow, ratio]
  have t : ContinuousAt (fun z : ℝ => ((z, q) : FGStrip)) 0 :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [t.eventually h'] with z hz nn
  rcases (mem_Ici.mp nn).eq_or_lt with rfl | pos
  · rw [hc.gamma_zero _ m, hd.gamma_zero _ n]
  rw [gamma, gamma, hz pos]

lemma Collar.Expansion.cubic {c : Collar M} (a : c.Expansion W q) :
    iteratedDerivWithin 3 (c.gamma W q) (Ici 0) 0 = (6 : ℝ) • W.stressIn c.edge q := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (a.cd.of_le (by decide)) self_mem_Ici, a.third]

variable [CurvatureAPI] [ConformalAPI] [BianchiAPI]

lemma Imm.invariant_in (i : W.Imm X k U T u) (w : W.Local k U) (v : X.Local k T)
    (hi : 16 ≤ k) (a : W.IsParam k U D p) (hq : q ∈ D) :
    X.stressIn (u ∘ p) q = W.stressIn p q := by
  obtain ⟨c, hc, m, f⟩ := a.collar w hi hq
  obtain ⟨d, hd, n, g⟩ := (i.isParam w.toBasic v.toBasic a).collar v hi hq
  have e := hc.same_gamma hd w v i m n (by rw [f.self_of_nhds]; exact g.self_of_nhds.symm)
  rw [← stressIn_congr g, ← stressIn_congr f, ← smul_right_inj (by norm_num : (6 : ℝ) ≠ 0),
    ← (hc.result w hi m).1.cubic, ← (hd.result v hi n).1.cubic]
  exact (e.iteratedDerivWithin_eq (e.eq_of_nhdsWithin self_mem_Ici)).symm

lemma Imm.invariant (i : W.Imm X k U T u) (w : W.Good k U) (v : X.Good k T)
    (hi : 16 ≤ k) (hq : q ∈ W.dom U) :
    W.stress U q = X.stress T q := by
  have := nonempty_of_mem hq
  let a := w.isParam
  rw [← a.stressIn_eq w.injOn hq, ← i.invariant_in w.toLocal v.toLocal hi a hq]
  exact (i.isParam w.toBasic v.toBasic a).stressIn_eq v.injOn hq

end Imm

variable {b : cyl → cyl}

lemma IsParam.pre (a : W.IsParam k U D p) (low : 1 ≤ k)
    (hq : b q ∈ D) (cd : CdAt cyl cyl 1 b q)
    {s : ℝ} (hs : 0 < s) (conf : cyl.pullback cyl b cylMetric q = s^2 • cylMetric q) :
    W.stressIn (p ∘ b) q = s • pull (W.stressIn p (b q)) (jac cyl cyl b q) := by
  have cp := (a.cdAt hq).of_le low
  have met : W.h.first cyl (p ∘ b) q = (W.scale p (b q)*s)^2 • cylMetric q := by
    rw [Lor.first, Mfd.pullback_comp cp cd, Mfd.pullback, ← Lor.first, a.first_eq hq, smul_pull,
      ← Mfd.pullback, conf, smul_smul, mul_pow]
  have sc : W.scale (p ∘ b) q = s * W.scale p (b q) := by
    rw [scale, met, Matrix.smul_apply, cylMetric_zero_zero, smul_eq_mul, mul_neg_one, neg_neg,
      Real.sqrt_sq (mul_pos (a.scale_pos hq) hs).le, mul_comm]
  rw [stressIn, stressIn, Mfd.pullback_comp cp cd, sc, smul_pull, smul_smul]; rfl

lemma Good.adapt {X : Wall M} (w : W.Good k U) (v : X.Good k U)
    (face : X.face U = W.face U) (mark : X.mark = b ∘ W.mark) (e : W.stressIn = X.stressIn)
    (inj : Function.Injective b) (cd : CdAt cyl cyl 1 b q)
    {s : ℝ} (hs : 0 < s) (conf : cyl.pullback cyl b cylMetric q = s^2 • cylMetric q) :
    W.stress U q = s • cyl.pullback cyl b (X.stress U) q := by
  have mem (y) : b y ∈ X.dom U ↔ y ∈ W.dom U := by
    rw [dom, mark, face, image_comp]
    exact inj.mem_set_image
  rw [Mfd.pullback]
  by_cases h : q ∈ W.dom U
  · have := nonempty_of_mem h
    have g : W.param U =ᶠ[𝓝 q] X.param U ∘ b := by
      filter_upwards [w.dom_open.mem_nhds h] with y hy
      have m := (mem y).mpr hy
      refine v.injOn (by rw [face]; exact w.isParam.maps hy) (v.isParam.maps m) ?_
      rw [Function.comp_apply, v.isParam.mark _ m, mark, Function.comp_apply, w.isParam.mark _ hy]
    have m := (mem _).mpr h
    rw [stress_of_mem h, stress_of_mem m, stressIn_congr g, e,
      v.isParam.pre (le_trans (by decide) v.low) m cd hs conf]
  · rw [stress_of_notMem h, stress_of_notMem (mt (mem q).mp h)]
    simp [pull]

theorem mkFGAPI [CurvatureAPI] [ConformalAPI] [BianchiAPI] : FGAPI where
  hessian_eq w _ hx := (w.equations hx).1
  normal_sq w _ hx := (w.equations hx).2
  exists_collar w lo hi _ hx := by
    obtain ⟨c, hc, i, -, a⟩ := Collar.exists_collar w lo hi hx
    exact ⟨c, hc, i, a⟩
  compact_collar w lo hi _ m := Collar.compact w lo hi m
  agree c d w _ m := c.through d w m
  map_collar i w v _ _ c d _ m := c.under_map d w v i m
  expansion hc w hi _ hq := (hc.result w hi hq).1
  weyl_eq w hi _ hx := w.represent hi hx
  regular_rWeyl w hi l _ hx _ hp := w.cd_r hi l hx hp
  isStressIn w hi l a := makeStress a.isOpen (fun _ hq => w.ok hi l a hq .rfl)
  isStress := Good.make
  stressIn_eq w a _ h := a.stressIn_eq w.injOn h
  stressIn_comp i w v hi _ _ a _ h := i.invariant_in w v hi a h
  stress_eq i w v hi _ h := i.invariant w v hi h
  stress_remark w hb q := (w.adapt (w.remark hb) rfl rfl rfl hb.bij.1
    ((hb.cd q).of_le (by decide)) (hb.pos q) (hb.conformal q)).symm
  stress_reverse w q := by
    simpa only [one_smul] using w.reverse.adapt w rfl
      (funext (fun _ => (cylRev_rev _).symm)) rfl cylRev_involutive.injective
      (cd_cylRev q) zero_lt_one (by rw [one_pow, one_smul]; exact cylRev_pull q)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wall.mkFGAPI

/-! ## Cylinder curvature and smooth second jet -/

section

open _root_.Set _root_.Filter Topology _root_.Matrix
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace Stereo

open Coord
local notation "J" => Fin 3

def P : Mat 3 3 := 1 - single 0 0 1

lemma sym (i j : J) : P i j = P j i := by
  simp only [P, Matrix.sub_apply, one_apply, single, of_apply, and_comm, eq_comm]

lemma trace : ∑ i, P i i = 2 := by norm_num +decide [single, P, Fin.sum_univ_three]

lemma pp (i j : J) : ∑ a, P i a * P a j = P i j := by
  change (P * P) i j = _
  rw [P, sub_mul, one_mul, mul_sub, mul_one, single_mul_single_same, one_mul, sub_self, sub_zero]

def X : V 3 →L[ℝ] V 3 := (Matrix.toLin' P).toContinuousLinearMap
def d (x : V 3) := 1 + X x ⬝ᵥ X x
def f (x : V 3) : ℝ := 2 / d x
def w (x : V 3) := (-f x) • X x
def g (x : V 3) : Mat 3 3 := (1 + f x * f x) • P - 1

variable (x : V 3)

lemma px (i) : ∑ j, P i j * X x j = X x i := by
  change ∑ j, P i j * (∑ a, P j a * x a) = ∑ a, P i a * x a
  tensor_ring [pp]

lemma pos : 0 < d x := add_pos_of_pos_of_nonneg zero_lt_one (dotProduct_star_self_nonneg _)
lemma inv : f x * (f x)⁻¹ = 1 := mul_inv_cancel₀ (div_pos (by norm_num) (pos x)).ne'
lemma pw (i) : ∑ j, P i j * w x j = w x i := by
  simp only [w, Pi.smul_apply]; tensor_ring [px x]

lemma ww : ∑ i, w x i * w x i = 2*f x - f x^2 := by
  simp only [w, Pi.smul_apply]
  calc
    _ = f x^2 * (d x - 1) := by unfold d dotProduct; tensor_ring
    _ = _ := by have := pos x; unfold f; field_simp

lemma dx (i j) : pd i X x j = P j i := by
  rw [pd, X.fderiv]
  change (∑ a, P j a * (Pi.single i 1 : V 3) a) = _
  simp [Pi.single_apply]

lemma dd : DifferentiableAt ℝ d x :=
  (X.differentiableAt.dotProduct X.differentiableAt).const_add _

lemma df : DifferentiableAt ℝ f x :=
  by
    unfold f; simp only [div_eq_mul_inv]
    exact ((dd x).inv (pos x).ne').const_mul 2

lemma dw : DifferentiableAt ℝ w x := (df x).neg.smul X.differentiableAt

lemma fd : f x * d x = 2 := div_mul_cancel₀ _ (pos x).ne'

lemma df_eq (i) : pd i f x = f x * w x i := by
  have s : pd i d x = 2 * X x i := by
    unfold d; rw [pd_const_add, pd_dotProduct X.differentiableAt X.differentiableAt]
    simp only [dotProduct, dx]; tensor_ring! [sym, px x]
  have e := pd_fun_mul (i := i) (df x) (dd x)
  rw [show (fun y => f y * d y) = _ from funext fd, pd_const, s] at e
  simp only [w, Pi.smul_apply, smul_eq_mul]
  apply mul_right_cancel₀ (pos x).ne'
  linear_combination -e + f x * X x i * fd x

lemma dw_eq (i j) : pd i w x j = w x i * w x j - f x * P j i := by
  unfold w
  rw [pd_fun_smul (c := fun y => -f y) (df x).neg X.differentiableAt, pd_fun_neg, df_eq, Pi.add_apply]
  simp only [w, Pi.smul_apply, dx]
  tensor_ring!

lemma dg (i j k) : pd i g x j k = 2*f x^2 * w x i * P j k := by
  unfold g
  rw [pd_sub_const, pd_fun_smul (c := fun y => 1 + f y * f y)
      (((df x).mul (df x)).const_add 1) (differentiableAt_const _),
    pd_const, smul_zero, add_zero, pd_const_add, pd_fun_mul (df x) (df x), df_eq, Matrix.smul_apply]
  tensor_ring

lemma inverse : (g x)⁻¹ = (1+(f x)⁻¹^2) • P - 1 := by
  apply Matrix.inv_eq_left_inv
  ext i j
  simp only [g, mul_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply]
  tensor_ring! [pp, inv x]

def L : V 3 →L[ℝ] T3 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i j k => P i k * v j + P i j * v k - P j k * v i
      map_add' := by intros; ext; simp only [Pi.add_apply]; ring
      map_smul' := by intros; ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }

lemma L_eq (v : V 3) (i j k) :
    L v i j k = P i k * v j + P i j * v k - P j k * v i := rfl

lemma christ_eq : christ g = fun y => L (w y) := by
  funext y i j k
  simp only [christ, dg, inverse, Matrix.sub_apply, Matrix.smul_apply, one_apply, L_eq]
  tensor_ring! [sym, pp, pw y, inv y]

lemma ric : Coord.ricci g x = f x^2 • P := by
  ext
  simp only [Coord.ricci, of_apply, riemannUp, christ_eq, pd_clm_comp L (dw x),
    L_eq, dw_eq, Matrix.smul_apply]
  tensor_ring! [sym, pp, trace, pw x, ww x]

lemma scalar : Coord.scalar g x = 2 := by
  simp only [Coord.scalar, ric, inverse, Matrix.sub_apply, Matrix.smul_apply, one_apply]
  tensor_ring! [sym, pp, trace, inv x]

lemma factor : sph.factor (sp x) = f x := by
  have e : X x = tx 0 (sp x) := by
    change P *ᵥ x = _
    rw [P, sub_mulVec, one_mulVec, single_mulVec]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [sp]
  simp [sph.factor, f, d, e, dotProduct, Fin.sum_univ_succ (n := 2)]

lemma bil_g (u v : V 3) :
    bil (g x) u v = -(u 0 * v 0) + bil (f x ^ 2 • 1) (sp u) (sp v) := by
  rw [g, sub_bil, smul_bil, P, sub_bil, smul_bil]
  simp only [bil, one_mulVec, single_mulVec]
  rw [show Function.update (0 : V 3) 0 (1 * v 0) = (Pi.single 0 (1 * v 0) : V 3) from rfl, dotProduct_single]
  simp only [dotProduct,
    Fin.sum_univ_succ (n := 2), sp]
  ring

lemma in_chart (q : cyl) :
    cyl.inChart cylMetric (cyl.chart q) = g := by
  let e := (sph 2).chart q.2
  have inv : ((cyl.chart q).symm : V 3 → cyl) = fun y => (y 0, (e.symm ∘ sp) y) := by
    funext y
    have s : ((vprod 1 2).symm y).2 = sp y := by funext i; fin_cases i <;> rfl
    rw [Function.comp_apply, ← s]; rfl
  funext y
  have j (v) : jac (flat 3) cyl (cyl.chart q).symm y *ᵥ v =
      tx (v 0) (jac (flat 2) (sph 2) e.symm (sp y) *ᵥ sp v) := by
    have c : CdAt (flat 3) line 1 (fun x => x 0) y :=
      (cdAt_iff_contDiffAt (flat 3) line).2 (contDiffAt_pi.mp contDiffAt_id 0)
    have d := ((sph 2).isChart q.2).symm_cdAt (show sp y ∈ e.target from trivial)
    have pack (a b) : vprod 1 2 (a, b) = tx (a 0) b := by funext i; fin_cases i <;> rfl
    rw [inv, jac_prodMk c (d.comp (M := flat 3) (N := flat 2) (f := sp) y (cd_sp y)),
      vstack_mulVec, pack, jac_mulVec_line, mderiv_flat,
      jac_comp (M := flat 3) (N := flat 2) (f := sp) y d (cd_sp y), ← mulVec_mulVec, jac_sp]
    congr 1
    change fderiv ℝ (fun x : V 3 => id x 0) y v = _
    rw [fderiv_apply (Φ := id) differentiableAt_id, fderiv_id]; rfl
  have rr : pull (sph.round (e.symm (sp y))) (jac (flat 2) (sph 2) e.symm (sp y)) =
      sph.factor (sp y) ^ 2 • 1 := sph.round_in_stereo _ _
  apply bil_ext
  intro u v
  rw [bil_g, Mfd.inChart, Mfd.bil_pullback, j, j, inv, bil_cylMetric,
    tx_zero, tx_zero, sp_tx, sp_tx, ← factor, ← rr, bil_pull]; rfl

lemma explicit (q : cyl) :
    gammaTwo q = (-1/2 : ℝ) • cylMetric q - single 0 0 1 := by
  rw [gammaTwo, Mfd.scalar, Mfd.ricci, ← cyl.inChart_center cylMetric, in_chart, scalar, ric, g, P]
  module

end Stereo

namespace Gauss

/- Divide twice by depth. Only the boundary values of the second quotient
enter the second jet, also after pullback along smooth maps. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f h R : V 4 → E} {a : V 4 → ℝ} {p : V 4} {x : V 3}

lemma square (ca : ContDiffAt ℝ 2 a p) (ch : ContDiffAt ℝ 2 h p)
    (cr : ContDiffAt ℝ 2 R p)
    (e : f =ᶠ[𝓝 p] fun y => h y + a y • a y • R y)
    (zero : a p = 0) :
    f p = h p ∧ (∀ i, pd i f p = pd i h p) ∧
    ∀ i j, pd i (pd j f) p = pd i (pd j h) p + (2 * pd i a p * pd j a p) • R p := by
  let b := a • R
  have cb : ContDiffAt ℝ 2 b p := ca.smul cr
  have d (i) : pd i f =ᶠ[𝓝 p] pd i h + (pd i a • b + a • pd i b) := by
    filter_upwards [e.eventuallyEq_nhds, ch.eventually (by decide),
      ca.eventually (by decide), cb.eventually (by decide)] with y eq u v w
    change f =ᶠ[𝓝 y] h + a • b at eq
    have r := v.differentiableAt (by decide)
    have s := w.differentiableAt (by decide)
    rw [eq.pd_eq, pd_add (u.differentiableAt (by decide)) (r.smul s), pd_smul r s]; rfl
  have da := ca.differentiableAt (by decide)
  have db := cb.differentiableAt (by decide)
  have bz : b p = 0 := by simp [b, zero]
  have dbz (i) : pd i b p = pd i a p • R p := by
    rw [show b = a • R from rfl, pd_smul da (cr.differentiableAt (by decide)), zero, zero_smul, add_zero]
  refine ⟨by simp only [e.self_of_nhds, zero, zero_smul, add_zero],
    fun i => by simp [(d i).self_of_nhds, bz, zero], fun i j => ?_⟩
  have w := (ca.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have v := (cb.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have u := (ch.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [(d j).pd_eq, pd_add u ((w.smul db).add (da.smul v)),
    pd_add (w.smul db) (da.smul v), pd_smul w db, pd_smul da v, bz, dbz, dbz, zero]
  module

lemma smooth_square {n} {u : V n → V 4} {y} (cu : ContDiffAt ℝ ∞ u y)
    (ca : ContDiffAt ℝ ∞ a (u y)) (ch : ContDiffAt ℝ ∞ h (u y))
    (cr : ContDiffAt ℝ 2 R (u y))
    (trace : ContDiffAt ℝ ∞ (R ∘ u) y)
    (e : f =ᶠ[𝓝 (u y)] fun p => h p + a p • a p • R p)
    (zero : ∀ᶠ t in 𝓝 y, a (u t) = 0)
    {l : List (Fin 4)} (hl : l.length ≤ 2) :
    ContDiffAt ℝ ∞ (pds l f ∘ u) y := by
  have low : 2 ≤ (∞ : ℕ∞ω) := by decide
  have reg := ((ca.of_le low).eventually (by decide)).and
    (((ch.of_le low).eventually (by decide)).and (cr.eventually (by decide)))
  have jets := (zero.and (cu.continuousAt.eventually (e.eventuallyEq_nhds.and reg))).mono
    fun _ b => square b.2.2.1 b.2.2.2.1 b.2.2.2.2 b.2.1 b.1
  have hi : (l.length : ℕ∞ω) ≤ 2 := by exact_mod_cast hl
  have d := (ch.pds (m := ∞) l ((add_le_add le_rfl hi).trans le_rfl)).comp _ cu
  have m i := (ca.pd (m := ∞) i le_rfl).comp _ cu
  match l with
  | [] => exact d.congr_of_eventuallyEq (jets.mono fun _ b => b.1)
  | [i] => exact d.congr_of_eventuallyEq (jets.mono fun _ b => b.2.1 i)
  | [i, j] =>
    exact (d.add ((((contDiffAt_const (c := (2 : ℝ))).mul (m i)).mul (m j)).smul trace)).congr_of_eventuallyEq
      (jets.mono fun _ b => b.2.2 i j)
  | _ :: _ :: _ :: _ => simp at hl

open Coord Division

lemma split_zero (hz : z p = 0) : tx 0 (sp p) = p := hz ▸ tx_sp p

lemma divide [CompleteSpace E]
    (cf : ContDiffAt ℝ 4 f p) (ch : ContDiffAt ℝ ∞ h p)
    (jets : ∀ᶠ y in 𝓝 p, z y = 0 → f y = h y ∧ pd 0 f y = pd 0 h y) :
    ∃ R, ContDiffAt ℝ 2 R p ∧ f =ᶠ[𝓝 p] fun y => h y + z y • z y • R y := by
  have hn : fderiv ℝ z p ≠ 0 := fun e => by simpa [pd, e] using pd_z 0 p
  have zero := jets.mono (show ∀ y, _ → z y = 0 → (f-h) y = 0 from
    fun _ a b => sub_eq_zero.mpr (a b).1)
  have c := ch.of_le (by decide : (4 : ℕ∞ω) ≤ ∞)
  let Q := Division.quot z (f-h)
  have cq : ContDiffAt ℝ 3 Q p := contDiffAt_quot (by decide) cd_z (cf.sub c) hn zero
  have e : z • Q =ᶠ[𝓝 p] f - h := zero.mono fun _ => smul_quot
  have zero₂ : ∀ᶠ y in 𝓝 p, z y = 0 → Q y = 0 := by
    filter_upwards [jets, e.eventuallyEq_nhds, cf.eventually (by decide), c.eventually (by decide),
      cq.eventually (by decide)] with y j a u v w hz
    have eq := a.pd_eq (i := 0)
    rw [pd_smul ((cd_z (k := 1)).differentiableAt one_ne_zero) (w.differentiableAt (by decide)),
      pd_sub (u.differentiableAt (by decide)) (v.differentiableAt (by decide)), (j hz).2, hz, pd_z] at eq
    simpa using eq
  refine ⟨_, contDiffAt_quot (by decide) cd_z cq hn zero₂, ?_⟩
  filter_upwards [e, zero₂] with y a b
  rw [smul_quot b]
  exact (sub_eq_iff_eq_add'.mp a.symm)

section

local notation "I" => Fin 4
variable {g : V 4 → Mat 4 4}

lemma block {b : V 3 → Mat 4 4} {r s : V 4}
    (e : ∀ᶠ y in 𝓝 x, (∀ i, b y 0 i = r i) ∧ ∀ i, b y i 0 = s i)
    (cd : ContDiffAt ℝ ∞ (fun y => lower (b y)) x) :
    ContDiffAt ℝ ∞ b x := by
  refine contDiffAt_matrix.mpr (Fin.cases (fun j =>
    contDiffAt_const.congr_of_eventuallyEq (e.mono fun _ u => u.1 j)) fun i =>
    Fin.cases (contDiffAt_const.congr_of_eventuallyEq (e.mono fun _ u => u.2 i.succ)) fun j => ?_)
  exact contDiffAt_matrix.mp cd i j

variable [CurvatureAPI]

lemma Chart.split [BianchiAPI] (c : Chart g (tx 0 x))
    (cg : ContDiffAt ℝ ∞ (face g) x) :
    ∃ h R : V 4 → Mat 4 4, ContDiffAt ℝ ∞ h (tx 0 x) ∧ ContDiffAt ℝ 2 R (tx 0 x) ∧
      ContDiffAt ℝ ∞ (R ∘ tx 0) x ∧
      g =ᶠ[𝓝 (tx 0 x)] fun y => h y + z y • z y • R y := by
  have edge : ContDiffAt ℝ ∞ (g ∘ tx 0) x :=
    block (r := fun i => if i = 0 then 1 else 0) (s := fun i => if i = 0 then 1 else 0)
      (c.soon_face.mono fun _ d => ⟨d.g0, d.g0'⟩) cg
  have cp : ContDiffAt ℝ ∞ (fun y => schouten g (tx 0 y)) x := by
    have m : IsMetricAt ∞ (face g) x := { c.induced with contDiffAt := cg }
    refine block (r := 0) (s := 0) (c.soon_face.mono fun _ d => ⟨d.P0, d.P0'⟩)
      (((m.ricci_contDiffAt le_rfl).sub (((m.scalar_contDiffAt le_rfl).div_const 4).smul cg)
        ).congr_of_eventuallyEq (c.soon_face.mono fun _ d => d.schouten_face))
  let h := (g ∘ tx 0) ∘ sp
  have ch : ContDiffAt ℝ ∞ h (tx 0 x) :=
    ContDiffAt.comp _ (by rw [sp_tx]; exact edge) contDiffAt_id.sp
  have ch2 := (ch.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by decide)
  have jets : ∀ᶠ y in 𝓝 (tx 0 x), z y = 0 → g y = h y ∧ pd 0 g y = pd 0 h y := by
    filter_upwards [c.soon, ch2] with y d u hz
    rw [← split_zero hz] at d u ⊢
    rw [d.first, ← (hasDerivAt_tx_left (u.differentiableAt (by decide))).deriv]
    simp [h]
  obtain ⟨R, cr, e⟩ := divide (c.met.contDiffAt.of_le (by decide)) ch jets
  refine ⟨h, R, ch, cr, ?_, e⟩
  have line : ContDiffAt ℝ ∞ (tx 0) x := contDiffAt_const.tx contDiffAt_id
  have dh := ((ch.pd (m := ∞) 0 le_rfl).pd (m := ∞) 0 le_rfl).comp _ line
  refine (cp.neg.sub ((contDiffAt_const (c := (2 : ℝ)⁻¹)).smul dh)).congr_of_eventuallyEq ?_
  filter_upwards [c.soon_face, line.continuousAt.eventually
    (ch2.and ((cr.eventually (by decide)).and e.eventuallyEq_nhds))]
    with y d ⟨u, v, germ⟩
  have s := (square cd_z u v germ rfl).2.2 0 0
  rw [d.coeff.1, pd_z, ite_eq_left rfl, mul_one, mul_one] at s
  change R (tx 0 y) = -schouten g (tx 0 y) - (2 : ℝ)⁻¹ • pd 0 (pd 0 h) (tx 0 y)
  rw [← smul_right_inj (by norm_num : (2 : ℝ) ≠ 0), eq_sub_of_add_eq' s.symm]
  module

end
end Gauss

open Collar

theorem mkHemAPI [CurvatureAPI] [BianchiAPI] : HemAPI where
  gammaTwo_eq := Stereo.explicit
  contDiffAt_pds {M W c k r U} hc w _ {n F u x} hF cu mem edge {l} hl := by
    let q := (F (u x)).2
    let y := page q q
    have val : F (u x) = (0, q) := Prod.ext edge.self_of_nhds rfl
    have hp : tx 0 y ∈ c.room q := by
      rw [val] at mem
      have h := floor_mem mem
      rw [floor, box_apply] at h
      exact h
    have cg : ContDiffAt ℝ ∞ (Gauss.face (c.table W q)) y :=
      ((isMetricAt_cylMetric ∞ q).tensorAt q (cyl.mem q)).congr_of_eventuallyEq
        (((continuous_const.tx continuous_id').continuousAt.eventually
          ((hc.open_room q).eventually_mem hp)).mono fun _ => hc.face)
    obtain ⟨h, R, ch, cr, t, e⟩ := (hc.chart w hp).split cg
    let b := box q ∘ F
    have by' : b (u x) = tx 0 y := by rw [show b (u x) = _ from Function.comp_apply .., val, box_apply]
    have m : F (u x) ∈ (box q).source := by rw [val]; exact FGStrip.mem _
    have cb : CdAt (flat 4) (flat 4) ∞ b (u x) :=
      ((box_chart q ∞).cdAt m).comp (M := flat 4) (N := FGStrip) (f := F) (u x) hF
    have cb' : ContDiffAt ℝ ∞ b (u x) := cdAt_flat_iff.mp cb
    have zero : ∀ᶠ v in 𝓝 x, (Gauss.z ∘ b) (u v) = 0 := edge.mono fun v z => by
      change Gauss.z (box q _) = _
      rw [box_apply]; exact z
    rw [← by'] at ch cr e
    have tr : ContDiffAt ℝ ∞ (R ∘ (b ∘ u)) x := by
      have bt := (cb'.comp x cu).sp
      have t' : ContDiffAt ℝ ∞ (R ∘ tx 0) (sp (b (u x))) := by rwa [by', sp_tx]
      exact (t'.comp (f := fun v => sp (b (u v))) x bt).congr_of_eventuallyEq
        (zero.mono fun _ h => (congrArg R (Gauss.split_zero h)).symm)
    let k' : 2 ≤ (∞ : ℕ∞ω) := by decide
    have J := cb'.jacmat (r := ∞) le_rfl
    have j := J.of_le k'
    have ju := J.comp x cu
    refine Gauss.smooth_square (h := Coord.pullback b h) (R := Coord.pullback b R)
      cu (Gauss.cd_z.comp _ cb')
      ((J.matrix_transpose.matrix_mul (ch.comp _ cb')).matrix_mul J)
      ((j.matrix_transpose.matrix_mul (cr.comp _ (cb'.of_le k'))).matrix_mul j)
      ((ju.matrix_transpose.matrix_mul tr).matrix_mul ju) ?_ zero hl
    have vf : F =ᶠ[𝓝 (u x)] (box q).symm ∘ b :=
      (hF.continuousAt.eventually ((box q).open_source.eventually_mem m)).mono
        fun _ z => ((box q).left_inv z).symm
    have i := (box_chart q 1).symm_cdAt ((box q).map_source m)
    filter_upwards [cb.continuousAt.eventually (i.eventually reg_flat regStrip (by decide)),
      (cb.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).eventually reg_flat reg_flat (by decide),
      cb.continuousAt.eventually e, Mfd.pullback_congr (M := flat 4) (N := FGStrip) vf (c.h W).mat]
      with p d a t eq
    rw [eq, Mfd.pullback_comp d a]
    change pull (c.table W q (b p)) _ = _
    rw [t, add_pull, smul_pull, smul_pull]; rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wall.mkHemAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
