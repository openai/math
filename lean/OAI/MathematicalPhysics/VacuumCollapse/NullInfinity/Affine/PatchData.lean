module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The boundary estimate used in Paper II.A

On a convex subchart, the Hessian and connection estimates in Paper II,
lines 643–650, control the difference between the normals at a boundary
point and an interior point. The estimate also works on the continued
collar of a terminal cut. Points on the segment may lie outside the
physical spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.PatchData

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.Assembly.Main Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {S : Scene}

open SmoothBranching SmoothBranching.Extensions

variable (d : PatchData S)

/-- Interior differential estimates used to reach the boundary. -/
structure InteriorEstimates (x : V 4) : Prop where
  metric : Coord.IsMetricAt 1 d.h x
  diff : DifferentiableAt ℝ d.N x
  normal : ‖d.N x‖ ≤ d.C
  christ (v) : ‖d.Γ x (d.N x) v‖ ≤ d.C * ‖v‖
  leading : |d.ψ x| ≤ d.C / √(y x)
  mixed (v) : ‖d.Hess x v - (d.ψ x * y v) • d.N x‖ ≤ d.C * √(y x) * ‖v‖

theorem Optical.interior {x} (o : d.Optical x) : d.InteriorEstimates x :=
  ⟨o.metric, o.diff, o.bounded_N, o.christ_N, o.leading, o.mixed⟩

private theorem leading_bound {z v : V 4} (e : d.InteriorEstimates z)
    {t : ℝ} (ht : 0 < t) (hv : 0 < y v) (hz : y z = t ^ 2 * y v) :
    |d.ψ z * y (t • v)| ≤ d.C * √(y v) := by
  have hp : 0 < √(y z) := by rw [hz]; positivity
  have hs : √(y z) * √(y v) = t * y v := by
    rw [hz, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le,
      mul_assoc, Real.mul_self_sqrt hv.le]
  rw [abs_mul, show y (t • v) = t * y v from rfl,
    abs_of_pos (mul_pos ht hv), ← hs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp e.leading) (Real.sqrt_nonneg _)

private theorem derivative_bound {z v : V 4} (e : d.InteriorEstimates z) (hC : 0 ≤ d.C)
    {t R : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hv : 0 < y v)
    (hz : y z = t ^ 2 * y v) (bound : √(y z) ≤ R) :
    ‖fderiv ℝ d.N z (t • v)‖ ≤
      (d.C * R + d.C * d.C + d.C) * (‖v‖ + √(y v)) := by
  let L := ‖v‖ + √(y v)
  let w := t • v
  let A := (d.ψ z * y w) • d.N z
  have hw : ‖w‖ ≤ L := by
    rw [show w = t • v from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hR := (Real.sqrt_nonneg _).trans bound
  have herror : ‖d.Hess z w - A‖ ≤ d.C * R * L :=
    (e.mixed w).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left bound hC) hw (norm_nonneg _) (mul_nonneg hC hR)
  have hA : ‖A‖ ≤ d.C * d.C * L := by
    rw [show A = (d.ψ z * y w) • d.N z from rfl, norm_smul, Real.norm_eq_abs,
      mul_right_comm d.C d.C L]
    have h : |d.ψ z * y w| ≤ d.C * L :=
      (d.leading_bound e ht hv hz).trans <| mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (norm_nonneg _)) hC
    exact mul_le_mul h e.normal (norm_nonneg _) ((abs_nonneg _).trans h)
  have hΓ : ‖d.Γ z w (d.N z)‖ ≤ d.C * L := by
    rw [show d.Γ z w (d.N z) = d.Γ z (d.N z) w from e.metric.christApply_symm _ _]
    exact (e.christ w).trans (mul_le_mul_of_nonneg_left hw hC)
  have heq : fderiv ℝ d.N z w = d.Hess z w - A + A - d.Γ z w (d.N z) := by
    rw [sub_add_cancel, Hess, add_sub_cancel_right]
  rw [heq, add_mul, add_mul]
  exact (norm_sub_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans (add_le_add herror hA)) hΓ

private def arc (q v : V 4) (s : ℝ) := q + (1 - s) ^ 2 • v

private theorem dArc (q v : V 4) (s : ℝ) :
    HasDerivAt (arc q v) ((-2 : ℝ) • ((1 - s) • v)) s := by
  have h := ((((hasDerivAt_id' s).const_sub 1).mul
    ((hasDerivAt_id' s).const_sub 1)).smul_const v).const_add q
  have hd : (-1 : ℝ) * (1 - s) + (1 - s) * -1 = -2 * (1 - s) := by ring
  unfold arc
  simpa only [Pi.mul_apply, hd, sq, mul_smul] using h

private theorem arc_mem {D : Set (V 4)} (conv : Convex ℝ D)
    {q x : V 4} (hq : q ∈ D) (hx : x ∈ D) :
    MapsTo (arc q (x - q)) (Icc 0 1) D := by
  intro s hs
  have ht : (1 - s) ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1)⟩
  have h := conv hq hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)
  convert h using 1
  rw [arc, smul_sub, sub_smul, one_smul]
  abel

private theorem arc_height {q : V 4} (hq : y q = 0) (v : V 4) (s : ℝ) :
    y (arc q v s) = (1 - s) ^ 2 * y v := by
  change y q + _ = _
  rw [hq, zero_add]
  rfl

/-- A bound for the modulus of the normal on a subchart where √y ≤ R. -/
def boundaryConstant (R : ℝ) := 2 * (d.C * R + d.C * d.C + d.C)

theorem normal_modulus {D : Set (V 4)} (conv : Convex ℝ D)
    (E : ∀ z ∈ D, 0 < y z → d.InteriorEstimates z)
    (cont : ContinuousOn d.N D) (hC : 0 ≤ d.C)
    {R : ℝ} (bound : ∀ z ∈ D, √(y z) ≤ R)
    {q x : V 4} (hq : q ∈ D) (hx : x ∈ D) (h0 : y q = 0) (hp : 0 < y x) :
    ‖d.N x - d.N q‖ ≤ d.boundaryConstant R * (‖x - q‖ + √(y x)) := by
  let v := x - q
  let z := arc q v
  let f' (s : ℝ) := (-2 : ℝ) • fderiv ℝ d.N (z s) ((1 - s) • v)
  have Y : y v = y x := by
    change y x - y q = y x
    rw [h0, sub_zero]
  have hv : 0 < y v := Y ▸ hp
  have maps : MapsTo z (Icc 0 1) D := arc_mem conv hq hx
  have c : ContinuousOn (d.N ∘ z) (Icc 0 1) :=
    cont.comp (fun s _ => (dArc q v s).continuousAt.continuousWithinAt) maps
  have height (s : ℝ) : y (z s) = (1 - s) ^ 2 * y v := arc_height h0 v s
  have interior (s) (hs : s ∈ Ico (0 : ℝ) 1) : d.InteriorEstimates (z s) := by
    apply E _ (maps ⟨hs.1, hs.2.le⟩)
    rw [height]
    exact mul_pos (sq_pos_of_pos (sub_pos.mpr hs.2)) hv
  have diff (s) (hs : s ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (d.N ∘ z) (f' s) (Ici s) s := by
    have h := (interior s hs).diff.hasFDerivAt.comp_hasDerivAt s (dArc q v s)
    rw [map_smul] at h
    exact h.hasDerivWithinAt
  have estimate (s) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖f' s‖ ≤ d.boundaryConstant R * (‖v‖ + √(y v)) := by
    have h := d.derivative_bound (interior s hs) hC (sub_pos.mpr hs.2)
      (sub_le_self _ hs.1) hv (height s) (bound _ (maps ⟨hs.1, hs.2.le⟩))
    rw [show f' s = _ from rfl, norm_smul, norm_neg, Real.norm_of_nonneg two_pos.le,
      boundaryConstant, mul_assoc]
    exact mul_le_mul_of_nonneg_left h two_pos.le
  have last := norm_image_sub_le_of_norm_deriv_right_le_segment c diff estimate 1
    ⟨zero_le_one, le_rfl⟩
  have left : z 0 = x := by simp [z, arc, v]
  have right : z 1 = q := by simp [z, arc]
  rw [Function.comp_apply, Function.comp_apply, right, left, Y,
    sub_zero, mul_one, norm_sub_rev] at last
  exact last

private def dy : V 4 := fun i => y (Pi.single i 1)

private theorem normal_eq {x} (h : (d.h x).det ≠ 0)
    (dual : ∀ v, bil (d.h x) v (d.N x) = y v) :
    d.N x = (d.h x)⁻¹ *ᵥ dy := by
  have e : d.h x *ᵥ d.N x = dy := funext fun i =>
    (bil_single_left _ _ _).symm.trans (dual _)
  rw [← e, inv_mulVec_mulVec₀ h]

theorem normal_continuous {D : Set (V 4)}
    (cont : ContinuousOn d.h D) (det : ∀ z ∈ D, (d.h z).det ≠ 0)
    (dual : ∀ z ∈ D, ∀ v, bil (d.h z) v (d.N z) = y v) :
    ContinuousOn d.N D :=
  ((cont.matrix_inv det).matrix_mulVec (continuousOn_const (c := dy))).congr
    (fun z hz => d.normal_eq (det z hz) (dual z hz))

/-- Change only the bound. -/
def withConstant (K : ℝ) : PatchData S := { d with C := K }

private theorem directional_mono {K} (hC : 0 < d.C) (hK : d.C ≤ K)
    {x v} (a : d.Directional x v) : (d.withConstant K).Directional x v := by
  have hT : 0 ≤ u v - y v :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans a.temporal) hC
  have hD := mul_le_mul_of_nonneg_right hK
    (sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg a.sign (Real.sqrt_nonneg (y x))).trans
      (norm_nonneg v)))
  exact ⟨a.sign, a.temporal.trans (mul_le_mul_of_nonneg_right hK hT),
    a.conn.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)),
    a.hess.trans (mul_le_mul_of_nonneg_right hD (neg_nonneg.mpr a.sign))⟩

theorem optical_mono {K} (hC : 0 < d.C) (hK : d.C ≤ K)
    {x} (a : d.Optical x) : (d.withConstant K).Optical x := by
  have c (v : V 4) := mul_le_mul_of_nonneg_right hK (norm_nonneg v)
  have γ := div_le_div_of_nonneg_right hK (Real.sqrt_nonneg (y x))
  exact ⟨a.pos, a.conformal, a.metric, a.diff, a.dual, a.null,
    fun v w => (a.bounded v w).trans (mul_le_mul_of_nonneg_right (c v) (norm_nonneg w)),
    a.bounded_N.trans hK,
    fun h => d.directional_mono hC hK (a.directional h),
    fun v w => (a.christ v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right γ (norm_nonneg v)) (norm_nonneg w)),
    fun v => (a.christ_N v).trans (c v), a.leading.trans γ,
    fun v => (a.mixed v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)) (norm_nonneg v))⟩

/-- Construct the patch used by II.A from a continued convex subchart.
The optical identities with the physical metric are only required on the
physical chart. The interior differential estimates continue across the cut.
All patch data are preserved except for the enlarged constant. -/
theorem exists_patch
    (chart : IsChart S.M 2 d.e) (source : d.e.source ⊆ S.U)
    (dom : IsOpen d.dom) (large : 1 ≤ d.C)
    (optical : ∀ x ∈ d.e.target, d.Optical x)
    (boundary : ∀ τ ∈ d.dom, y (d.q τ) = 0)
    (velocity : ∀ τ ∈ d.dom, HasDerivAt d.q (S.c⁻¹ • d.N (d.q τ)) τ)
    {D : Set (V 4)} (compact : IsCompact D) (conv : Convex ℝ D)
    (phys_in : d.e.target ⊆ D) (gen_in : MapsTo d.q d.dom D)
    (cont : ContinuousOn d.h D) (det : ∀ z ∈ D, (d.h z).det ≠ 0)
    (dual : ∀ z ∈ D, ∀ v, bil (d.h z) v (d.N z) = y v)
    (est : ∀ z ∈ D, 0 < y z → d.InteriorEstimates z) :
    ∃ K ≥ d.C, ∃ P : Patch S, P.toPatchData = d.withConstant K := by
  have c : Continuous (fun z : V 4 => √(y z)) := (continuous_apply _).sqrt
  obtain ⟨R, hR⟩ := bddAbove_def.mp (compact.bddAbove_image c.continuousOn)
  let K := max d.C (d.boundaryConstant R)
  have hK : d.C ≤ K := le_max_left _ _
  have hC := zero_lt_one.trans_le large
  refine ⟨K, hK, ⟨d.withConstant K, chart, source, dom, large.trans hK, ?_, ?_⟩, rfl⟩
  · exact fun hx => d.optical_mono hC hK (optical _ hx)
  · intro τ hτ
    refine ⟨boundary τ hτ, velocity τ hτ, ?_⟩
    intro x hx
    exact (d.normal_modulus conv est (d.normal_continuous cont det dual)
      hC.le (fun _ hz => hR _ (mem_image_of_mem _ hz))
      (gen_in hτ) (phys_in hx) (boundary τ hτ) (optical x hx).pos).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))

/-- The estimates in the continued collar, in conformal coordinates.
Since y is a coordinate, its covariant Hessian on (v,w) is
`-y (Γ v w)`. The last field is the bound on that covariant tensor. -/
structure TensorBounds (x : V 4) : Prop where
  metric : Coord.IsMetricAt 1 d.h x
  grad : ∀ᶠ z in 𝓝 x, ∀ v, bil (d.h z) v (d.N z) = y v
  christ (v) : ‖d.Γ x (d.N x) v‖ ≤ d.C * ‖v‖
  leading : |d.ψ x| ≤ d.C / √(y x)
  remainder (v w) : |-y (d.Γ x v w) - d.ψ x * y v * y w| ≤
    d.C * √(y x) * ‖v‖ * ‖w‖

namespace TensorBounds
open scoped SmoothBranching.RealArith

variable {d} {x : V 4}

theorem differentiable (a : d.TensorBounds x) : DifferentiableAt ℝ d.N x := by
  have h := a.metric.contDiffAt.differentiableAt (by decide)
  apply ((h.matrix_inv a.metric.det_ne).matrix_mulVec
    (differentiableAt_const dy)).congr_of_eventuallyEq
  filter_upwards [a.grad, h.continuousAt.matrix_det.eventually_ne a.metric.det_ne] with z g ne
  exact d.normal_eq ne g

theorem lower (a : d.TensorBounds x) (v w : V 4) :
    bil (d.h x) w (d.Hess x v) = -y (d.Γ x v w) := by
  have e : (fun z => bil (d.h z) w (d.N z)) =ᶠ[𝓝 x] fun _ => y w :=
    a.grad.mono fun _ g => g w
  have eq := fderiv_bil (a.metric.contDiffAt.differentiableAt (by decide))
    (differentiableAt_const w) a.differentiable v
  rw [e.fderiv_eq, fderiv_const_apply, zero_apply, a.metric.bil_fderiv,
    fderiv_const_apply, zero_apply, bil_zero_left, a.grad.self_of_nhds] at eq
  rw [Hess, bil_add_right]
  rarith [eq]

theorem raised (a : d.TensorBounds x) (hC : 0 ≤ d.C) (v : V 4) :
    ‖d.Hess x v - (d.ψ x * y v) • d.N x‖ ≤
      ((4 : ℕ) * ‖(d.h x)⁻¹‖ * d.C) * √(y x) * ‖v‖ := by
  let r := d.Hess x v - (d.ψ x * y v) • d.N x
  have h : ‖d.h x *ᵥ r‖ ≤ d.C * √(y x) * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← bil_single_left, show r = _ from rfl,
      bil_sub_right, bil_smul_right, a.lower, a.grad.self_of_nhds]
    simpa only [Pi.norm_single, norm_one, mul_one] using a.remainder v (Pi.single i 1)
  calc
    _ = ‖(d.h x)⁻¹ *ᵥ d.h x *ᵥ r‖ := by rw [inv_mulVec_mulVec₀ a.metric.det_ne]
    _ ≤ (4 : ℕ) * ‖(d.h x)⁻¹‖ * (d.C * √(y x) * ‖v‖) :=
      (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_left h (by positivity))
    _ = _ := by simp only [mul_assoc]

end TensorBounds

/-- Identities and estimates imposed only on the physical chart. -/
structure PhysicalBounds (x : V 4) : Prop where
  pos : 0 < y x
  conformal : d.h x = S.Ω x ^ 2 • d.phys.mat x
  null : y (d.N x) = 0
  directional {v} : d.phys.causal x v → d.Directional x v
  christ (v w) : ‖d.Γ x v w‖ ≤ d.C / √(y x) * ‖v‖ * ‖w‖

/-- Main result. A compact convex subchart with the metric, connection and
covariant Hessian bounds gives a II.A patch on the very same chart. The
returned patch retains h, N, ψ, the boundary generator and its domain.
In particular, its boundary modulus is a conclusion. -/
theorem patch_of_tensor_bounds
    (chart : IsChart S.M 2 d.e) (source : d.e.source ⊆ S.U)
    (dom : IsOpen d.dom) (large : 1 ≤ d.C)
    (physical : ∀ x ∈ d.e.target, d.PhysicalBounds x)
    (boundary : ∀ τ ∈ d.dom, y (d.q τ) = 0)
    (velocity : ∀ τ ∈ d.dom, HasDerivAt d.q (S.c⁻¹ • d.N (d.q τ)) τ)
    {D : Set (V 4)} (compact : IsCompact D) (conv : Convex ℝ D)
    (phys_in : d.e.target ⊆ D) (gen_in : MapsTo d.q d.dom D)
    (cont : ContinuousOn d.h D) (det : ∀ z ∈ D, (d.h z).det ≠ 0)
    (dual : ∀ z ∈ D, ∀ v, bil (d.h z) v (d.N z) = y v)
    (est : ∀ z ∈ D, 0 < y z → d.TensorBounds z) :
    ∃ K ≥ d.C, ∃ P : Patch S, P.toPatchData = d.withConstant K := by
  let n : ℝ := (4 : ℕ)
  let f := fun z => max ‖d.N z‖ (max (n ^ 2 * ‖d.h z‖) (n * ‖(d.h z)⁻¹‖ * d.C))
  have c : ContinuousOn f D :=
    (d.normal_continuous cont det dual).norm.sup <|
      (continuousOn_const.mul cont.norm).sup
        ((continuousOn_const.mul (cont.matrix_inv det).norm).mul continuousOn_const)
  obtain ⟨B, hB⟩ := bddAbove_def.mp (compact.bddAbove_image c)
  let K := max d.C B
  have hK : d.C ≤ K := le_max_left _ _
  have bounds (z) (hz : z ∈ D) :
      ‖d.N z‖ ≤ K ∧ n ^ 2 * ‖d.h z‖ ≤ K ∧ n * ‖(d.h z)⁻¹‖ * d.C ≤ K := by
    have h : f z ≤ K := (hB _ (mem_image_of_mem _ hz)).trans (le_max_right _ _)
    simpa only [f, max_le_iff] using h
  let D' := d.withConstant K
  have hC := zero_lt_one.trans_le large
  have inner (z) (hz : z ∈ D) (hp : 0 < y z) : D'.InteriorEstimates z := by
    have a := est z hz hp
    refine ⟨a.metric, a.differentiable, (bounds z hz).1,
      fun v => (a.christ v).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)),
      a.leading.trans (div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _)), ?_⟩
    intro v
    exact (a.raised hC.le v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bounds z hz).2.2 (Real.sqrt_nonneg _)) (norm_nonneg _)
  have optical (z) (hz : z ∈ d.e.target) : D'.Optical z := by
    have a := physical z hz
    have hz' := phys_in hz
    have e := inner z hz' a.pos
    refine ⟨a.pos, a.conformal, e.metric, e.diff, dual z hz', a.null, ?_, e.normal,
      fun hv => d.directional_mono hC hK (a.directional hv), ?_, e.christ,
      e.leading, e.mixed⟩
    · intro v w
      exact (abs_bil_le ..).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (bounds z hz').2.1 (norm_nonneg _)) (norm_nonneg _)
    · intro v w
      exact (a.christ v w).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _))
          (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨L, hL, P, hP⟩ := D'.exists_patch chart source dom (large.trans hK)
    optical boundary velocity compact conv phys_in gen_in cont det dual inner
  exact ⟨L, hK.trans hL, P, hP⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.PatchData
