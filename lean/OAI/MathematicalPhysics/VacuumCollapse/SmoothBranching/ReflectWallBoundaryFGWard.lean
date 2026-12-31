module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Ward identities: conformal covariance

A trace-free divergence-free symmetric stress tensor stays so
in any conformal frame. In particular the identities used by
`Record` hold in its conformally flat charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace Coord
open scoped TensorRing.Gen

variable {g h T : V 3 → Mat 3 3} {u : V 3 → ℝ} {x : V 3}

private lemma inv_conformal {G H : Mat 3 3} {a : ℝ} (he : G = a ^ 2 • H)
    (hd : G.det ≠ 0) :
    H⁻¹ = a ^ 2 • G⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, ← mul_smul_comm, ← he, G.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd)]

lemma trace_conformal {G H : Mat 3 3} {a : ℝ} (he : G = a ^ 2 • H)
    (hd : G.det ≠ 0) (T : Mat 3 3) :
    (H⁻¹ * (a • T)).trace = a ^ 3 * (G⁻¹ * T).trace := by
  rw [inv_conformal he hd, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ,
    Matrix.trace_smul, smul_eq_mul]

lemma IsMetricAt.div_conformal [ConformalAPI]
    (hg : IsMetricAt 1 g x) (hh : IsMetricAt 1 h x)
    (hu : ContDiffAt ℝ 1 u x) (hne : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y)
    (hT : ContDiffAt ℝ 1 T x) (hs : (T x).IsSymm) (k) :
    div h (u • T) x k =
      u x ^ 2 * (u x * div g T x k + pd k u x * ((g x)⁻¹ * T x).trace) := by
  have inv (i j) : ∑ a, (g x)⁻¹ i a * g x a j = if i = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      Matrix.ext_iff.mpr ((g x).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hg.det_ne)) i j
  have rule (i j k) :
      u x * christ h x i j k = u x * christ g x i j k -
      (pd j u x * (if i = k then 1 else 0) + pd k u x * (if i = j then 1 else 0) -
       g x j k * (∑ a, (g x)⁻¹ i a * pd a u x)) := by
    change _ = _ - (_ - _ * gradUp g u x i)
    rw [← hg.conformal_christ hh hu hne he]
    ring
  simp only [div, nabla,
    pd_smul (hu.differentiableAt one_ne_zero) (hT.differentiableAt one_ne_zero),
    inv_conformal he.self_of_nhds hg.det_ne, show (u • T) x = u x • T x from rfl,
    Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  tensor_ring! [hg.isSymm.apply, hg.isSymm.inv.apply, hs.apply, inv, rule]
end Coord

namespace Mfd
open SmoothBranching.Extensions

variable {M N : Mfd 3} {g h T : M → Mat 3 3} {u : M → ℝ} {r : ℕ∞ω} {x : M}

/-- Pointwise Ward identity. -/
structure WardAt (M : Mfd 3) (r : ℕ∞ω) (g T : M → Mat 3 3) (x : M) : Prop where
  tensorAt : M.TensorAt r T x
  symm : (T x).IsSymm
  trace : ((g x)⁻¹ * T x).trace = 0
  div : M.div g T x = 0

private lemma inChart_scaled (e) :
    M.inChart (u • T) e = (u ∘ e.symm) • M.inChart T e :=
  funext fun _ => smul_pull _ _ _

lemma WardAt.conformal [ConformalAPI] (hT : M.WardAt r g T x)
    (hr : 1 ≤ r) (hg : M.IsMetricAt 1 g x) (hh : M.IsMetricAt 1 h x)
    (hu : CdAt M line r u x) (hne : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y) :
    M.WardAt r h (u • T) x where
  tensorAt p hp := by
    rw [inChart_scaled]
    exact (hu.linear_target p hp).smul (hT.tensorAt p hp)
  symm := hT.symm.smul (u x)
  trace := by
    change ((h x)⁻¹ * (u x • T x)).trace = _
    rw [Coord.trace_conformal he.self_of_nhds hg.det_ne, hT.trace, mul_zero]
  div := by
    have hy := M.mem x
    have ht : Tendsto (M.chart x).symm (𝓝 (M.chart x x)) (𝓝 x) := by
      simpa [(M.chart x).left_inv hy] using
        ((M.chart x).continuousAt_symm ((M.chart x).map_source hy)).tendsto
    ext k
    rw [Mfd.div, inChart_scaled, hg.coord.div_conformal hh.coord ((hu.linear_target x hy).of_le hr)
      _ _ ((hT.tensorAt x hy).of_le hr) _]
    · rw [← Mfd.div, hT.div, inChart_center, inChart_center, hT.trace]
      simp
    · rw [Function.comp_apply, (M.chart x).left_inv hy]
      exact hne
    · filter_upwards [ht.eventually he] with y he
      simp only [inChart, pullback, he, smul_pull, Function.comp_apply]
    · rw [inChart_center]
      exact hT.symm

lemma WardAt.pullback [CurvatureAPI] {f : N → M} {y}
    (hT : M.WardAt r g T (f y))
    (hr : 1 ≤ r) (hg : M.IsMetricAt 1 g (f y)) (hf : CdAt N M (r+1) f y)
    (hd : (jac N M f y).det ≠ 0) :
    N.WardAt r (N.pullback M f g) (N.pullback M f T) y where
  tensorAt := hT.tensorAt.pullback hf
  symm := hT.symm.pull _
  trace := by
    unfold Mfd.pullback
    rw [show pull (T (f y)) (jac N M f y) = _ᵀ * T _ * _ from rfl, ← mul_assoc,
      Matrix.trace_mul_cycle, ← mul_assoc, push_inv_pull _ hd, hT.trace]
  div := by
    have hf2 : CdAt N M 2 f y := hf.of_le (by
      simpa [← one_add_one_eq_two] using add_le_add_left hr 1)
    rw [hg.div_pullback hf2 hd (hT.tensorAt.of_le hr), hT.div, Matrix.mulVec_zero]

end Mfd

namespace ADS

variable {D : Set cyl} {τ : cyl → Mat 3 3} {r : ℕ∞ω}

lemma IsStress.wardAt {q} (h : IsStress r D τ) (hq : q ∈ D) :
    cyl.WardAt r cylMetric τ q :=
  ⟨h.tensorAt q hq, h.symm q hq, h.trace q hq, h.div q hq⟩

lemma IsStress.pull_conformal [CurvatureAPI] [ConformalAPI]
    (h : IsStress r D τ) (hr : 1 ≤ r)
    {N : Mfd 3} {g : N → Mat 3 3} {f : N → cyl} {a : N → ℝ} {x : N}
    (hg : N.IsMetricAt 1 g x) (hf : CdAt N cyl (r + 1) f x)
    (ha : CdAt N line r a x) (hne : a x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, N.pullback cyl f cylMetric y = a y ^ 2 • g y)
    (hx : f x ∈ D) :
    N.WardAt r g (a • N.pullback cyl f τ) x := by
  have hd : (jac N cyl f x).det ≠ 0 := by
    have hu : (N.pullback cyl f cylMetric x).det ≠ 0 := by
      rw [he.self_of_nhds, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hne)) hg.det_ne
    exact (pull_det_ne_iff.mp hu).2
  have hm := isMetricAt_cylMetric 1 (f x)
  exact ((h.wardAt hx).pullback hr hm hf hd).conformal hr
    (hm.pullback (hf.of_le (add_le_add_left hr 1)) hd) hg ha hne he

namespace Record

lemma Screen.Valid.ward [CurvatureAPI] [ConformalAPI]
    {S : Screen} (hs : S.Valid) (lo : 1 ≤ r) (hi : r ≤ ∞) (h : IsStress r D τ) :
    WardFlat r (S.D ∩ S.e ⁻¹' D) (S.read τ) := by
  have hw (x) (hx : x ∈ S.D ∩ S.e ⁻¹' D) :
      (flat 3).WardAt r (fun _ => eta 3) (S.read τ) x := by
    have ho := hs.isOpen.mem_nhds hx.1
    have hη := lorentz_eta 3
    exact h.pull_conformal lo
      (Mfd.isMetricAt_flat_iff.mpr ⟨contDiffAt_const, Eventually.of_forall fun _ =>
        hη.isSymm, hη.det_ne⟩)
      ((hs.cd.cdAt ho).of_le (by simpa using add_le_add_left hi 1))
      ((cdAt_iff_contDiffAt (flat 3) line).mpr ((hs.cd_factor.contDiffAt ho).of_le hi))
      (hs.positive x hx.1).ne'
      (by filter_upwards [ho] with y hy; exact hs.conformal y hy) hx.2
  constructor
  · exact hs.cd.continuousOn.isOpen_inter_preimage hs.isOpen h.isOpen
  · exact fun x hx => (Mfd.tensorAt_flat_iff.mp (hw x hx).tensorAt).contDiffWithinAt
  · exact fun x hx => (hw x hx).symm
  · intro x hx
    have ht := (hw x hx).trace
    rw [inv_eta] at ht
    simpa only [Matrix.trace, Matrix.diag_apply, eta, sign, Matrix.diagonal_apply_eq,
      Matrix.diagonal_mul] using ht
  · intro x hx j
    have hd := congrFun (hw x hx).div j
    simp only [Mfd.div_flat, Coord.div, Coord.nabla, Coord.christ_const, inv_eta] at hd
    simpa [sign, eta, Matrix.diagonal_apply] using hd

theorem mkWardAPI [CurvatureAPI] [ConformalAPI] : WardAPI where
  read lo hi h hs := hs.ward lo hi h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.mkWardAPI

end Record
end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
