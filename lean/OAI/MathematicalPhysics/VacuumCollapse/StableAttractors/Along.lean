module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-!
# Differentiation along maps in coordinates

For a map `F` into the ambient space, `Along.D` differentiates a vector field
along `F`, using the ambient connection of `g`. In particular we compute

* the commutator of `D` (ambient curvature tensor with two `dF` inputs),
* the tangent component of `D dF` (Christoffel symbols of induced metric),
* the Gauss formula for the curvature of the induced metric.

We do hypersurface and local diffeomorphism together by working at a point
with the splitting formula `Along.Split` for the inverse metric (`n = 0`
for the equal dimension case). Used in `Gauss` and `Naturality`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Along

set_option autoImplicit false
open scoped Accelerate

open Filter Topology

open scoped Est PD TensRing

variable {d e : ℕ}
variable (F : X d → X e) (g : X e → Mat e)
variable {x : X d} {V W : X d → X e}

/-- Pullback connection on vector fields along `F`. -/
@[expose] def D (i : Fin d) (V : X d → X e) (x : X d) : X e :=
  fun a => pd i V x a + (christ g (F x) a).bil (pd i F x) (V x)

/-- Inverse ambient metric via tangent and (timelike) normal. We include
`n = 0` (equal dimension) for deriving curvature naturality. -/
@[expose] def Split (x : X d) (n : X e) : Prop :=
  ∀ a b, (g (F x)).inv a b =
    (∑ i, ∑ j, pd i F x a * pd j F x b * (pullMetric F g x).inv i j) - n a * n b

variable {F g}

theorem symm (hF : CAt 2 F x) (hg : MetricAt 1 g (F x)) (i j : Fin d) :
    D F g i (pd j F) x = D F g j (pd i F) x := by
  funext a
  unfold D
  rw [pd_comm i j hF, (christ_symm hg a).bil]

theorem metric (hF : CAt 1 F x) (hg : MetricAt 1 g (F x))
    (hV : CAt 1 V x) (hW : CAt 1 W x) (i : Fin d) :
    pd i (fun y => (g (F y)).bil (V y) (W y)) x =
      (g (F x)).bil (D F g i V x) (W x) + (g (F x)).bil (V x) (D F g i W x) := by
  unfold D Mat.bil
  have := hg.reg
  pdiff
  simp only [Axes.coord_pi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring [pd_metric hg]

theorem reg (hF : CAt 2 F x) (hg : MetricAt 2 g (F x))
    (hV : CAt 2 V x) (i : Fin d) : CAt 1 (D F g i V) x := by
  unfold D
  have := hg.reg
  est
  exact hg.det

theorem curv (hF : CAt 2 F x) (hg : MetricAt 2 g (F x))
    (hV : CAt 2 V x) (i j : Fin d) (a : Fin e) :
    D F g i (D F g j V) x a - D F g j (D F g i V) x a =
      ∑ b, ∑ u, ∑ v, curvature (christ g) (F x) a b u v *
        V x b * pd i F x u * pd j F x v := by
  unfold D curvature Mat.bil
  have := christ_reg (k := 1) hg.reg hg.det
  pdiff
  simp only [Axes.coord_pi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  rw [pd_comm i j hF, pd_comm i j hV]
  tens_ring

/-- Integrate by parts (pointwise) on the two terms of the commutator. -/
theorem riem_slot (hF : CAt 2 F x) (hg : MetricAt 2 g (F x))
    (hV : CAt 2 V x) (hW : CAt 1 W x) (i j : Fin d) :
    (riem g (F x)).eval (W x) (V x) (pd i F x) (pd j F x) =
      pd i (fun y => (g (F y)).bil (W y) (D F g j V y)) x -
        pd j (fun y => (g (F y)).bil (W y) (D F g i V y)) x -
        (g (F x)).bil (D F g i W x) (D F g j V x) +
        (g (F x)).bil (D F g j W x) (D F g i V x) := by
  simp only [metric (hF.lower (by decide)) (hg.lower (by decide)) hW (reg hF hg hV _)]
  unfold riem Arr4.eval Mat.bil
  tens_ring [curv hF hg hV i j]

local notation "h" => pullMetric F g

/-! ## Tangential part of D dF (Koszul formula argument) -/

theorem tangent (hF : CAt 2 F x) (hg : MetricAt 1 g (F x)) (hd : (h x).det ≠ 0)
    (a i j : Fin d) :
    (g (F x)).bil (pd a F x) (D F g i (pd j F) x) = ∑ k, h x a k * christ h x k i j := by
  have H := hg.pull_of_det hF hd
  have E (i a b : Fin d) : pd i h x a b =
      (g (F x)).bil (pd b F x) (D F g i (pd a F) x) +
      (g (F x)).bil (pd a F x) (D F g i (pd b F) x) := by
    rw [← pd_mat_entry i (H.reg.diff le_rfl)]
    simp only [pullMetric_apply]
    rw [metric (hF.lower (by decide)) hg (hF.pd _ le_rfl) (hF.pd _ le_rfl),
      hg.isMetric.symm.bil]
  rw [christ_lower H, E, E, E, symm hF hg i a, symm hF hg j a, symm hF hg j i]
  ring

variable {n : X e}

/-! ## Splitting into tangential and normal -/

theorem second_eq (i j : Fin d) :
    second F g x n i j = -(g (F x)).bil n (D F g i (pd j F) x) := rfl

theorem split_D (hF : CAt 2 F x) (hg : MetricAt 1 g (F x)) (hd : (h x).det ≠ 0)
    (hs : Split F g x n) (i j : Fin d) (a : Fin e) :
    D F g i (pd j F) x a =
      (∑ k, pd k F x a * christ h x k i j) + n a * second F g x n i j := by
  have t := tangent hF hg hd
  rw [← Mat.inv_mv_mv hg.det (D F g i (pd j F) x), second_eq]
  unfold Mat.mv Mat.bil
  unfold Mat.bil at t
  tens_ring [hs, t, Mat.inv_mm_sum hd]

private theorem split_DD (hF : CAt 2 F x) (hg : MetricAt 1 g (F x)) (hd : (h x).det ≠ 0)
    (hs : Split F g x n) (a b i j : Fin d) :
    (g (F x)).bil (D F g i (pd a F) x) (D F g j (pd b F) x) =
      (∑ k, ∑ l, h x k l * christ h x l i a * christ h x k j b) -
      second F g x n i a * second F g x n j b := by
  have t := tangent hF hg hd
  rw [second_eq i a]
  unfold Mat.bil at t ⊢
  tens_ring [split_D hF hg hd hs j b, t, hg.isMetric.symm]

/-! ## Gauss equation -/

private theorem intrinsic {m : X d → Mat d} (hm : MetricAt 2 m x) (a b i j : Fin d) :
    pd i (fun y => ∑ k, m y a k * christ m y k j b) x -
      pd j (fun y => ∑ k, m y a k * christ m y k i b) x =
    riem m x a b i j + ∑ k, ∑ l, m x k l *
      (christ m x l i a * christ m x k j b - christ m x l j a * christ m x k i b) := by
  have mr := hm.reg
  have cr := christ_reg (k := 1) hm.reg hm.det
  unfold riem curvature
  pdiff
  tens_ring [pd_metric (hm.lower (by decide)), hm.isMetric.symm]

theorem gauss (hF : CAt 3 F x) (hg : MetricAt 2 g (F x)) (hd : (h x).det ≠ 0)
    (hs : Split F g x n) (a b i j : Fin d) :
    (riem g (F x)).pull (jac F x) a b i j =
      riem h x a b i j + second F g x n i a * second F g x n j b -
      second F g x n j a * second F g x n i b := by
  have hF' : CAt 2 F x := hF.lower (by decide)
  have hg' := hg.lower (l := 1) (by decide)
  have H := hg.pull_of_det hF hd
  have E (i : Fin d) :
      (fun y => (g (F y)).bil (pd a F y) (D F g i (pd b F) y))
      =ᶠ[𝓝 x] (fun y => ∑ k, h y a k * christ h y k i b) := by
    filter_upwards [hF'.ev (by decide), hF.continuousAt (hg'.ev (by decide)),
      H.ev_isMetric] with y hF hg hh
    exact tangent hF hg hh.det a i b
  change (riem g (F x)).eval (pd a F x) (pd b F x) (pd i F x) (pd j F x) = _
  rw [riem_slot hF' hg (hF.pd _ le_rfl) (hF'.pd _ le_rfl),
    pd_congr _ (E j), pd_congr _ (E i), intrinsic H,
    split_DD hF' hg' hd hs, split_DD hF' hg' hd hs]
  tens_ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Along
