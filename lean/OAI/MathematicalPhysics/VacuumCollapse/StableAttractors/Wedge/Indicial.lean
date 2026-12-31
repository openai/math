module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Axial transport and indicial equation

At an aligned source point, evaluate the transport generator for the
aligned wave equation at axial covector `-dv` (spacetime). We get the
indicial matrix plus the half-density shift.

Ingredients for `gen_axis_of_pd`:

* The vertical column of the principal coefficients ell has zeros
  below the time row; the top entry a (`axialE`) is positive.
* By `col_pd` and velocity derivatives from `Contact`, vertical-vertical
  has derivative 2aκ in the vertical direction, zero in all others;
  also the (angle i, vertical) entry has derivative a times the i-th
  angular rate in that angular direction.
* Thus a direct substitution into `Wave.gen` (last `entries`).
  E.g. at the covector `-dv`, `speedDer` is aκ minus the time derivative
  of the top entry; this last term cancels against one from the divergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Extensions
open scoped Entries PD

open Cyl Wave Source _root_.Filter Topology

variable {ι : Type} {c : Config} {b : Rates}

theorem cross_eq (a : Coeff ι) : crossCoeff a = 2 * a.p.ell 0 1 := /-impl-/ by
  change -2 * _ = 2 * -(a.p.d 0); ring

-- begin internal

private theorem ell01 {m : Mat 4} (h : axialV m = 0) : (wpOf m).ell 0 1 = axialE m := by
  unfold axialE
  rw [show contact m 0 = 0 from congrFun h 0, sub_zero]

-- end internal

theorem cross_pos {g : X 3 → Mat 4} {L : Coeff ι}
    (hg : CAt 1 g focus) (ht : Temporal (g focus))
    (ha : skew c b g = 0) (hp : L.p = wpOf (g focus)) :
    0 < crossCoeff L := /-impl-/ by
  rw [cross_eq, hp, ell01 (axialV_zero hg ht ha)]
  exact mul_pos (by norm_num) (axialE_pos ht)

-- begin internal

private theorem ell_pd {e : X 4 → Mat 4} {v : X 4 → X 3} {a : X 4 → ℝ} {x : X 4}
    (er : CAt 1 e x) (vr : CAt 1 v x) (ar : CAt 1 a x) (vz : v x = 0)
    (k : Fin 4) (i : Fin 3)
    (h : (fun y => e y i.succ 1) =ᶠ[𝓝 x]
      fun y => v y 0 * e y 0 i.succ + a y * v y i) :
    pd k e x i.succ 1 = pd k v x 0 * e x 0 i.succ + a x * pd k v x i := by
  have eq := pd_congr k h
  pdiff at eq
  simpa [vz] using eq

/-- Derivative of the vertical column in terms of velocity derivatives. -/
private theorem col_pd {g : GField} {x : X 4} {L : LinearEq ι}
    (hg : TemporalAt 1 g x) (hp : L.prin =ᶠ[𝓝 x] wpOf ∘ g)
    (vz : axialV (g x) = 0) (k : Fin 4) (i : Fin 3) :
    ellDer L.prin k x i.succ 1 =
      pd k (axialV ∘ g) x 0 * (L.prin x).ell 0 i.succ + axialE (g x) * pd k (axialV ∘ g) x i := by
  have ht := hg.eventually_temporal.self_of_nhds
  have lp : CAt 1 L.prin x := ((ht.cAt_wpOf.lower le_top).chain hg.smooth).congr hp
  refine ell_pd (e := WP.ell ∘ L.prin) (a := axialE ∘ g) (((WP.cAt_ell _).lower le_top).chain lp)
    (axialV_comp_reg hg) (((axialE_reg ht).lower le_top).chain hg.smooth) vz k i ?_
  filter_upwards [hp, hg.eventually_temporal] with y eq hy
  dsimp only [Function.comp_apply] at eq ⊢
  rw [eq, hy.wpOf_good.ell_symm]
  exact ell_1succ hy i

-- end internal

variable [DecidableEq ι]
variable {L : LinearEq ι} {g : GField} {t : ℝ}
variable (hg : TemporalAt 1 g (X.cons t focus))
variable (hp : L.prin =ᶠ[𝓝 (X.cons t focus)] wpOf ∘ g)
include hg hp

/-- Generator identity. Slice alignment, plus the one needed fragment
of first-order persistence (`ht`). -/
theorem gen_axis_of_pd (hN : 1 ≤ c.N)
    (ha : skew c b (fun x => g (X.cons t x)) = 0)
    (ht : pd 0 (fun x => contact (g x) 0) (X.cons t focus) = 0) :
    Wave.gen L (X.cons t focus) (X.cons 0 (X.cons (-1) 0)) =
      Matrix.of (indicial b (L (X.cons t focus))) +
        ((b.κ + ∑ i, b.b i) / 2) • (1 : Matrix ι ι ℝ) := /-impl-/ by
  have gt := hg.eventually_temporal.self_of_nhds
  have vz := axialV_axis ha hg
  have col := col_pd hg hp vz
  have eq : (L (X.cons t focus)).p = wpOf (g (X.cons t focus)) := hp.self_of_nhds
  have he : (L.prin (X.cons t focus)).ell 0 1 = axialE (g (X.cons t focus)) :=
    (congrArg (fun q => q.ell 0 1) eq).trans (ell01 vz)
  have hz (i : Fin 3) : (L (X.cons t focus)).p.ell i.succ 1 = 0 := by
    rw [eq, gt.wpOf_good.ell_symm, ell_1succ gt, vz]
    simp
  change pd 0 (fun x => (axialV ∘ g) x 0) (X.cons t focus) = 0 at ht
  rw [pd_apply _ (axialV_comp_reg hg).diff1] at ht
  ext i j
  have diag : (if i = j then b.κ else 0) = (1 : Matrix ι ι ℝ) i j * b.κ := by
    simp [Matrix.one_apply]
  unfold Wave.gen
  simp only [Coeff.b, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply,
    indicial, Pi.add_apply, Pi.smul_apply, cross_eq, diag]
  entries +deep (defs := [speedDer]) (rw :=
    [he, hz, col, ht, pd_ang_axis ha hg hN, pd_v_axis ha hg]) [(axialE_pos gt).ne']

theorem gen_axis (hN : 1 ≤ c.N)
    (ha : ∀ᶠ r in 𝓝 t, skew c b (fun x => g (X.cons r x)) = 0) :
    Wave.gen L (X.cons t focus) (X.cons 0 (X.cons (-1) 0)) =
      Matrix.of (indicial b (L (X.cons t focus))) +
        ((b.κ + ∑ i, b.b i) / 2) • (1 : Matrix ι ι ℝ) := /-impl-/ by
  refine gen_axis_of_pd hg hp hN ha.self_of_nhds ?_
  have d := (axialV_comp_reg hg).diff1
  have eq : pd 0 (axialV ∘ g) (X.cons t focus) = 0 := by
    refine d.along_time.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq ?_)
    have lr := (X.hasDerivAt_time t focus).continuousAt
    filter_upwards [ha, lr.eventually (hg.eventually (by decide))] with r har hgr
    exact axialV_axis har hgr
  change pd 0 (fun x => (axialV ∘ g) x 0) _ = _
  rw [pd_apply _ d, eq, Pi.zero_apply]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
