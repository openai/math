module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Limit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# An upper stroke

We use a height field on the sphere (here, a function of
vertical coordinate). The wall-way contribution to that height
is a radial reading of the wall aperture edge, clamped before the
turning point becomes singular. In particular we can work with
Lipschitz height fields and their evaluations even in a zoom where
the geometric constants are no longer infinitesimal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

private theorem sub_min (c x y : ℝ) : |min c x - min c y| ≤ |x-y| :=
  (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

theorem roof_lips {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ x y, |roof p x - roof p y| ≤ C * |x-y| := by
  by_cases h : 0.39 ≤ 1 - p^3
  swap
  · have e (x) : min (1-p^3) (max 0.39 x) = 1-p^3 :=
      min_eq_left ((le_of_not_ge h).trans (le_max_left _ _))
    exact ⟨0, by simp [roof, e]⟩
  let a := low p .minus
  let c := Real.cos a
  let T (x : ℝ) := min (1-p^3) (max 0.39 (x/c))
  let g (z : ℝ) := radial p .minus a (Real.arccos z)
  let J := Set.Icc (0.39 : ℝ) (1-p^3)
  have ag : ContDiffOn ℝ 1 Real.arccos J := by
    intro z hz
    have l : -1 < z := (by norm_num : (-1 : ℝ) < 0.39).trans_le hz.1
    have r : z < 1 := hz.2.trans_lt (sub_lt_self _ (pow_pos hp _))
    exact (Real.contDiffAt_arccos l.ne' r.ne).contDiffWithinAt
  have dg : ContDiffOn ℝ 1 g J :=
    (contDiffOn_const.add (contDiffOn_const.mul ag.cosh)).add (contDiffOn_const.mul ag.sinh)
  obtain ⟨C,ch⟩ := dg.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  refine ⟨C * |c|⁻¹, fun x y => ?_⟩
  have t (x) : T x ∈ J := ⟨le_min h (le_max_left ..), min_le_left ..⟩
  have e := ch.dist_le_mul _ (t x) _ (t y)
  rw [Real.dist_eq, Real.dist_eq] at e
  rw [mul_assoc]
  refine e.trans (mul_le_mul_of_nonneg_left ?_ C.2)
  refine (sub_min ..).trans ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
  rw [← sub_div, abs_div, sub_self, abs_zero, mul_comm, ← div_eq_mul_inv]
  exact max_le (by positivity) le_rfl

/-- Capped contribution. -/
def rooflet (p v : ℝ) := min 0.24 (roof p v)

theorem rooflet_lips {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ x y, |rooflet p x - rooflet p y| ≤ C * |x-y| :=
  (roof_lips hp).imp (fun _ h x y => (sub_min ..).trans (h x y))

variable [Zoom]

@[no_expose] def roofK (p : ℝ) (v : K) := K.of (rooflet p (rep v))

private theorem liftLips {f : ℝ → ℝ} {C : ℝ}
    (lip : ∀ x y, |f x - f y| ≤ C * |x-y|) :
    Models (fun v : K => K.of (f (rep v))) f := by
  intro v _ x hx
  have moderate (x : Hy ℝ) (h : Reads v x) : Moderate (f x) := by
    have hm := ((Reads.real C).mul (h.sub Reads.zero).abs).moderate
    have b : Moderate (f x - f 0) :=
      hm.of_bound (.of_abs_le (.of_forall ((lip ..).trans (le_abs_self _))))
    simpa only [sub_add_cancel] using b.add (.const (f 0))
  have a := (moderate _ (.rep v)).reads
  obtain ⟨b,hb⟩ := (moderate _ hx).exists_value
  have e := (a.sub hb).abs.le
    ((Reads.real C).mul ((Reads.rep v).sub hx).abs) (.of_forall (lip ..))
  rw [sub_self, abs_zero, mul_zero] at e
  have d := sub_eq_zero.mp (abs_nonpos_iff.mp e)
  rwa [← d] at hb

theorem roofK_models {p : ℝ} (hp : 0 < p) : Models (roofK p) (rooflet p) := by
  obtain ⟨_,h⟩ := rooflet_lips hp
  exact liftLips h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
