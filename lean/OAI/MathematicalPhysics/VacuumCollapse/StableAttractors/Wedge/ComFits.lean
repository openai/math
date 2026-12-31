module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# The comoving chart as a symbol substitution

On bounded comoving spatial sets, `com` and `uncom` respect the following costs:

* aligned coordinates: reciprocal dilation factors at current time;
* comoving coordinates: unit cost throughout.

These apply with any gauge and hyper center and time of reference.
Here `com` goes *to* aligned space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section

open Cyl Gauge

variable (o : ℋ (X 3)) (b : Rates) (c : ℋ ℝ)
variable {G : Gauge} {x : ℋ (X 4)}

theorem com_fits (hx : ∀ i : Fin 3, G.Dom (x i.succ) 1) :
    G.Fits ⊤ (com o b c) x 1 (X.cons 1 (fun i => depth b c (x 0) ^ (-wt b i))) := /-impl-/ by
  refine Fits.of_inv fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [X.cons_zero, inv_one]
    exact Drift.coord_self 0 (by simp [Dom.refl])
  | succ i =>
    have g := (sym_com b c o i (hx i)).drift.add (Drift.const (o i))
    simp only [sub_add_cancel] at g
    simp only [X.cons_succ, Real.rpow_neg (depth_pos _ _ _).le, inv_inv]
    exact g.cost fun _ => Dom.const _

theorem uncom_drift (hx : ∀ i : Fin 3, G.Dom (uncom o b c x i.succ) 1) :
    G.Drift ⊤ (uncom o b c) x (X.cons 1 (fun i => depth b c (x 0) ^ (-wt b i))) 1 := /-impl-/ by
  refine Drift.pi fun i => ?_
  induction i using Fin.cases with
  | zero => exact Drift.coord_self 0 (by simp [Dom.refl])
  | succ i =>
    refine (sym_uncom b c o i (hx i)).drift.cost (fun j => ?_)
    induction j using Fin.cases with
    | zero => exact Dom.refl
    | succ j =>
      by_cases e : j = i
      · simp [e, Dom.refl]
      · simp [e, Dom.zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
