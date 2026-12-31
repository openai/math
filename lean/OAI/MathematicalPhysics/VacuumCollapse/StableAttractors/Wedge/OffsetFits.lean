module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Comoving charts across offsets

* Change of offset costs nothing (direction of increasing depth).
* At bounded depth and bounded **aligned** spatial position relative to
  the focus, the forward comoving-to-aligned map preserves flat costs;
  the inverse can shrink spatial costs in proportion to depth.

For finer prices at bounded **comoving** position, see `ComFits`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section
open scoped Dominance

open Gauge Cyl Set
variable {G : Gauge} {o : ℋ (X 3)} {b : Rates} {u v R : ℋ ℝ}
  {x : ℋ (X 4)} {c : ℋ (X 4)}

/-- Moving offsets from `u` to `v` preserves any costs if depth is increasing
(up to gauge), which can be checked at any time. -/
theorem uncom_com_fits {k : ℕ∞} {t : ℋ ℝ} (hw : ∀ i, wt b i ∈ Icc (0 : ℝ) 1)
    (hd : G.Dom (depth b u t) (depth b v t)) :
    G.Fits k (uncom o b v ∘ com o b u) x c c := /-impl-/ by
  refine Fits.of_scaled ?_ (Fin.cases (Fits.id.scaled 0) (fun i => ?_))
  · exact (UCAt.of_ev (Ev.all ((uncom_reg _ _ _ _).comp _ (com_reg _ _ _ _)))).lower le_top
  · have h : G.Dom (depth b u v ^ wt b i) 1 := by
      have he : Ev (depth b u v * depth b v t = depth b u t) := .all (depth_mul ..)
      have pos (w z : ℋ ℝ) : Ev (0 < depth b w z) := .all (depth_pos ..)
      dominance only [he, hd, pos u v, pos v t, (hw i).1]
    change G.Drift _ (fun y => c i.succ * uncom o b v (com o b u y) i.succ) _ _ _
    simp only [uncom_change, X.cons, Fin.cons_succ, dil_apply]
    have g : G.Drift k (fun y => c i.succ * y i.succ) x c 1 := Fits.id.scaled i.succ
    refine ((g.map (h.clm (ContinuousLinearMap.mul ℝ ℝ))).mono (by dominance only)).congr ?_
    exact .all (Filter.Eventually.of_forall fun _ => mul_left_comm ..)

-- begin internal

private theorem power (a : ℝ) :
    G.Sym ⊤ (fun y => depth b u (y 0) ^ a) x (fun _ => 1) (depth b u (x 0) ^ a) :=
  (sym_depth_first ..).cost fun _ => Dom.const _

private theorem back (i : Fin 3) (hx : G.Dom (x i.succ - o i) 1) :
    G.Sym ⊤ (fun y => uncom o b u y i.succ) x (fun _ => 1)
      (depth b u (x 0) ^ (-wt b i)) := by
  have h : G.Sym ⊤ (fun y => y i.succ - o i) x (fun _ => 1) 1 :=
    Drift.sym ((Drift.coord_self i.succ (by dominance only)).sub (.const _)) hx
  simpa only [uncom, X.cons, Fin.cons_succ, dil_apply, Real.inv_rpow (depth_pos ..).le,
    Real.rpow_neg (depth_pos ..).le, mul_one] using! (power (b := b) (u := u) (-wt b i)).mul h

-- end internal

variable (hw : ∀ i, wt b i ∈ Icc (0 : ℝ) 1)
  (hx : ∀ i : Fin 3, G.Dom (x i.succ - o i) 1)
  (hd : G.Dom (depth b u (x 0)) 1) (hr : G.Dom (1 : ℋ ℝ) R)
include hw hx hd hr

/-- Comoving to aligned, at flat cost. -/
theorem com_fits_flat :
    G.Fits ⊤ (com o b u) (uncom o b u x) (fun _ => R) (fun _ => R) := /-impl-/ by
  refine Fits.of_inv (Fin.cases (Drift.coord_self 0 (by dominance only [hr])) (fun i => ?_))
  have pos : Ev (0 < depth b u (x 0)) := .all (depth_pos ..)
  have k : G.Sym ⊤ (fun y => y i.succ) (uncom o b u x) (fun _ => 1)
      (depth b u (x 0) ^ (-wt b i)) :=
    Drift.sym (Drift.coord_self i.succ (by dominance only [hd, (hw i).1, pos]))
      (back i (hx i)).val
  have g := (power (b := b) (u := u) (x := uncom o b u x) (wt b i)).mul k
  change G.Drift ⊤ (fun y => com o b u y i.succ) _ _ _
  simp only [com, X.cons, Fin.cons_succ, Pi.add_apply, dil_apply]
  exact ((Drift.const _).add (g.drift.mono (by
    simp only [time_uncom]; dominance only [pos]))).raise_unit hr

/-- Aligned to comoving; can land at spatial cost flat times depth. -/
theorem uncom_fits_flat (ht : G.Dom (c 0) R)
    (hs : ∀ i : Fin 3, G.Dom (c i.succ) (R * depth b u (x 0))) :
    G.Fits ⊤ (uncom o b u) x (fun _ => R) c := /-impl-/ by
  refine Fits.of_coord (Fin.cases ?_ (fun i => ?_))
  · exact ⟨R⁻¹, Drift.coord_self 0 (by dominance only [hr]), by dominance +defeq only [ht, hr]⟩
  · have pos : Ev (0 < depth b u (x 0)) := .all (depth_pos ..)
    refine ⟨(R * depth b u (x 0))⁻¹, (back i (hx i)).drift.reprice (fun _ => hr) (fun _ => ?_), ?_⟩
    · dominance only [hd, (hw i).2, pos, hr]
    · dominance +defeq only [hs i]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
