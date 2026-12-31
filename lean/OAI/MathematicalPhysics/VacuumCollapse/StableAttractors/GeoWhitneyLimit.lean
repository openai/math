module

-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Whitney
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyRound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import Mathlib.Analysis.Convex.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Compactness up to the boundary

Extraction along `Cur` on a fixed closed convex set. We do not require
the set to have interior, so all the derivatives are important.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
open Whitney Gauge -- internal

set_option autoImplicit false

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

/-- Local units-scale symbol bounds through `k+1` on a convex closed
set give up-to-boundary regularity of a limit through order `k`, with
convergence of jets at convergent points. -/
theorem jet_limit {k : ℕ} {s : Set E} (hc : IsClosed s) (hv : Convex ℝ s)
    (f : ℋ (E → F))
    (hf : ∀ x : ℋ E, Ev (x ∈ s) → ordinary.Dom x 1 →
      ordinary.Sym (k+1) f x (fun _ => 1) 1) :
    ∃ g : E → F, COn k g s ∧
      ∀ x : ℋ E, Ev (x ∈ s) → ∀ y, Cv x y → CvJet k f x g y := /-impl-/ by
  let := Fintype.ofFinite ι
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  -- Uniform regularity on a unit ball.
  let u (p : E) := s ∩ Metric.ball p 1
  have sy (p : E) (x : ℋ E) (hx : Ev (x ∈ u p)) :
      ordinary.Sym (k+1) f x (fun _ => 1) 1 := by
    apply hf x (hx.mono fun h => h.1)
    obtain ⟨_, _, h⟩ := exists_cv_mem (isCompact_closedBall p 1)
      (hx.mono fun hx => Metric.ball_subset_closedBall hx.2)
    exact h.dom
  have bd (j : ℕ) (hj : j ≤ k+1) (p : E) (x : ℋ E) (hx : Ev (x ∈ u p)) :
      ordinary.Dom (tape j f x) 1 :=
    Dom.pi fun w => (sy p x hx).bound_one w.val (by exact_mod_cast w.property.trans hj)
  have hu (p : E) : ∃ D : ℝ, Ev (Whitney.Uniform (u p) (tape k f) D) := by
    have hreg : Ev (COn (k+1) f (u p)) := by
      unfold COn
      exact Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => by
        simpa using (sy p x hx).uc (k+1) (by simp)
    obtain ⟨C, hC, hb⟩ := Dom.uniform_ordinary_one (x := tape (k+1) f)
      (p := fun x => x ∈ u p) (bd _ le_rfl p)
    refine ⟨fee E (k+1) 1 * C, ?_⟩
    evt [hreg, hb]
    apply uniform_jets zero_le_one hC.le hreg
    · exact fun x hx w hw =>
        (norm_le_pi_norm (tape (k+1) f x) ⟨w, hw⟩).trans (hb x hx)
    have hv' := hv.inter (convex_ball p 1)
    exact fun x hx y hy => subset_closure (seg_arc (hv'.segment_subset hx hy))
  -- Take pointwise limits; inherit the pairwise bounds and extend.
  have aux (x : E) (hx : x ∈ s) : ∃ j, Cv (tape k f x) j :=
    (bd _ (Nat.le_succ _) x x (Ev.all ⟨hx, Metric.mem_ball_self zero_lt_one⟩)).exists_cv
  choose! J hJ using aux
  have hn : Nice s J := by
    apply nice_of_local
    intro p _
    obtain ⟨D, hD⟩ := hu p
    refine ⟨1, zero_lt_one, D, Ev.const_iff.mp (hD.mono fun h => h.nonneg), ?_⟩
    intro x hx y hy
    exact PairBound.limit (l := (curU : Filter Cur)) (X := fun _ => x) (Y := fun _ => y)
      (I := fun i => tape k (@f i) x) (J := fun i => tape k (@f i) y)
      (hD.mono fun h => h.pair x hx y hy)
      tendsto_const_nhds tendsto_const_nhds (hJ x hx.1) (hJ y hy.1)
  obtain ⟨_, _, hext⟩ := extension E F k
  obtain ⟨g, hg, he, _⟩ := hext s J hc hn
  have hga (x : E) : CAt k g x := hg.contDiffAt
  refine ⟨g, fun x _ => hga x, ?_⟩
  -- Varying evaluation point.
  intro x hx p hp
  have hps := hp.mem_closed hc hx
  have hf' : Cv (tape k f x) (J p) := by
    obtain ⟨D, hD⟩ := hu p
    have hz : Cv (D * dist p x) 0 := by
      simpa only [dist_self, mul_zero] using ((tendsto_const_nhds (x := p)).dist hp).const_mul D
    apply Tendsto.congr_dist (hJ p hps)
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz
    filter_upwards [hx, hD, hp.ev (Metric.ball_mem_nhds p zero_lt_one)] with i hx hD hxp
    exact (hD.pair p ⟨hps, Metric.mem_ball_self zero_lt_one⟩ _ ⟨hx, hxp⟩).lip
  rw [← he hps] at hf'
  refine ⟨(hf x hx hp.dom).uc.lower le_self_add, hga _, fun w hw => ?_⟩
  exact tendsto_pi_nhds.mp hf' ⟨w, by exact_mod_cast hw⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
