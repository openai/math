module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WaveQSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
import Mathlib.Analysis.Calculus.ContDiff.RCLike -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Uniqueness for quasilinear waves

Given two fields with the same PDE source, their difference satisfies a
`Quiet` local wave inequality with principal part taken from the *first*
field. This puts comparison in range of both window uniqueness
(`quasi_agree`) and other uniqueness mechanisms based on `Quiet`.

To compare u (first) to v:
* Write both accelerations using v's Hessian but their respective
  first jets (`accWith`). The terms in which the Hessian is varied
  go into the principal part.
* This is locally Lipschitz as a function of point, Hessian and
  first jet; apply near contact of the first jets. Away from contact
  the local inequality is trivial.
* So no smoothness of the equation near v's jet needed! And equality
  of sources on a dense set already suffices (`contact`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]
variable {s : Set (X 4)} {Q : QEq ι} {u v : X 4 → ι → ℝ}

lemma jet_pd_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : X 4 → E} {x} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    jet (u - v) (pd 0 (u - v)) x = jet u (pd 0 u) x - jet v (pd 0 v) x := /-impl-/ by
  funext k
  cases k with
  | none => rfl
  | some i =>
    rw [Pi.sub_apply, jet_pd, jet_pd, jet_pd]
    exact pd_sub i (hu.diff (by decide)) (hv.diff (by decide))

-- begin internal

private lemma contact {A E : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (X 4)} {x : X 4} (hx : x ∈ s) (hs : s ⊆ closure D)
    {R : X 4 → E} {z w : X 4 → A} {F : A → E} (hf : CAt 1 F (z x))
    (hR : ∀ y ∈ s, ContinuousAt R y)
    (hz : ∀ y ∈ s, ContinuousAt z y) (hw : ∀ y ∈ s, ContinuousAt w y)
    (hr : ∀ y ∈ D, R y = F (z y) - F (w y)) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[s] x, ‖R y‖ ≤ C * dist (z y) (w y) := by
  by_cases e : z x = w x
  · obtain ⟨C, B, hB, lip⟩ := hf.exists_lipschitzOnWith
    have ev : ∀ᶠ y in 𝓝 x, y ∈ D → ‖R y‖ ≤ C * dist (z y) (w y) := by
      filter_upwards [(hz x hx).eventually hB, (hw x hx).eventually (e ▸ hB)]
        with y hy hy' hm
      rw [hr y hm, ← dist_eq_norm]
      exact lip.dist_le_mul _ hy _ hy'
    refine ⟨C, eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [ev.eventually_nhds] with y hey hy
    exact le_of_tendsto_of_tendsto_of_frequently (hR y hy).norm
      (tendsto_const_nhds.mul ((hz y hy).dist (hw y hy)))
      ((mem_closure_iff_frequently.mp (hs hy)).mp hey)
  · obtain ⟨C, hC⟩ := exists_gt (‖R x‖ / dist (z x) (w x))
    refine ⟨C, eventually_nhdsWithin_of_eventually_nhds ?_⟩
    exact ((hR x hx).norm.eventually_lt
      (continuousAt_const.mul ((hz x hx).dist (hw x hx)))
      ((div_lt_iff₀ (dist_pos.mpr e)).mp hC)).mono fun _ hy => hy.le

private abbrev Params (ι : Type) :=
  (X 4 × (Fin 4 → Fin 4 → ι → ℝ)) × (Option (Fin 4) → ι → ℝ)

private def accWith (Q : QEq ι) (z : Params ι) : ι → ℝ :=
  let p := Q.wp (z.1.1, z.2 none)
  ((∑ i, ∑ j, p.c i j • z.1.2 i.succ j.succ) +
    ∑ i, (2 * p.d i) • z.1.2 i.succ 0) + Q.low (z.1.1, z.2)

private lemma accWith_reg {z : Params ι}
    (hw : CAt 1 Q.wp (z.1.1, z.2 none))
    (hl : CAt 1 Q.low (z.1.1, z.2)) : CAt 1 (accWith Q) z := by
  have hp : CAt 1 (fun w => Q.wp (w.1.1, w.2 none)) z :=
    hw.comp z (by fun_prop)
  unfold accWith
  refine ContDiffAt.add ?_ (hl.comp z (by fun_prop))
  unfold WP.c WP.d
  fun_prop

private def pairWith (v u : X 4 → ι → ℝ) (x : X 4) : Params ι :=
  ((x, fun i j => pds [i, j] v x), jet u (pd 0 u) x)

private lemma accWith_pair (Q : QEq ι) (x : X 4) :
    accWith Q (pairWith v u x) = (Q.wp (x, u x)).acc v x + Q.low (x, jet u (pd 0 u) x) := rfl

private lemma pairWith_cont {x} (hv : CAt 2 v x) (hu : CAt 2 u x) :
    ContinuousAt (pairWith v u) x := by
  have h (i j) : CAt 0 (pds [i, j] v) x := hv.pds _ (by simp)
  exact (continuousAt_id.prodMk (continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => (h i j).continuousAt)).prodMk
    ((CAt.jet (n := 1) hu (hu.pd 0 (by decide))).continuousAt)

private lemma quiet_sub_dense {D : Set (X 4)} (hs : D ⊆ s) (hd : s ⊆ closure D)
    (hu : COn 2 u s) (hv : COn 2 v s)
    (hw : ∀ x ∈ s, CAt 1 Q.wp (x, u x))
    (hg : ∀ x ∈ s, (Q.wp (x, u x)).Good)
    (hl : ∀ x ∈ s, CAt 1 Q.low (x, jet u (pd 0 u) x))
    (hr : ∀ x ∈ D,
      pds [0, 0] u x - Q.acc u x = pds [0, 0] v x - Q.acc v x) :
    Quiet (fun x => Q.wp (x, u x)) (u - v) (pd 0 (u - v)) s := by
  have hp : COn 1 (fun x => Q.wp (x, u x)) s := fun x hx =>
    (hw x hx).comp x (contDiffAt_id.prodMk ((hu x hx).lower (by decide)))
  have hdif : COn 2 (u - v) s := fun x hx => (hu x hx).sub (hv x hx)
  let R := fun y => pds [0, 0] (u - v) y - (Q.wp (y, u y)).acc (u - v) y
  have cont (y) (hy : y ∈ s) : ContinuousAt R y :=
    (((hdif y hy).pds [0, 0] (l := 0) (by decide)).sub
      (((hp y hy).lower (by decide)).wpAcc (hdif y hy))).continuousAt
  have eq (y) (hy : y ∈ D) :
      R y = accWith Q (pairWith v u y) - accWith Q (pairWith v v y) := by
    have e (f) : Q.acc f y = (Q.wp (y, f y)).acc f y + Q.low (y, jet f (pd 0 f) y) := rfl
    have er := hr y hy
    rw [e, e] at er
    unfold R
    rw [accWith_pair, accWith_pair, WP.acc_sub _ (hu y (hs hy)) (hv y (hs hy)), Pi.sub_def u v,
      pds_sub [0, 0] (hu y (hs hy)) (hv y (hs hy))]
    rw [sub_eq_iff_eq_add.mp er]
    abel
  refine Quiet.of_wave ⟨hp, hg⟩ hdif (fun x hx => ?_)
  obtain ⟨C, hC⟩ := contact (z := pairWith v u) hx hd
    (accWith_reg (hw x hx) (hl x hx)) cont
    (fun y hy => pairWith_cont (hv y hy) (hu y hy))
    (fun y hy => pairWith_cont (hv y hy) (hv y hy)) eq
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC] with y hy hc
  rw [Prod.dist_eq] at hc
  simp only [pairWith, dist_self, max_eq_right dist_nonneg] at hc
  rw [jet_pd_sub (hu y hy) (hv y hy), ← dist_eq_norm]
  exact hc

-- end internal

/-- Equation for a difference is quiet.
Only need smoothness of the equation at the jet of `u`, not `v`: away from contact,
the quiet condition is automatic. -/
theorem quiet_sub
    (hu : COn 2 u s) (hv : COn 2 v s)
    (hw : ∀ x ∈ s, CAt 1 Q.wp (x, u x))
    (hg : ∀ x ∈ s, (Q.wp (x, u x)).Good)
    (hl : ∀ x ∈ s, CAt 1 Q.low (x, jet u (pd 0 u) x))
    (hr : ∀ x ∈ s,
      pds [0, 0] u x - Q.acc u x = pds [0, 0] v x - Q.acc v x) :
    Quiet (fun x => Q.wp (x, u x)) (u - v) (pd 0 (u - v)) s := /-impl-/
  quiet_sub_dense Subset.rfl subset_closure hu hv hw hg hl hr

/-- Uniqueness if the data agree, on relatively open moving domains with outflow geometry.
The equations are only required in the domain; smoothness needed up to its closure. -/
theorem quasi_agree {a b : ℝ} (hs : Window (uIcc a b) s)
    (hu : COn 2 u (closure s)) (hv : COn 2 v (closure s))
    (hw : ∀ x ∈ closure s, CAt 1 Q.wp (x, u x))
    (hg : ∀ x ∈ closure s, (Q.wp (x, u x)).Good)
    (hl : ∀ x ∈ closure s, CAt 1 Q.low (x, jet u (pd 0 u) x))
    (hr : ∀ x ∈ s,
      pds [0, 0] u x - Q.acc u x = pds [0, 0] v x - Q.acc v x)
    (hex : Escapes (fun x => (Q.wp (x, u x)).metric) (Real.sign (b-a)) s)
    (hz : ∀ x ∈ s, x 0 = a → u x = v x ∧ pd 0 u x = pd 0 v x) :
    EqOn (jet u (pd 0 u)) (jet v (pd 0 v)) (closure s) := /-impl-/ by
  have q := quiet_sub_dense subset_closure Subset.rfl hu hv hw hg hl hr
  have h0 (y) (hy : y ∈ s) (ht : y 0 = a) : (u - v) y = 0 ∧ pd 0 (u - v) y = 0 :=
    ⟨sub_eq_zero.mpr (hz y hy ht).1, (pd_sub 0 ((hu y (subset_closure hy)).diff (by decide))
      ((hv y (subset_closure hy)).diff (by decide))).trans (sub_eq_zero.mpr (hz y hy ht).2)⟩
  exact fun y hy => sub_eq_zero.mp
    ((jet_pd_sub (hu y hy) (hv y hy)).symm.trans (q.zero hs hex h0 hy))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
