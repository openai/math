module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveNormal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxProtection
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveAPUnique
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Operator
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSubsidiary

/-! # AP uniqueness and propagation on a box -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Uniqueness

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {B : Box} {e : ℝ} {l : Pt → ℝ} {s t u : Pt → State}

private lemma out {p} (hB : B.Tidy) (hp : p ∈ B.set) (ha : p ∉ B.axis) (hb : p ∉ B.base)
    (hl : 0 < l p)
    (top : p.w = B.top p.v → deriv B.top p.v ≤ (s p).speed p.w (l p)) :
    Protected B.set p (OutNormal e l s 1 p) :=
  hB.outflow hp ha hb (fun _ _ hv => hv.out_v hl) (fun eq _ ht => ht.out_graph hl (top eq))

public section
/-- Linear uniqueness for the principal part at any good state field.
Lower-order terms allowed. -/
lemma vanish_box (hB : B.Tidy) (hl : ∀ p ∈ B.set, ContDiffAt ℝ 1 l p)
    (hs : ∀ p ∈ B.set, ContDiffAt ℝ 1 s p)
    (hg : ∀ p ∈ B.set, (s p).Good p.w (l p))
    (hu : ∀ p ∈ B.set, ContDiffAt ℝ 1 u p)
    (bd : ∀ p ∈ B.set, ∃ C, ∀ᶠ q in 𝓝 p, q ∈ interior B.set →
      ‖Operator.apply (apMat e l s) u q‖ ≤ C * ‖u q‖)
    (top : ∀ p ∈ B.set, p.w = B.top p.v → deriv B.top p.v ≤ (s p).speed p.w (l p))
    (axis : ∀ p ∈ B.axis, u p = 0) (base : ∀ p ∈ B.base, u p = 0) :
    ∀ p ∈ B.set, u p = 0 := by
  have r : Operator.Regular B.set State.energy (apMat e l s) :=
    (ap_scene e hB.ringCompact hl hs hg).regular apLaw_sound
  refine Operator.vanish one_ne_zero hB.ringCompact r hu
    (fun p hp => (bd p hp).imp fun _ h => h.mono fun _ h m => ⟨_, rfl, h m⟩) (fun p hp => ?_)
  refine or_iff_not_imp_left.mpr fun ne => ?_
  have h := out (e := e) hB hp (mt (axis p) ne) (mt (base p) ne) (hg p hp).1 (top p hp)
  exact h.imp fun _ hd n => n.nonneg hd _

lemma unique_box (hB : B.Tidy) (hl : ∀ p ∈ B.set, ContDiffAt ℝ 1 l p)
    (hs : ∀ p ∈ B.set, ContDiffAt ℝ 1 s p)
    (ht : ∀ p ∈ B.set, ContDiffAt ℝ 1 t p)
    (rs : ∀ p ∈ B.set, ReducedAt e l s p)
    (rt : ∀ p ∈ B.set, ReducedAt e l t p)
    (top : ∀ p ∈ B.set, p.w = B.top p.v → deriv B.top p.v ≤ (s p).speed p.w (l p))
    (axis : EqOn s t B.axis) (base : EqOn s t B.base) :
    EqOn s t B.set := by
  refine unique hB.ringCompact one_ne_zero hl hs ht rs rt (fun p hp => ?_)
  refine or_iff_not_imp_left.mpr fun ne => ?_
  exact out hB hp (mt (@axis p) ne) (mt (@base p) ne) (rs p hp).good.1 (top p hp)

/-- Propagate full equations from the base and A = 0 from the axis.
Outflow top. Positive v length for corners on the axis. -/
lemma restore_box (hB : B.Tidy) (time : B.lo < B.hi)
    (hl : ∀ p ∈ B.set, ContDiffAt ℝ 2 l p)
    (hs : ∀ p ∈ B.set, ContDiffAt ℝ 2 s p)
    (inv : ∀ p ∈ B.set, InvAt l p)
    (eqv : ∀ p ∈ B.set, EquivAt s p)
    (rad : ∀ p ∈ B.set, fderiv ℝ l p dw = 0)
    (rs : ∀ p ∈ B.set, ReducedAt e l s p)
    (top : ∀ p ∈ B.set, p.w = B.top p.v → deriv B.top p.v ≤ (s p).speed p.w (l p))
    (axis : ∀ p ∈ B.axis, ∀ j, j < 4 → A e s p j = 0)
    (base : ∀ p ∈ B.base, FullAt e l s p) :
    ∀ p ∈ B.set, FullAt e l s p := by
  refine Subsidiary.restore hB.ringCompact one_ne_zero hl hs inv eqv rad rs (fun p hp => ?_)
  refine or_iff_not_imp_left.mpr fun err => ?_
  have hb := mt (base p) err
  have pos := (rs p hp).good.1
  exact hB.protectedAt hp time (Box.Tidy.depth_of_not_base hp hb)
    (fun ha _ h => .inr ⟨axis p ha, by rw [h.depth]; simp⟩)
    (fun e => (hb e).elim)
    (fun _ _ h => .inl (h.out_v pos))
    (fun e _ h => .inl (h.out_graph pos (top p hp e)))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Uniqueness
