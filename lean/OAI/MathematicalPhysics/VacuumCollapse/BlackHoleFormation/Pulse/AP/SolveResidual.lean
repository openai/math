module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolvePrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemRadialLemmas

/-! # Full equations imply reduced system -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] public section

/-- Radial connection and both sets of Bianchi equations. The
first slot is for axis transport, the sum gives the reduced system. -/
def splitRes (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) : State × State :=
  (.ofConn ((fderiv ℝ s p dw).conn - (s p).radial p.w (l p))
      fun j => if j.val < 4 then A e s p j else 0,
    .ofConn 0 fun j => if 0 < j.val then B e l s p (j - 1 : ℕ) else 0)

def reduceMap : State × State →L[ℝ] State :=
  .fst .. + .snd ..

variable {e : ℝ} {l : Pt → ℝ} {s : Pt → State} {p : Pt}

lemma apRes_reduceMap (hs : DifferentiableAt ℝ s p) :
    apRes e l s p = reduceMap (splitRes e l s p) := by
  apply State.ext
  · rw [apRes_conn]
    exact (add_zero _).symm
  · funext j
    rw [← State.ψ_fin]
    exact apRes_ψ hs j.isLt

lemma FullAt.split (h : FullAt e l s p) (hs : DifferentiableAt ℝ s p) :
    splitRes e l s p = 0 := by
  simp only [splitRes, h.radial hs, sub_self]
  refine Prod.ext (State.ext rfl (funext fun j => ?_)) (State.ext rfl (funext fun j => ?_))
  all_goals simp; intro hj
  · exact h.a _ hj
  · exact h.b _ (by omega)

lemma FullAt.reduced (h : FullAt e l s p) (hs : DifferentiableAt ℝ s p) :
    ReducedAt e l s p := by
  refine ⟨h.good, ?_⟩
  rw [apRes_reduceMap hs, h.split hs, map_zero]

lemma ReducedAt.curv_radial (h : ReducedAt e l s p) (hs : DifferentiableAt ℝ s p)
    (hl : DifferentiableAt ℝ l p) (hr : fderiv ℝ l p dw = 0) :
    ∀ i, F e l s p 3 i = 0 :=
  (F_radial_iff hs hl).mpr ⟨h.radial_eq, hr⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
