module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Cabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarWork

/-!
# Scalar embedding

Criteria for embedding scalar signals with `tag` and decoding the output
using one functional (`joinCoeff`, applied on conjugated-channel products)
per emitter event. See Co, Ve.

Note the exact contraction identity. Although the tag at the receiving
cycle is defined using that cycle's plate, to carry out this contraction
we are at a single emitting cycle. The cost of changing plates when
comparing transmissions is accounted separately, in the tuning proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Cal Code EAlg Feas

def tagVec [Pilot] : Hy (ℤ → Terminal → Ten ℂ) :=
  fun i t k => tag i t (k,0)

class PilotOK [Built] [Device] [Schedule] [Pilot] : Prop where
  std_boost : Std YY boost
  pos_boost : Ev (0 < boost)
  tag_supp : Ev (∀ i t c, tag i t c ≠ 0 → c.2 = 0)
  join_supp : Ev (∀ i g a, joinCoeff i g a ≠ 0 → ∀ r, (a r).2 = 0)
  tag_bound [Scale] {i : Hy ℤ} : AliveCycle i →
    ∀ {t : Hy Terminal}, Ev (t ∈ layout.terms) → ∀ c : Hy Chan, ‖tag i t c‖ ≲[Budget.level YY] 1
  join_bound [Scale] {g : Hy Gate} {i : Hy ℤ} {y : Hy ℕ} : Emit g i y →
    ∀ a : Hy Input, ‖joinCoeff i g a‖ ≲[Budget.level YY] 1
  contract [Scale] {g : Hy Gate} {i : Hy ℤ} {y : Hy ℕ} : Emit g i y →
    Ev (∑ a ∈ inputs, joinCoeff i g a * quad (fun r => tag i ⟨g, r⟩ (a r)) = 1)

class PilotExec [Built] [Device] [Pilot] : Prop where
  comp_tag [Session] {p : Precision} {W : Work} : p.Enabled →
    ∀ {i : Var ℤ}, PlateHere W (cal.label i) →
    ∀ {t : Hy Terminal}, Ev (t ∈ layout.terms) →
      Here W (∃ y, t.gate.bank = Calendar.bank y ∧ cal.active y i) →
      ∀ c : Hy Chan, Comp (plan p) W (tag i t c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
