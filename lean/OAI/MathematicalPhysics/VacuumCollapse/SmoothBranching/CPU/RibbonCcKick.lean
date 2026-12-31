module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Defs

/-!
# Polarization flags at gates

Flag-side interface for the clean gate calculation (Cc4, Ci4, Co).
Here we ask how the result of the actual local symbol
calculation (`Quad.kick`) looks on transverse traceless
data.

At any emitting gate we will have this rule:

* Take any four good (Lorenz) inputs. Then we get a good output.
* If moreover these inputs have chosen helicity (TT pair
  with second component zero), we can evaluate the chosen
  helicity component of the output exactly: it is given
  by `Spec.quad` on the same components of the inputs, up
  to a nonzero scalar. No claim on the opposite component.

Here this is stated for any station from a tiny request.
The separate write-gate rule, to be used on the actual calendar
with data from the low problem, is in `Ribbon.Axis`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Feas Param Stab Hb Code EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Bench] [Flags]

/-- The two negative phases use conjugate amplitudes. -/
def signSlots (v : Fin 4 → Ten ℂ) (i : Fin 4) : Ten ℂ :=
  if i.val < 2 then v i else star (v i)

def inFlag [UIdx] (s : Station) (g : Gate) (i : Fin 4) : PolFlag :=
  Flags.flag s (.arm (.into ⟨g, i⟩))

def outFlag [UIdx] (s : Station) (g : Gate) : PolFlag :=
  Flags.flag s (.arm (.away g))

local notation "ly" => Budget.level YY

structure PolFlag.Sound (f : Hy PolFlag) : Prop where
  ok : Ev f.Ok
  good : ‖f.good‖ ≲[ly] 1
  see : ‖f.see‖ ≲[ly] 1
  put : ‖f.put‖ ≲[ly] 1

structure PolFlag.Close [Scale] (f f' : Hy PolFlag) (cost : Hy ℝ) : Prop where
  good : ‖f.good - f'.good‖ ≲[sub] hh ^ cost
  see : ‖f.see - f'.see‖ ≲[sub] hh ^ cost
  put : ‖f.put - f'.put‖ ≲[sub] hh ^ cost

structure PolFlag.Feasible [Session] (p : Precision) (W : Work) (f : Var PolFlag) :
    Prop where
  good : Comp (plan p) W f.good
  see : Comp (plan p) W f.see
  put : Comp (plan p) W f.put

variable [Stock] [Cal.Device] [Cal.Program] [Built]

class FlagsOK : Prop where
  sound {q : Hy Req} : IsTiny q →
    ∀ {x : Hy Cord}, Ev (x ∈ circuit.cords) →
      PolFlag.Sound (Flags.flag (factory q) x)
  twist [Scale] {t u : Hy Trial} : Trial.Live t → Trial.Live u →
    Ev (t.Twist u (hh ^ (0.98 : ℝ))) →
      ∀ {x : Hy Cord}, Ev (x ∈ circuit.cords) →
      PolFlag.Close (Flags.flag (factory t.req) x) (Flags.flag (factory u.req) x) 0.8
  comp [Session] {p : Precision} {W : Work} {t : Var Trial} :
    Trial.Feasible p W t → ∀ {x : Hy Cord}, Ev (x ∈ circuit.cords) →
    PolFlag.Feasible p W (Flags.flag (factory t.req) x)

class KickOK [Scope] [Colors] : Prop where
  den {q : Hy Req} : IsTiny q →
    ∀ {g : Hy Gate}, Ev (g ∈ circuit.gates) →
    ∀ {S : Hy (Finset (Fin 4))}, Ev (2 ≤ S.card ∧ S.card ≤ 3) →
      Quad.den (factory q) g 0 S ≐[ly] 1
  logic {q : Hy Req} : IsTiny q →
    ∀ {g : Hy Gate}, Ev (g ∈ circuit.emitters) →
    ∃ c : Hy ℂ, ‖c‖ ≐[ly] 1 ∧
      Ev (∀ v : Fin 4 → Ten ℂ,
        let s := factory q
        (∀ i, (inFlag s g i).good *ᵥ v i = v i) →
        let f := outFlag s g
        let y := Quad.kick s g (signSlots v)
        f.good *ᵥ y = y ∧ ∀ z, (∀ i, (inFlag s g i).see *ᵥ v i = ![z i, 0]) →
          (f.see *ᵥ y) 0 = c * Spec.quad z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
