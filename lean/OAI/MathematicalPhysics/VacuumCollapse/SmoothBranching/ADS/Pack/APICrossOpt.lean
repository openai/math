module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs

/-!
# Through field with optics retained

Take the optical expectation in the installed states in chart `(q',v)`,
testing on the broad plane at `q`. After making it a function on the
direction sphere and normalizing, this is the leading through field for
interaction with this entire cell. In particular it retains even the
reflected interference terms. It corresponds to taking the equation with the first argument broad (and using `F/2` for
the symbol in our convention).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

def crossOpt [Zoom] (q q' v : K) (y y' : Rad) (n : KS2) : KC :=
  v • optic (inst q' v y) (inst q' v y')
    (twBroad q ((2:K) • momUnit n))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
