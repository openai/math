module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalRows

/-!
# Angular regularity of leading operators
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

/-- Sufficient conditions guaranteeing preservation of web regularity
by leading rate operators. `p` is the angular resolution; `q` and `r`
those of sources and targets in oscillator coordinates.

Besides width compatibility for mapping into the target band, we
require relative changes in both widths (at angular resolution)
to fit the phase-space scale at source resolution. -/
def Weaves [Zoom] (L : Rate) : Prop :=
  ∀ {a b : Bowl} {p q r} {w v u},
    a.Serving → b.Serving → 0 ≤ q → 0 ≤ r →
    (∀ ψ x, Price (q-r) (a.width ψ / b.width x)) →
    Ribbon p a.width → Ribbon p b.width →
    (∀ ψ x, High p (x-ψ) → High (2*q) (a.width x / a.width ψ - 1)) →
    (∀ ψ x, High p (x-ψ) → High (2*q) (b.width x / b.width ψ - 1)) →
    Web p q q w → Web p q q v → Web p r r u →
    Web p r r (fun ψ => L a b w v ψ (u ψ))

class LeadingWeb : Prop where
  weaves_netRate [Zoom] (ℓ) : Weaves (netRate ℓ)
  weaves_flatRate [Zoom] (ℓ) : Weaves (flatRate ℓ)
  weaves_dNetRate [Zoom] : Weaves dNetRate

export LeadingWeb (weaves_netRate weaves_flatRate weaves_dNetRate)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
