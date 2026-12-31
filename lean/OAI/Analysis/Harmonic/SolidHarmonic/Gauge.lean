module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.NI

/-! # Infinitesimal frame action (Paper IV)

An infinitesimal similarity with spatial velocity `ℓ x + ω × x + T`
acts on velocity jets by the Lie bracket. On regular jets this preserves
the degree bound; on exterior jets, translation raises the degree index by one.
We define both bilinear generators and descend them at sharp cost 1;
`HarmGauge` gives the action laws.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

public noncomputable section

namespace SolidHarmonic

open Set AsymptoticField
open scoped Matrix Matrix.Norms.Elementwise FastNormed FastVector FastRealJet FastCol

namespace VJet

/-- Dilation, angular velocity, translation. -/
abbrev Frame3 := ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)

abbrev CFrame3 [Scale] := 𝓡 × AsymptoticVector3 × AsymptoticVector3

end VJet

namespace FastVJet

/-! Specialization cache: frame spaces. -/

@[expose] section

fast_space ℝ VJet.Frame3

variable [Scale]
fast_space 𝓡 VJet.CFrame3

end

end FastVJet

open scoped FastVJet

namespace VJet

variable {d e : ℕ}

/-- Lie-bracket action on velocities, encoded on jets. -/
@[expose] def Generates (s : Set R3) (u : VJet d → R3 → R3) (v : VJet e → R3 → R3)
    (B : Frame3 →L[ℝ] VJet d →L[ℝ] VJet e) : Prop :=
  ∀ (l : ℝ) (w T : R3) j x, x ∈ s →
    v (B (l, w.ofLp, T.ofLp) j) x =
      l • u j x + cross w (u j x) - fderiv ℝ (u j) x (l • x + cross w x + T)

/-- Frame action on regular jets. -/
@[expose] def gen : Frame3 →L[ℝ] VJet d →L[ℝ] VJet d :=
  Classical.epsilon (Generates univ eval eval)

/-- Frame action on exterior jets. -/
@[expose] def genOut : Frame3 →L[ℝ] VJet d →L[ℝ] VJet (d + 1) :=
  Classical.epsilon (Generates {0}ᶜ VJet.outer VJet.outer)

variable [Scale]

/-- Sharp frame action on regular jets. -/
def cgen : CFrame3 →L[𝓡] Col (VJet d) →L[𝓡] Col (VJet d) :=
  cBi _ _ _ fun _ => gen

/-- Sharp frame action on exterior jets. -/
def cgenOut : CFrame3 →L[𝓡] Col (VJet d) →L[𝓡] Col (VJet (d + 1)) :=
  cBi _ _ _ fun _ => genOut

theorem cgen_desc (d : ℕ) : BiDesc (cgen (d := d)) (fun _ p j => gen p j) :=
  cBi_const _ _ _ _

theorem cgenOut_desc (d : ℕ) : BiDesc (cgenOut (d := d)) (fun _ p j => genOut p j) :=
  cBi_const _ _ _ _

theorem norm_cgen (d : ℕ) : ‖cgen (d := d)‖ ≤ 1 := (cgen_desc d).norm

theorem norm_cgenOut (d : ℕ) : ‖cgenOut (d := d)‖ ≤ 1 := (cgenOut_desc d).norm

theorem ni_cgen (d : ℕ) : NearlyInternal (fun z : CFrame3 × Col (VJet d) => cgen z.1 z.2) :=
  (cgen_desc d).ni

theorem represents_cgen (d : ℕ) {p' p j' j} (hp : Represents p' p) (hj : Represents j' j) :
    Represents (fun i => gen (p' i) (j' i)) (cgen (d := d) p j) :=
  (cgen_desc d).rep hp hj

end VJet

open VJet

/-- Action laws for the infinitesimal generators. -/
class HarmGauge : Prop where
  generates_gen (d : ℕ) (l : ℝ) (w T : R3) (j : VJet d) (x) :
    (gen (l, w.ofLp, T.ofLp) j).eval x =
      l • j.eval x + cross w (j.eval x) - fderiv ℝ j.eval x (l • x + cross w x + T)
  ceval_cgen [Scale] {d : ℕ} (l w T) (j : Col (VJet d)) (x) :
    ceval (cgen (l, w, T) j) x =
      l • ceval j x + crossProduct w (ceval j x) -
        jacobianWithin univ (ceval j) x *ᵥ (l • x + crossProduct w x + T)
  couter_cgenOut [Scale] {d : ℕ} (l w T) (j : Col (VJet d)) {x} (hx : x ≠ 0) :
    couter (cgenOut (l, w, T) j) x =
      l • couter j x + crossProduct w (couter j x) -
        jacobianWithin univ (couter j) x *ᵥ (l • x + crossProduct w x + T)
  cscale_cgen [Scale] {d : ℕ} (r l w T) (j : Col (VJet d)) :
    cscale r (cgen (l, w, r • T) j) = cgen (l, w, T) (cscale r j)

namespace VJet
export HarmGauge (ceval_cgen couter_cgenOut cscale_cgen)
end VJet

end SolidHarmonic

end

end OAI.Analysis.Harmonic
