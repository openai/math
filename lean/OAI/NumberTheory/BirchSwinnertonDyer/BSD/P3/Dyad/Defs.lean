module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan
public import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Lane

/-!
# Determinant and torsion

`L` applies in particular to isomorphisms with Trim deviation from identity.
`τ` applies in particular to acyclic two-periodic paired Banach complexes with
Trim deviations from the reference. Both functions are total and
return zero outside these domains.

We always measure on real restrictions, at the unchanged loss.
-/

public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Dyad
open Vol Paired

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

noncomputable def realTorsion [P.Saturated] (X : Pair (Ban ℝ P) (ZMod 2)) : ℝ := by
  exact Internal.tors X

noncomputable def realDet [P.Saturated] {X : Ban ℝ P} (f : X ⟶ X) : ℝ := by
  exact Internal.det f

variable [P.Saturated]

/-- Relative dyadic torsion. -/
@[expose] def τ (X : Pair (Ban 𝕜 P) (ZMod 2)) : ℝ :=
  realTorsion (X.map (Ban.forgetReal 𝕜 P))

/-- Dyadic log determinant. -/
@[expose] def L {X : Ban 𝕜 P} (f : X ⟶ X) : ℝ := realDet f.real

@[simp] theorem τ_real (X : Pair (Ban 𝕜 P) (ZMod 2)) :
    τ (X.map (Ban.forgetReal 𝕜 P)) = τ X := rfl

@[simp] theorem L_real {X : Ban 𝕜 P} (f : X ⟶ X) : L f.real = L f := rfl

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
