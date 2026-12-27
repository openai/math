module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Continuity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Torsion

/-!
# Prefixed unipotence

Fast wrapper around the Trim version in Torsion.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

theorem L_zero_of_approxNilpot
    {X : Ban 𝕜 P} (A : X ⟶ X) (hiso : IsIso (𝟙 X + A)) (hA : Fast A)
    (p : ℕ → (X ⟶ X)) (hp : Tight p)
    (htri : ∀ n, p n ≫ A ≫ p n = A ≫ p n)
    (hnil : ∀ n, IsNilpotent (show End X from A ≫ p n))
    (h : Tendsto (fun n => A ≫ p n) atTop (𝓝 A)) :
    L (𝟙 X + A) = 0 := by
  exact L_zero_of_approxNilpot_trim A hiso hA.tame p hp htri hnil h

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
