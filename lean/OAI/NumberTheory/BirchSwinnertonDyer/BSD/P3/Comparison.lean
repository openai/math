module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.RapidDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Impl.Pad


@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol BSD.Bound
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

open Dyad

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Rapid.ocost_poly
    {ι : Type*} {X Y : ι → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i} (hf : Rapid f) :
    ∃ p : Growth, ∀ i t, 0 ≤ t → ocost (f i) (-t) ≤ ENNReal.ofReal (p t) := by
  exact Impl.ocost_poly hf

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Fast.nuclear {f : X ⟶ Y} (hf : Fast f) : Nuclear f := by
  obtain ⟨p,h⟩ := Rapid.ocost_poly hf
  exact ⟨p, h ()⟩

theorem L_eq_D {f : X ⟶ X} [IsIso f] (hf : Fast (f - 𝟙 X)) :
    (L f : EReal) = D f := by
  exact Impl.L_eq_D hf

theorem L_eq_D_real {f : X ⟶ X} [IsIso f] (hf : Fast (f - 𝟙 X)) :
    L f = (D f).toReal := by
  rw [← L_eq_D hf, EReal.toReal_coe]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
