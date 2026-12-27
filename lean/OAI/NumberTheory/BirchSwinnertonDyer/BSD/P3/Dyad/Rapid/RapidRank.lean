module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.RapidDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank

/-!
# Rapid criterion by rank
-/

public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

theorem Rapid.of_approx {I : Type*} {X Y : I → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i}
    (hf : Tight f)
    (p : Growth) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ i t, 1 ≤ t → ∃ g : X i ⟶ Y i,
      Ban.rk g ≤ ENNReal.ofReal (p t) ∧ ocost (f i - g) (-t) ≤ c) : Rapid f := by
  refine ⟨hf,p,c,hc,?_⟩
  intro i t ht
  obtain ⟨g,hg,h⟩ := h i t ht
  refine ⟨_,(Ban.factorRange g).real,(Ban.range g).ι.real,hg, ?_⟩
  rw [← Ban.comp_real, Ban.factorRange_ι, ← Ban.sub_real, Ban.ocost_real]
  exact h

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
