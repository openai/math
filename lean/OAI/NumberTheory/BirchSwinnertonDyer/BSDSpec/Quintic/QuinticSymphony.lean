module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.P8Symphony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Case
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Scenes
import OAI.NumberTheory.BirchSwinnertonDyer.OpeningResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Examples
import OAI.NumberTheory.BirchSwinnertonDyer.Quintic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.BSDP8LawQuintic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Ranks

/-!
# Joint theorem: all scenes, one set of witnesses
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

open Abelian P8
open BSD.P8.Quintic.Opening BSD.P6.Three89

lemma eligible : eleven ∈ Norm.eligible Law.five 5 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [count_eleven]
  decide

public theorem actual_performance : Performance actual := by
  have l : Law.Quintic actual.F actual.P actual.y :=
    Law.quintic PF_seal rankF1 mwF1 shaF1
  have e : Packet.Examples actual.F := BSD.P8.Packet.examples_three89
  exact ⟨actual_exhibit,actual_obstruction,l,e,normResult,
    scenes l hubOk (Completions.nonempty _) eligible actual_obstruction e normResult⟩

public theorem symphony : Symphony :=
  ⟨_,actual_performance⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
