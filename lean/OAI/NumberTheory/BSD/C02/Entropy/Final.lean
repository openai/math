module
public import OAI.NumberTheory.BSD.C02.Entropy.AtlasAPI
public import OAI.NumberTheory.BSD.C02.Entropy.ActiveAPI
public import OAI.NumberTheory.BSD.C02.Model.SlotFacts
public import OAI.NumberTheory.BSD.C02.Model.LatFacts
public import OAI.NumberTheory.BSD.C02.Tape.ReadAPI
public import OAI.NumberTheory.BSD.C04.Canon.Gateway
import OAI.NumberTheory.BSD.C02.Entropy.Recognition
import OAI.NumberTheory.BSD.C02.Entropy.Make
import OAI.NumberTheory.HeckeWeil.EN.ProveMap
import OAI.NumberTheory.HeckeWeil.EN.ProveSystem
import OAI.NumberTheory.BSD.Cat.Henkin.Strict
import OAI.NumberTheory.BSD.Cat.Henkin.Realize

/-!
# Assembly: regularization and the atlas
-/

namespace OAI.NumberTheory.BSD.C02

private theorem realizes : StrictRealizer := by
  intro S D h
  exact D.realize (D.regular_of_strict h)
    ⟨_, id, fun x => ⟨x,⟨.refl _⟩⟩⟩ (fun _ => inferInstance)

attribute [local instance] HeckeWeil.Ent.ENProof.mapAPI HeckeWeil.Ent.ENProof.sysAPI

public theorem regularizesAPI [LatFacts] [SlotFacts] [ReadAPI] [ActiveAPI] : RegularizesAPI where
  regularizes {K} C s a := by
    intro p hp M _ b h
    obtain ⟨P⟩ := MakePages.exists_incarnation realizes M
    choose S hS using fun v hv => P.exists_stencil (h v hv)
    exact P.regular p hp S hS

public theorem atlasAPI [LatFacts] [ReadAPI] [C04.CanonGateway] : AtlasAPI where
  atlas {C D s K} T := by
    obtain ⟨P⟩ := MakePages.exists_incarnation realizes T.M
    choose S hS using fun v => P.exists_stencil (T.accurate v)
    exact ⟨{ toFullPages := P.full
             tower := T.tower
             stencil := S
             packet := fun t N => P.atlas_packet t N C S hS T.answers },
      fun A hA => ⟨_, C04.CanonGateway.paired T.lift A hA (P.e A)⟩⟩

end OAI.NumberTheory.BSD.C02
