module

public import OAI.NumberTheory.Langlands.ED.GeometryAPI
public import OAI.NumberTheory.Langlands.ED.CoreExtension

import OAI.NumberTheory.Langlands.ED.Section.Elliptic
import OAI.NumberTheory.Langlands.ED.Section.Consequences

/-!
# Consequences of the pencil theorem
-/

namespace OAI.NumberTheory.Langlands.ED

open Division AG
open Section Section.Geo

variable [Curve] [OriginData] [LineData] [Division] [Realize] [Laws] [FiberLaw] [GeometryLaw]

theorem ready : Ready.{1} where
  deck d _ := by
    let := (GeometryLaw.ample (ample_positive d)).isScheme
    have e : HasEmbeddings d := hasEmbeddings
    exact ⟨_, _, ⟨deck e⟩⟩
  split := splitSquares

public theorem pencilExtension : PencilExtension := by
  exact ready.pencilExtension
public theorem coreAPI : CoreAPI := by
  exact ready.coreAPI

end OAI.NumberTheory.Langlands.ED
