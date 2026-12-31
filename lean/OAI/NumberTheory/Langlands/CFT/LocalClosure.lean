module

public import OAI.NumberTheory.Langlands.CFT.LocalAPI
import OAI.NumberTheory.Langlands.CFT.Local.Formation
import OAI.NumberTheory.Langlands.PowerClosure
import OAI.NumberTheory.Langlands.LocalFieldUnram

/-! Closure: local formation, including archimedean places. -/

public section

namespace OAI.NumberTheory.Langlands.CFT

theorem localFormation : LocalFormation := by
  apply Local.formation localPowerLaw
  intro k hu n hn
  change Local.FieldObj at k
  change IsUltrametricDist k.F at hu
  have : NeZero n := ⟨hn.ne'⟩
  let K := k.F
  let L := unram K n
  exact ⟨⟨L⟩, inferInstanceAs (IsUltrametricDist L),
    ⟨algebraMap K L, (isometry_algebraMap K L).continuous⟩,
    (RingHom.isGalois_algebraMap K L).mpr inferInstance,
    ramIndex_unram K n,
    (RingHom.degree_algebraMap K L).trans (finrank_unram K n)⟩

end OAI.NumberTheory.Langlands.CFT
