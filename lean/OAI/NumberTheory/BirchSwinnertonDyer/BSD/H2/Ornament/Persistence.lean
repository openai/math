module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HUL

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
variable {P : Places}

/-- Actual definition behind `Persists`. -/
structure Persistence (q : ∀ {G : Rig}, HSystem P G → Prop) : Prop where
  dense {G : Rig} {S : HSystem P G} : q S → q S.dense
  ul {I : Type} [Nonempty I] {G : I → Rig} {S : ∀ i, HSystem P (G i)}
    (l : Ultrafilter I) : (∀ i, q (S i)) → q (HSystem.ul l S)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
