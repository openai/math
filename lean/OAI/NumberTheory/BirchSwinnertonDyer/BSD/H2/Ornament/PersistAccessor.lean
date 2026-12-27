module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament.Persistence
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament

public theorem persists_iff {P : Places} {q : ∀ {G : Rig}, HSystem P G → Prop} :
    Persists q ↔ Persistence q := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
