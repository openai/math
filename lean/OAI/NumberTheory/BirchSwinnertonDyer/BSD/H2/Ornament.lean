module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament.Persistence

/-!
# Persisting properties

An auxiliary marking on systems which survives passage to larger systems.
We pair this with thermal laws, which persist too, but in different variance.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
variable {P : Places}

/-- The predicate on systems persists through ultralimits and dense restriction.
Definition exposed (as a lemma) in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament.Persist`.
-/
public def Ornament.Persists (q : ∀ {G : Rig}, HSystem P G → Prop) : Prop := by
  exact Ornament.Persistence q

@[expose] public section

structure Ornament (P : Places) where
  mark : ∀ {G : Rig}, HSystem P G → Prop
  embed {G H : Rig} {S : HSystem P G} {T : HSystem P H} {c : ℝ}
    (f : S.Embedding T c) : mark S → mark T
  persists : Ornament.Persists mark
  theory : Set Law

def Ornament.On (o : Ornament P) {G : Rig} (S : HSystem P G) : Prop :=
  o.mark S ∧ ∀ L ∈ o.theory, S.gen.Obeys L

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
