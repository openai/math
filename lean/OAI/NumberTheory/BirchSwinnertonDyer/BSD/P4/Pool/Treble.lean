module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Reading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric.Counterpoint


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Module Common P4
open scoped _root_.Matrix ComplexConjugate

open P5.Lie.Grade Log

variable {C : Context} (P : Pool C) (A : AV ℚ)

variable (C) in
lemma exists_treble :
    ∃ s : ∀ P : Pool C, Song P A,
      (∀ P, Reading P A (s P)) ∧
      (∀ w, C.R.W.plotAQ.Good (.basic 0) (fun P => ((s P).col w).matrix)) ∧
      (∀ u, C.R.W.plotAQ.Good (.basic 0) (fun P => ((s P).row u).matrix)) := by
  exact Lyric.solve C A

def treble : Song P A := (exists_treble C A).choose P

lemma reading_treble : Reading P A (P.treble A) := (exists_treble C A).choose_spec.1 P

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
