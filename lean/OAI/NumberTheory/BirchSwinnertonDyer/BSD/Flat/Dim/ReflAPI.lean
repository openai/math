module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler.End

/-! # Reflection lemma -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

open Filter

/-- Socket sizes, side program, existence of a tagged universal worker.
The same worker can realize the rail identity or evaluate any plate
of the prescribed format by changing its assignment and instructions. -/
theorem eventually_reflection (k : ℕ) (a : ℚ) (s c : ℕ) (ha : 0 < a) (ha' : a < 1/10000) :
    ∀ᶠ n in large, let p := Params.mk k a s c n
      p.SocketSizes ∧ p.HasSide ∧ ∃ w : p.Kernel,
        Tagged p.h (p.h * hpow n a) (p.P * hpow n (3*a)) w ∧ p.Reflects w := by
  exact Reflex.Compiler.reflection k a s c ha ha'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
