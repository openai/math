module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Separate.Lift

/-!
# The full Sato–Tate law from rational commutants and projector traces
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Abelian BSD BSD.Common Matrix

theorem hasLaw_of_box {K : Type} [Field K] [NumberField K] [Places K]
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {V : Stack (Galois K) n} {ok : FPlace K → Prop} {P : Matrix n n ℂ}
    (hf : Fan (standard K) V ok P) (hb : Box (standard K) V ok) :
    HasLaw (standard K) V ok P := by
  exact Separate.hasLaw hf hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
