module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic

/-!
# Extending the star tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal
open Push

namespace Beach.Impl

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

theorem tested (c : Child) :
    Tested (extend D M c).wide (Node.reach S) D.width := by
  have hd : PlumpTest (near D M c) D.width := ((home M).plumpYC c D rfl).post _
  have ht : Stars.Stable (near D M c) (hub C S) (Node.reach S) D.width :=
    ⟨stage, (home M).regularProYC c D, hd.insert _⟩
  have hx := ht.extend (extend D M c)
  refine ⟨hx, DraftInsert.extend stage.span _ hx.epic ?_⟩
  rintro J e _ _ _ ⟨_,_,b⟩
  refine hd e fun i hi => ?_
  rw [show e.w i = fun _ => e.w i 1 from funext (fun g => (b i hi).same _ _), Spoke.mass_const]
  exact (b i hi).mass _

end Beach.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
