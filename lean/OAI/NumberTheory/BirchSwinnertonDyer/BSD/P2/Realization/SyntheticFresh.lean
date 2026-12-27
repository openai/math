module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Fee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GlobalTests

/-! Commutation with fresh markers. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P3 P4.Masks

variable (R : Realization) [R.World] (x : ℝ) (s : PencilSlot)
variable {I : Type} [Fintype I] {T : Table s.P s.a I}

public lemma mask_commute_repl_aux (hs : s.P.Fit) (hT : T.Valid) (A : Set I)
    {u : Marker.Ori} (hne : s.tag ≠ u.marker.tag) (c J) :
    Commute (R.mask x s T A) ((R.ops x).repl u c J) := by
  apply R.perform_ext
  intro n hn
  rw [map_mul, map_mul]
  refine (R.mask_plays x s hs hT n).commute _ (fun i => ?_) A
  exact R.perform_repl_mem x n u c J _ hs
    (fun e => hne (congrArg PencilSlot.tag e.symm)) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
