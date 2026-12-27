module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SyntheticFresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global

/-! Division masks commute with markers bearing other tags. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P4.Masks P3 Marker

variable (R : Realization) [R.World] (x : ℝ) (s : PencilSlot)
variable {I : Type} [Fintype I] {T : Table s.P s.a I}

variable (hs : s.P.Fit) (hT : T.Valid) (A : Set I)
include hs hT

lemma mask_commute_repl {u : Ori} (hne : s.tag ≠ u.marker.tag) (c J) :
    Commute (R.mask x s T A) ((R.ops x).repl u c J) := by
  exact R.mask_commute_repl_aux x s hs hT A hne c J

lemma mask_commute_tay {u : Ori} (hne : s.tag ≠ u.marker.tag) (c d) :
    Commute (R.mask x s T A) ((R.ops x).tay u c d) :=
  R.mask_commute_repl x s hs hT A hne c _

lemma mask_commute_proj {u : Ori} (hne : s.tag ≠ u.marker.tag) (J) :
    Commute (R.mask x s T A) ((R.ops x).proj u J) := by
  rw [(R.costs x).laws.proj_eq]
  exact .sub_right (R.mask_commute_tay x s hs hT A hne ..)
    (R.mask_commute_tay x s hs hT A hne ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
