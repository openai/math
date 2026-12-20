module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Base
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Price
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Graph
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Tight
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Sat
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Slice
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Stable

/-! Bundle the proofs of the pack calculus. -/

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack

public theorem theory [Coh.ChartTheory] : Theory where
  family F L := by
    have : Laws F L := laws
    have : Price.Laws F L := lawsPrice
    have : Graph.Laws F L := lawsGraph
    have : Tight.Laws F L := lawsTight
    have : Isom.Laws F L := lawsIsom
    have : Same.Laws F L := lawsSame
    have : NL.Laws F L := lawsNL
    have : Sat.Laws F L := lawsSat
    have : Sliced.Laws F L := lawsSliced
    exact ⟨‹_›, ‹_›, lawsWit, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      lawsSliceOK, lawsStable, lawsTotal, lawsArr⟩

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
