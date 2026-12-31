module

import OAI.NumberTheory.Langlands.RelativeLocal

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! # Perfect-QP from Good -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands

variable {k : Type} [Field k]
  (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {X Y : Space k}

lemma PerfectQP.local_perfect (h : PerfectQP X) : PerfectLocal p X := by
  let := ZeroCast.charP k p
  obtain ⟨_,_,⟨e⟩⟩ := h.exists_model p
  exact PerfectLocal.of_iso p e.symm

variable [BM (Space k)] [ChowModelAPI k]

lemma PerfectQP.of_good [PerfectLocal p X] [Good X] : PerfectQP X := by
  let := ZeroCast.charP k p
  have := ChowModelAPI.zariski X
  obtain ⟨_,_,f,hf⟩ := good_model p X
  have := hf.isIso
  exact PerfectQP.of_iso (asIso f).symm (QP.perfection p ‹_›)

lemma BRep.pqp [BMLaws (Space k)] [PerfectLocal p X] [PerfectLocal p Y] {f : X ⟶ Y}
    (h : BRep f) : PQPRep f := by
  intro U V _ _ _ s hv
  have := hv.local_perfect p
  have : Good V := by
    obtain ⟨p,_,_,_,W,_,⟨e⟩⟩ := hv
    exact (BEquiv.iso e.hom).proper.rep.source
  have := s.perfectLocal p
  have := h s
  exact PerfectQP.of_good p

end OAI.NumberTheory.Langlands.AG
