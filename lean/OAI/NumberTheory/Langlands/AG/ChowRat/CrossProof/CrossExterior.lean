module

public import OAI.NumberTheory.Langlands.AG.ChowRat.CrossProof.CrossMoments
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI

import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Exterior RR on all quasi-projectives
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG


namespace ChowRat
namespace CrossProof

open Space ChowBuild

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable [Orientation k] [ChowCharge k] [Gear k]

variable [EmbeddingAPI]

/-- Exterior RR with one factor the structure sheaf, sufficient
for charge calibration. Both spaces may be singular. -/
lemma exterior {X : Space k} [QP X] (Y : Space k) [QP Y] (ξ : G.all X) :
    G.rr (X ×ₛ Y) (G.pull prod.fst _ _ ξ) =
      chProd (prod.isPullback X Y) (G.rr X ξ) (rrClass Y) := by
  obtain ⟨L,hL⟩ := QP.exists_ample X
  obtain ⟨_,_,v⟩ := hL.exists_veryAmple (QP.finiteType X) ⟨_,⟨(ptIso k).symm⟩⟩
  obtain ⟨n,_,⟨U,i,j,hi,hj,_⟩,_⟩ := v.exists_immersion
  have hr := QC.free_fin_hasRank (pt k) n
  have hs := grass_smooth hr 1
  have := hs.qp
  have p := boxes_of_law Y (projLaw hr) hs
  have := hj.bsmooth.qp
  exact (p.etale hj.etale).closed (hj.bsmooth.comp hs).smooth hi ξ

lemma boxes (X Y : Space k) [QP X] [QP Y] : Boxes X Y := by
  unfold Boxes
  have h := exterior Y (coherentUnit X)
  rw [pull_unit flat_fst] at h
  exact h

end CrossProof
end ChowRat
end OAI.NumberTheory.Langlands.AG
