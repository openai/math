module

public import OAI.NumberTheory.Langlands.AG.ChowRat.CrossProof.CrossDual
public import OAI.NumberTheory.Langlands.AG.ChowRat.CrossProof.CrossExterior

import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Global branch: charge compatibility
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG


namespace ChowRat
namespace CrossProof

open Langlands

open Space ChowBuild

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable [Orientation k] [ChowCharge k] [Gear k]

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k] [Gear k] in
lemma diag_closed (X : Space k) [QP X] : ClosedImm (doublePoint X) :=
  .of_comp (g := prod.snd) (ClosedImm.of_isIso (𝟙 X))
    (QcSepScheme.separated.base (prod.isPullback X X))

variable [EmbeddingAPI]

theorem cross : Cross k where
  diag {X} _ hs := by
    have h : Smooth (toPt (X ×ₛ X)) := (hs.base (prod.isPullback X X)).comp hs
    have z := (Gear.RR.smooth h (doubleSet X)).1
    obtain ⟨D,hD⟩ := z.2 (G.push (doublePoint X) _ _ (coherentUnit X))
    refine ⟨inferInstance,h,diag_closed _,D,hD,fun D' hD' => z.1 ?_⟩
    rw [hD]
    exact hD'
  calcTor q :=
    ⟨inferInstance, Refinement.pullback q, (diag_closed _).base (diag_pb q),
      flat_fst,(diag_pb q).flip.range_ptMap⟩
  character hs hd i :=
    ⟨value_bij hs hd i,fun α _ => value_iff hs hd α _⟩
  pullback {X Z Y W} _ _ _ _ hs hd {i f a b} q α ξ h D hD := by
    let δ := charge (doublePoint X) (doubleSet X) D
    have c : δ.eval (chProd (prod.isPullback X X) (rrClass X) (rrClass X)) = rrClass X := by
      rw [← boxes]
      exact ChargeRRAPI.charge_rr (diag_closed _) rfl _ _ _ (Eq.symm hD)
    have := Refinement.pullback q
    have hj := (diag_closed _).base (diag_pb q)
    rw [← cancel_act hs hd δ c q α, h, ← exterior, ← Op.base_eval]
    unfold δ doubleSet
    rw [charge_base (diag_closed _).carries]
    exact ChargeRRAPI.charge_rr hj (diag_pb q).flip.range_ptMap _ _ _
      (Gear.RR.dev_eq hj (diag_pb q).flip.range_ptMap _)

end CrossProof
end ChowRat
end OAI.NumberTheory.Langlands.AG
