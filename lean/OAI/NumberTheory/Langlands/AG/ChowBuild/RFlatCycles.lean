module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QCycle

/-!
# Flat cycle laws
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable {f : Y ⟶ X} {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T}
variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)]
variable [Orientation k] [FlatBasic k]

def FlatLaw (f : Y ⟶ X) (d : ℕ) : Prop :=
  (∀ y, iDim y ≤ iDim (ptMap f y) + d) ∧
  (∀ x y, x ≤ ptMap f y →
    ∃ v ≤ y, ptMap f v = x ∧ iDim v = iDim x + d) ∧
  (∀ x y, ptMap f y = x → iDim y = iDim x + d →
    0 < Cy.pull f (Cy.gen x) y)

variable {d : ℕ}

section

variable [Good X] [Good Y] [Good T] [Good U]

lemma flatLaw_square (hf : BFlat f d) (sq : IsPullback v g f u)
    (hu : PerfectEquiv (ringChar k) u) :
    FlatLaw f d ↔ FlatLaw g d := by
  have hv := hu.base sq.flip
  have pu := (bequiv_of_model hu).proper
  have pv := (bequiv_of_model hv).proper
  have tu := hu.isHomeomorph
  have tv := hv.isHomeomorph
  have du x : iDim (ptMap u x) = iDim x :=
    iDim_eq_of_dimCl (dimCl_of_closedEmbedding tu.isClosedEmbedding x)
  have dv y : iDim (ptMap v y) = iDim y :=
    iDim_eq_of_dimCl (dimCl_of_closedEmbedding tv.isClosedEmbedding y)
  have wu y : ptMap f (ptMap v y) = ptMap u (ptMap g y) := by
    rw [← ptMap_comp,sq.w,ptMap_comp]
  unfold FlatLaw
  have aux {a b c d : Prop} (h : a ↔ b) (k : a → (c ↔ d)) :
      a ∧ c ↔ b ∧ d :=
    (and_congr_right k).trans (and_congr h Iff.rfl)
  refine aux ?_ (fun dim => and_congr ?_ ?_)
  · rw [tv.surjective.forall]
    simp only [dv,wu,du]
  · have eu a b : ptMap u a ≤ ptMap u b ↔ a ≤ b :=
      tu.isInducing.specializes_iff
    have ev a b : ptMap v a ≤ ptMap v b ↔ a ≤ b :=
      tv.isInducing.specializes_iff
    rw [tu.surjective.forall]
    apply forall_congr'
    intro x
    rw [tv.surjective.forall]
    apply forall_congr'
    intro y
    rw [tv.surjective.exists]
    simp only [wu,dv,du,eu,ev,tu.injective.eq_iff]
  · rw [tu.surjective.forall]
    apply forall_congr'
    intro x
    rw [tv.surjective.forall]
    apply forall_congr'
    intro y
    rw [wu,dv,du,tu.injective.eq_iff]
    apply imp_congr_right
    intro _
    apply imp_congr_right
    intro _
    have e : Cy.pull f (Cy.push u (Cy.gen x)) = Cy.push v (Cy.pull g (Cy.gen x)) := by
      unfold Cy.pull
      rw [← flatOp_base hf sq]
      apply Cy.cut_push sq pu hf.degree (Cy.gen_mem_graded.mpr rfl)
        (isClosed_closure (s := {ptMap u x}))
        (Cy.gen_supported.mpr (subset_closure rfl))
      intro z hz
      have h := dim z
      have hz' : iDim (ptMap f z) ≤ iDim (ptMap u x) :=
        dimLE_closurePt (CycleAPI.dim_finite X) _ hz
      rw [mem_dimLE,sub_neg_eq_add]
      exact h.trans (by rw [← du]; gcongr)
    rw [Cy.push_gen,map_smul] at e
    rw [← mul_pos_iff_of_pos_left (pushWeight_pos pu (du x)),← smul_eq_mul,
      ← Finsupp.smul_apply,e,Cy.push_apply tv.injective,
      mul_pos_iff_of_pos_left (pushWeight_pos pv (dv y))]

end


variable [TowerAPI k] [MatchFlat k] [QPFlatAPI k]
variable [SoberAPI k] [GLengthExact k] [GLengthPushAPI k]
variable [Refinement k] [RedAPI k] [QOps k] [GBasic k] [GPushAPI k]

lemma flatLaw_qp [QP X] (hf : BFlat f d) : FlatLaw f d := by
  have := hf.qp
  exact ⟨hf.fibers.iDim_le,
    exists_pt_qp hf.flat hf.fibers,fun _ _ e h => (pull_qp hf e h).1⟩

lemma flatLaw [Good X] [Good Y] (hf : BFlat f d) : FlatLaw f d := by
  obtain ⟨A,_,u,hu⟩ := good_model (ringChar k) X
  obtain ⟨U,v,g,sq⟩ := obtain_pb f u
  have := hf.rep sq
  rw [flatLaw_square hf sq hu]
  obtain ⟨t⟩ := TowerAPI.perf A
  obtain ⟨s,q⟩ := (MatchFlat.flat.mp hf).staged t sq
  have h := q.flat.bflat q.dim
  exact (flatLaw_square h s.sq (t.pe _)).mp (flatLaw_qp h)

variable (k) in
lemma flatCyclesAPI : FlatCyclesAPI k where
  dim_le h := (flatLaw h).1
  exists_pt h _ _ := (flatLaw h).2.1 _ _
  pull_pos h _ _ := (flatLaw h).2.2 _ _

end ChowBuild
end OAI.NumberTheory.Langlands.AG
