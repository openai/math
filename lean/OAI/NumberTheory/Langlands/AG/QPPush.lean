module

public import OAI.NumberTheory.Langlands.AG.ChowPush
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.DimensionDegree

/-!
# Cycle pushforward between ordinary spaces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k]

/-- Calibration of proper push on cycles. Recall that `ptDegree` is the
residue field degree (or 0 if infinite). -/
class QPPushAPI : Prop where
  weight {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} (hf : BProper f) (x : X.Pt) :
    pushWeight f x = ptDegree f x

variable {k} [QPPushAPI k] {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y}

lemma Cy.push_gen_qp (hf : BProper f) (x : X.Pt) :
    Cy.push f (Cy.gen x) = (ptDegree f x : ℚ) • Cy.gen (ptMap f x) := by
  rw [Cy.push_gen, QPPushAPI.weight hf]

lemma pushWeight_mono_qp (hf : BProper f) [Mono f] (x : X.Pt) :
    pushWeight f x = 1 := by
  rw [QPPushAPI.weight hf, ptDegree_mono, Nat.cast_one]

lemma Cy.push_gen_mono (hf : BProper f) [Mono f] (x : X.Pt) :
    Cy.push f (Cy.gen x) = Cy.gen (ptMap f x) := by
  rw [Cy.push_gen, pushWeight_mono_qp hf, one_smul]

end OAI.NumberTheory.Langlands.AG
