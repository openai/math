module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Trace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Budget

/-!
# Names for K stocks

Applies to `Naming` by showing a criterion for two-way reproduction
(rename all data).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue}

namespace Bundle

/-- Agreement up to relabeling/vertical translation,
forgetting metadata (even costs) not visible in `Pattern`. -/
def Aliased (a b : Bundle V) : Prop :=
  ∃ (f : b.file.L ≃ a.file.L) (g : a.file.A.C ≃ b.file.A.C)
    (d : Dial b.file.A.C),
    (∀ i j, a.file.A.lt i j ↔ b.file.A.lt (g i) (g j)) ∧
    (Rod.send g f d a.port).pattern = b.port.pattern ∧
    (Quiver.send g f d a.file.q).patterns = b.file.q.patterns

lemma Aliased.mutual [TestAPI] {a b : Bundle V} (h : a.Aliased b) :
    a.Reproduced b ∧ b.Reproduced a := by
  obtain ⟨f,g,d,lt,p,q⟩ := h
  have c : a.port.code.pull f = b.port.code := congrArg Pattern.code p
  have e (σ) : (a.centered (σ ∘ g)).pull f = b.centered σ := by
    have y : a.port.y (σ ∘ g) + d σ = b.port.y σ :=
      congrArg (fun P => (Pattern.site P σ).2) p
    rw [centered, centered, ← y, ← Quiver.board_eq q, Quiver.board_send,
      Pad.vert_vert, Pad.vert_pull]
    congr 2
    ring
  refine ⟨⟨f,g,fun i j => (lt i j).mp,c,e⟩, f.symm,g.symm,?_,?_,?_⟩
  · intro i j
    simpa using (lt (g.symm i) (g.symm j)).mpr
  · rw [← c]
    change a.port.code.pull (f ∘ f.symm) = _
    rw [Equiv.self_comp_symm]
    rfl
  · intro σ
    rw [← e, pad_pull_comp, Equiv.self_comp_symm, pad_pull_id,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

private lemma copied_refl (a : Bundle V) : a.Reproduced a :=
  ⟨Equiv.refl _, id, fun _ _ => id, rfl, fun _ => pad_pull_id _⟩

private lemma copied_trans {a b c : Bundle V}
    (ab : a.Reproduced b) (bc : b.Reproduced c) : a.Reproduced c := by
  obtain ⟨f,g,l,e,h⟩ := ab
  obtain ⟨f',g',l',e',h'⟩ := bc
  refine ⟨f'.trans f, g' ∘ g, fun i j r => l' _ _ (l i j r), ?_, fun σ => ?_⟩
  · rwa [← e] at e'
  · rw [← h', ← h, pad_pull_comp]
    rfl

theorem aliased_chain [TestAPI] {a b : Bundle V} (h : Relation.EqvGen Aliased a b) :
    a.Reproduced b ∧ b.Reproduced a := by
  induction h with
  | refl => exact ⟨copied_refl _,copied_refl _⟩
  | rel _ _ r => exact r.mutual
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact ⟨copied_trans i.1 j.1,copied_trans j.2 i.2⟩

end Bundle

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
