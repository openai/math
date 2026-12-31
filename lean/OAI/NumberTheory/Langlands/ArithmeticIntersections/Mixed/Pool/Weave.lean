module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AssemblyAPI.AssemblyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Collection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Retain.Retain

/-!
# From physical proto-collection to simultaneous mixed system, retaining another payload
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

namespace Pool

variable [HaveSun] {B : Base} [B.Valid]

/-- Include physical proto-systems as additional payload. -/
def enriched (P : Pool B) (T : PlaceTower) (u : BX.Basis) : Pool B :=
  { a | ∃ m ∈ P, ∃ p : BX.PhysProto B T u, p.Valid ∧ a = m ⊔ p.marking }

variable [BX.Retain] {P : Pool B}

theorem Gathers.enriched (h : P.Gathers) (T : PlaceTower) (u : BX.Basis) :
    (P.enriched T u).Gathers := by
  intro I U _ small
  obtain ⟨r, dense, c⟩ := h U small
  refine ⟨r, dense, fun a ha ↦ ?_⟩
  change ∀ i, ∃ m ∈ P, ∃ p : BX.PhysProto B T u, p.Valid ∧ a i = m ⊔ p.marking at ha
  choose m hm p hp eq using ha
  obtain ⟨m', hm', lift⟩ := c m hm
  obtain ⟨p', hp', plift⟩ := BX.Retain.carry r p hp
  refine ⟨_, ⟨m', hm', p', hp', rfl⟩, ?_⟩
  rw [funext eq]
  exact lift.sup plift

variable [AssemblyAPI] {T : PlaceTower} {u : BX.Basis} {C : GField → ℝ}

/-- Simultaneous solution on the given valid base. -/
theorem Gathers.weave {D : BX.Collection B T C u} {a : Marking B}
    (h : P.Gathers) (hd : D.Valid a) (ha : a ∈ P) :
    ∃ m ∈ P, ∃ s : Spindle B.R, ∃ d : Flow B s, ∃ p : BX.Physical B T,
      s.Valid B.pal Set.univ 1 ∧ d.Good T ∧ p.Valid ∧
        Marking.Joint (m ⊔ p.marking ⊔ d.marking T) := by
  have mem : a ⊔ D.proto.marking ∈ P.enriched T u :=
    ⟨a, ha, D.proto, hd.proto, rfl⟩
  obtain ⟨o⟩ := (inferInstance : Nonempty (BX.Frame u))
  have le : (D.ordinary o).marking ≤ D.ordMarking :=
    le_iSup (fun o => (D.ordinary o).marking) o
  have le' := sup_le (le.trans le_sup_right)
    (le_sup_left (a := a ⊔ D.proto.marking) (b := D.ordMarking))
  obtain ⟨_, ⟨m, hm, p, hp, rfl⟩, s, d, hs, hflow, hj⟩ :=
    AssemblyAPI.weave (hd.ordinary o) (h.enriched T u) mem (hd.joint.mono le')
  obtain ⟨q, hq, e⟩ := BX.Retain.publish p hp
  refine ⟨m, hm, s, d, q, hs, hflow, hq, ?_⟩
  rw [e, sup_comm]
  exact hj

end Pool

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
