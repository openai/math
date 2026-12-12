import OAI.Geometry.ExoticSphere.SlotAction.VertexOperations

/-!
Leg and turn operations act on contexts with one slot.
-/

/-! Leg and turn operators in singleton contexts. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex Incidence Manifold.TorusGluing OAI.CategoryTheory.DG SlotAction

variable {σ : Bool} {v : Set Seam}

abbrev HandleColors := VertexColor false {i | i.val < 6}

variable (σ v) in
/-- Term using one band input. -/
def slotTerm (b : VertexColor σ v) (s : Slot) (hs : s ∈ b.slots)
    (u : TorusMatrix) (hu : σ = false → u = 1) :
    SubstitutionSystem.Term (ctx⟦.band⟧) b where
  vertexInput := none
  bandWord t := if t = s then [(⟨0, Nat.zero_lt_succ _⟩, u)] else []
  core := by simp
  band := by
    intro t i z
    split
    · simp only [List.mem_singleton, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by simp [*], hu⟩
    · simp
  nodup := by intro t; split <;> simp [LinearWord]
  unique := by
    intro t t' _ _ _
    split <;> split <;> simp [*]

abbrev IncidentSlots (i : Seam) := {s // Incident i s}

variable (σ v) in
def slotOperation (b : VertexColor σ v) (s : Slot) (hs : s ∈ b.slots)
    (u : TorusMatrix) (hu : σ = false → u = 1) :
    ctx⟦.band⟧ ⟶ ctx⟦b⟧ where
  term i := Fin.cases (slotTerm σ v b s hs u hu) (fun j => Fin.elim0 j) i
  apart := fun {_ _ _} _ _ => @Subsingleton.elim (Fin 1) _ _ _

theorem slotOperation_active (b : VertexColor σ v) (s : Slot) (hs : s ∈ b.slots)
    (u : TorusMatrix) (hu : σ = false → u = 1) :
    Active (slotOperation σ v b s hs u hu) := by
  refine (TermContext.active_iff _).mpr ?_
  intro a
  obtain rfl : a = ⟨0, Nat.zero_lt_succ _⟩ := @Subsingleton.elim (Fin 1) _ _ _
  refine ⟨⟨0, Nat.zero_lt_succ _⟩, VertexOperation.used_bandWord _ (s := s) (t := u) ?_⟩
  change _ ∈ if s = s then _ else []
  rw [ite_eq_left rfl]
  exact List.mem_singleton.mpr rfl

variable (σ v) in
abbrev legOp (i : Seam) (hi : i ∈ v) (l : IncidentSlots i) :=
  slotOperation σ v (.vertex i hi) l.1 l.2 1 (fun _ => rfl)

variable (v) in
abbrev turnOp (u : TorusMatrix) := slotOperation true v .band 0 rfl u (by simp)

variable (σ v) in
theorem leg_active (i : Seam) (hi : i ∈ v) (l : IncidentSlots i) :
    Active (legOp σ v i hi l) :=
  slotOperation_active _ _ _ _ _

variable (v) in
theorem turn_active (u : TorusMatrix) : Active (turnOp v u) :=
  slotOperation_active _ _ _ _ _

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
