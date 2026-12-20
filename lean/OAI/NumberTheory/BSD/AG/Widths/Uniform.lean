module

public import OAI.NumberTheory.BSD.AG.Widths.Axis

/-! # Uniform divided scopes -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.UniformDiv

variable {I J : Scope}

theorem allDiv (h : UniformDiv I) : AllDiv I := by
  obtain ⟨_, _, hd⟩ := h
  exact hd

theorem mono (h : UniformDiv I) (hs : J ⊆ I) : UniformDiv J :=
  h.imp fun _ hc => hc.mono hs

theorem image (h : UniformDiv I) {f : Axis → Axis} (hf : Renames I f) :
    UniformDiv (I.image f) :=
  h.imp fun _ hc => hc.image hf

theorem empty : UniformDiv ∅ :=
  ⟨.E, fun _ hi => (Finset.notMem_empty _ hi).elim, fun _ hi => (Finset.notMem_empty _ hi).elim⟩

theorem singleton {i : Axis} (h : i.div = true) : UniformDiv {i} :=
  ⟨i.color, fun _ hj => by rw [Finset.mem_singleton.mp hj],
    fun _ hj => by rw [Finset.mem_singleton.mp hj, h]⟩

theorem color_eq (h : UniformDiv I) {i j : Axis} (hi : i ∈ I) (hj : j ∈ I) :
    i.color = j.color := by
  obtain ⟨_, hc, _⟩ := h
  rw [hc hi, hc hj]

theorem uniform (h : UniformDiv I) {i : Axis} (hi : i ∈ I) : Uniform I i.color :=
  ⟨fun _ hj => h.color_eq hj hi, h.allDiv⟩

end OAI.NumberTheory.BSD.UniformDiv
