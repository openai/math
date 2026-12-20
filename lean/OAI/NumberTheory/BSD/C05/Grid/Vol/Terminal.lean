module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Filter Topology

structure Terminal (M : MarkAlg) {C : Stage} [C.Tensor] (k : C.Scalars Kalg)
    {b : Type} [Finite b] (Y : Pad b C) where
  D : ℕ → EFam M b b Y
  reg : ∀ n t, ((D n).tier t).Reg k
  u : Ultrafilter ℕ
  mass : ℕ → ℝ
  mass_pos : ∀ n, 0 < mass n
  κ : ℝ
  κ_pos : 0 < κ
  limit : ∀ (t : Tier) (W : DWidth (t.axes b b b)), Tendsto
    (fun n => (((D n).tier t).cell ⟨⊥,rfl⟩ W).vol / mass n)
    (u : Filter ℕ) (𝓝 ((W true).delta *
      (W false - κ • (W true)⁻¹.pad (t.firstLeft b b)).delta))

end OAI.NumberTheory.BSD.C05
