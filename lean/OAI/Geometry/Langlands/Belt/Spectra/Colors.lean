module

public import OAI.Geometry.Langlands.Belt.Spectra
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# A joint meter with dual weights
-/

@[expose] public noncomputable section

open Filter Topology
namespace OAI.Geometry.Langlands.Belt


namespace Spectra

open NumberTheory.Langlands

variable {E L : Type*} [AddCommGroup E] [Module ℝ E]
variable [CompleteLattice L] [Ranked L] [CutOK L]

def Commutes (s : Spectra E L) : Prop :=
  ∀ v w, (s.meter v).Commute (s.meter w)

variable {s : Spectra E L} (h : s.Commutes) {ι : Type*} (b : Module.Basis ι ℝ E)

/-- Colors are dual vectors, using basis coordinates. -/
def colors (h : s.Commutes) (b : Module.Basis ι ℝ E) : Meter L (ι → ℝ) :=
  Meter.pi (fun i ↦ s.meter (b i)) (fun _ _ ↦ h _ _)

theorem marginal (i : ι) : (colors h b).marginal i = s.meter (b i) :=
  Meter.marginal_pi _ _ _

/-- Linearity of directional scores read out on this joint meter. -/
theorem read_colors (v : E) :
    (colors h b).Read (s.meter v) (fun x ↦ b.constr ℝ x v) := by
  have hv : v ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp only [Module.Basis.constr_basis, ← marginal h]
    exact Meter.read_marginal _ _
  | zero =>
    simp only [meter_zero, map_zero]
    exact Meter.read_const _ _
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact s.read_add hx hy
  | smul r x _ hx =>
    simp only [map_smul, smul_eq_mul]
    exact s.read_smul hx _

end Spectra

end OAI.Geometry.Langlands.Belt
