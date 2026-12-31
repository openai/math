module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Stage.Pool
import OAI.NumberTheory.Langlands.BlochKato.TP.RadTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAPI.RadClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps

/-!
# High-bit lifting
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {l : Script P} {n : ℕ}

namespace Stage
variable (X : Stage A l n) (K : Kit A w)
variable {I : Band} {s d c : Cost P} {ε δ : ℝ} {x : X.R}

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
private theorem stage_radial : X.B.Radial X.E := by
  refine X.volume.radial X.closed ?_
  intro p k hk
  simp only [Chart.localVol, map_nsmul, nsmul_eq_mul]
  have eq (x : ℝ) : max ((k : ℝ) * x) 0 = max x 0 * k := by
    rw [mul_comm, max_mul_of_nonneg _ _ (by positivity : 0 ≤ (k : ℝ)), zero_mul]
  simp only [eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, dim]

private theorem ray_eq : X.pool K I s 0 0 = X.B.ray I (K.tilt n s) := by
  rw [pool_eq, K.pad_zero, restrict_zero, Budget.ribbon_zero]

theorem pool_light (hx : x ∈ X.pool K .high s 0 0) :
    ∃ y ∈ X.pool K .unit s 0 0, X.B.cut 1 (y*y) = y ∧ X.B.slice .high y = x := by
  rw [ray_eq] at hx ⊢
  let := RadAPI.proved
  obtain ⟨y, he, hy, hs⟩ := X.stage_radial.luminous X.shimmers hx
  exact ⟨_, hy, by rw [← Spectrum.Trunc.val_mul, he.eq], hs⟩

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
