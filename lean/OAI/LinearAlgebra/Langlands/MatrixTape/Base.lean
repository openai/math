module

public import OAI.LinearAlgebra.Langlands.MatrixTape.Rep
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Block representations and coefficient base change
-/

@[expose] public section

namespace OAI.LinearAlgebra.Langlands.MatrixTape

variable {ι L F : Type*} {d : ι → ℕ}

section

variable [Semiring L] [Semiring F]

lemma blocksMap_injective (σ : L →+* F) (hσ : Function.Injective σ) :
    Function.Injective (blocksMap (d := d) σ) := by
  intro M N h
  ext i j k
  apply hσ
  rw [← blocksMap_apply_entry, ← blocksMap_apply_entry, h]

lemma exists_rep_down {G : Type*} [Monoid G] (ρ : G →* Blocks d F)
    (σ : L →+* F) (hσ : Function.Injective σ)
    (h : ∀ g i j k, ρ g i j k ∈ Set.range σ) :
    ∃ τ : G →* Blocks d L, MatrixTape.map σ τ = ρ := by
  choose x hx using h
  let f (g : G) : Blocks d L := fun i => Matrix.of (x g i)
  have hf (g : G) : blocksMap σ (f g) = ρ g := by
    ext i j k
    exact hx g i j k
  have hi := blocksMap_injective (d := d) σ hσ
  let τ : G →* Blocks d L := {
    toFun := f
    map_one' := hi (by rw [hf, map_one, map_one])
    map_mul' := fun _ _ => hi (by rw [hf, map_mul, map_mul, hf, hf])
  }
  exact ⟨τ, MonoidHom.ext hf⟩

end

variable {T : Type*} [TopologicalSpace T]

lemma continuous_blocks_iff [TopologicalSpace L] {f : T → Blocks d L} :
    Continuous f ↔ ∀ i j k, Continuous fun t => f t i j k := by
  rw [continuous_pi_iff]
  exact ⟨fun h i j k => (h i).matrix_elem j k, fun h i => continuous_matrix (h i)⟩

variable [NormedField L] [NormedField F]

lemma continuous_col {α : T → ι → L} {f : T → Blocks d L}
    (hα : Continuous α) (hf : Continuous f) :
    Continuous (fun t => col (α t) (f t)) :=
  continuous_pi fun ⟨i, j, k⟩ =>
    (continuous_pi_iff.mp hα i).mul (continuous_blocks_iff.mp hf i j k)

lemma continuous_row {β : T → ι → L} {f : T → Blocks d L}
    (hβ : Continuous β) (hf : Continuous f) :
    Continuous (fun t => row (β t) (f t)) :=
  continuous_pi fun ⟨i, j, k⟩ =>
    (continuous_pi_iff.mp hβ i).mul (continuous_blocks_iff.mp hf i k j)

lemma continuous_blocksMap_iff {f : T → Blocks d L} {σ : L →+* F} (hσ : Isometry σ) :
    Continuous (fun t => blocksMap σ (f t)) ↔ Continuous f := by
  rw [continuous_blocks_iff, continuous_blocks_iff]
  have h (i j k) : Continuous (fun t => blocksMap σ (f t) i j k) ↔
      Continuous (fun t => f t i j k) :=
    hσ.isEmbedding.isInducing.continuous_iff.symm
  simp only [h]

lemma norm_pi_map [Fintype ι] {σ : L →+* F} (hσ : Isometry σ) (z : ι → L) :
    ‖fun i => σ (z i)‖ = ‖z‖ := by
  have h (x : L) : ‖σ x‖₊ = ‖x‖₊ := by
    ext
    simpa using hσ.dist_eq x 0
  simp only [Pi.norm_def, h]

lemma integral_map_iff {G : Type*} [Monoid G] [Fintype ι] {σ : L →+* F} (hσ : Isometry σ)
    (ρ : G →* Blocks d L) :
    Integral (MatrixTape.map σ ρ) ↔ Integral ρ := by
  simp only [Integral, map_apply, flat_blocksMap, norm_pi_map hσ]

end OAI.LinearAlgebra.Langlands.MatrixTape
