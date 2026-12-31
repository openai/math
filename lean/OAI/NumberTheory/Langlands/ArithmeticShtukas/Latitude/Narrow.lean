module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Uniformly narrow subdivisions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Matrix
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

lemma offset_cont :
    Continuous (fun g : Offset S.n F => (S.offsetW g).val) := by
  have ct := S.W.continuous.comp Offset.continuous_adel
  exact continuous_matrix fun i j =>
    Adele.continuous_real.comp ((Units.continuous_val.comp ct).matrix_elem i j)

open scoped Matrix.Norms.Operator

lemma narrow_neighborhood {δ : ℝ} (pos : 0 < δ) (x : Offset S.n F) :
    ∃ V ∈ 𝓝 x, ∀ g ∈ V, ∀ w ∈ V, ‖(S.offsetW (g * w⁻¹)).val - 1‖ ≤ δ := by
  let f (g : Offset S.n F × Offset S.n F) := ‖(S.offsetW (g.1 * g.2⁻¹)).val - 1‖
  have ct : Continuous f :=
    (((offset_cont S).comp (continuous_fst.mul continuous_snd.inv)).sub
      continuous_const).norm
  have lt : f (x,x) < δ := by simpa [f] using pos
  have h : {p | f p < δ} ∈ 𝓝 (x,x) := (isOpen_lt ct continuous_const).mem_nhds lt
  rw [nhds_prod_eq] at h
  obtain ⟨V,hV,W,hW,e⟩ := mem_prod_iff.mp h
  exact ⟨_, inter_mem hV hW, fun g hg w hw =>
    (show f (g,w) < δ from e ⟨hg.left, hw.right⟩).le⟩

open Iris

theorem eventually_narrow (Ω : Hill.Cell S) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p : Finpartition Ω in atBot, ∀ s ∈ p.parts, Hill.Narrow δ s := by
  choose V hV narrow using narrow_neighborhood S pos
  filter_upwards [Jordan.eventually_small Ω V (fun x _ => hV x)] with p hp
  intro s hs
  obtain ⟨x, _, sub⟩ := hp s hs
  exact fun g hg w hw =>
    narrow x g (sub (subset_closure hg)) w (sub (subset_closure hw))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
