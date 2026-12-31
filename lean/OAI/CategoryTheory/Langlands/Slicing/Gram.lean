module

public import OAI.CategoryTheory.Langlands.Slicing.Deck
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fine grids
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open scoped symmDiff

structure Gram {I : Type} (u : UFrame I) where
  g : I → Grid
  fine : Tendsto (fun i => (g i).width) u.f (𝓝 0)

variable {I : Type}

lemma gram (u : UFrame I) [u.CI] : Nonempty (Gram u) := by
  obtain ⟨f,hf⟩ := UFrame.CI.exists_tendsto u
  refine ⟨⟨fun i => ⟨f i + 1, Nat.succ_pos _⟩, ?_⟩⟩
  change Tendsto (fun i => 1 / ((f i + 1 : ℕ) : ℝ)) u.f (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hf

def Gram.deck {u : UFrame I} (d : Gram u) : Deck I Unit :=
  ⟨d.g, fun _ => u.f, fun _ => d.fine⟩

end OAI.CategoryTheory.Langlands.Slicing
