module

public import OAI.CategoryTheory.Langlands.Slicing.Repeat
public import OAI.CategoryTheory.Langlands.Slicing.Track
public import OAI.CategoryTheory.Langlands.Slicing.Cloud

/-!
# Two choices of repeating batch
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open Logic.Langlands NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : Model} {U : UFrame I}

lemma mean_echo (B : EchoBatch M J) (X : M.C) (i : I) :
    B.mean i (constant X i) =
      ∑ j, ((B.p i).w j : ℝ) * ∫ e, M.w.ev e X ∂B.law i j :=
  B.expectation i ((Mix.Palette.continuous_iff
    (fun z : Batch.Colors (replicate M J) i => M.w.ev z.2 X)).mpr fun _ => M.w.continuous X)

def pureBatch (M : Model) (I : Type) : EchoBatch M (fun _ : I => Unit) where
  p _ := { w := fun _ => 1, total := by simp }
  law _ _ := M.w.μ
  prob _ _ := M.w.prob
  extra _ _ := ∅

set_option backward.isDefEq.respectTransparency.types false in
theorem pure_reflects (M : Model) (U : UFrame I) : Reflects U (pureBatch M I) := by
  intro X
  refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
  symm
  change (pureBatch M I).mean i _ = _
  rw [mean_echo]
  simp [pureBatch, M.w.mean]

namespace Cloud

def mix (c : Cloud M.w.Ω) : Mix.Weights c.Drop where
  w j := ⟨c.weight j, c.nn j⟩
  total := by ext; erw [NNReal.coe_sum]; exact c.mass

variable (c : I → Cloud M.w.Ω)

def batch : EchoBatch M (fun i => (c i).Drop) where
  p i := (c i).mix
  law i j := Measure.dirac ((c i).loc j)
  prob i j := (inferInstance : IsProbabilityMeasure (Measure.dirac ((c i).loc j)))
  extra _ _ := ∅

lemma batch_mean (X : M.C) (i : I) :
    (batch c).mean i (constant X i) =
      ∑ j, (c i).weight j * M.w.ev ((c i).loc j) X := by
  rw [mean_echo]
  change (∑ j, (c i).weight j * ∫ e, M.w.ev e X ∂Measure.dirac ((c i).loc j)) = _
  simp only [integral_dirac]

end Cloud

/-- We can realize simultaneous preservation of mean lengths by
mixtures using point evaluations only. -/
theorem exists_reflects_points (M : Model) :
    ∃ (I : Type) (U : UFrame I), U.CI ∧ ∃ (J : I → Type) (_ : ∀ i, Fintype (J i))
      (B : EchoBatch M J), (∀ i j, B.extra i j = ∅) ∧ Reflects U B ∧ Points B := by
  obtain ⟨I,U,hU,c,hc⟩ := Cloud.simulate (fun (X : M.C) e => M.w.ev e X) (M.integrable)
  refine ⟨I,U,hU,_,_,Cloud.batch c,fun _ _ => rfl,?_,⟨fun i => (c i).loc, fun _ _ => rfl⟩⟩
  intro X
  rw [← M.w.mean]
  exact (hc X).congr' (.of_forall fun i => (Cloud.batch_mean c X i).symm)

end OAI.CategoryTheory.Langlands.Slicing
