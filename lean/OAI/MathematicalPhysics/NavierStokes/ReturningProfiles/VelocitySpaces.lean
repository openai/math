module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.OrthogonalTransformations
public import OAI.Analysis.Fourier.WeightedSobolev.Definition
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Equation
import Mathlib.MeasureTheory.Measure.SeparableMeasure


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open _root_.MeasureTheory
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob
open scoped ContDiff ENNReal BoundedContinuousFunction

/-- The divergence-free subspace of H³. -/
noncomputable def Hsub : Submodule ℝ (Sobolev 3 R3) where
  carrier := {f | HartleySpace.leray f = f}
  add_mem' := by simp only [Set.mem_ofPred_eq]; intros; simp [*]
  zero_mem' := by simp
  smul_mem' := by simp only [Set.mem_ofPred_eq]; intros; simp [*]

/-- H³ solenoidal velocity fields. -/
abbrev H := ↥Hsub

scoped instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The divergence-free subspace of L⁴. (Solenoidality itself is linear
and closed here; the definition postpones that proof.) -/
def Esub : Submodule ℝ (Leb 4 R3) :=
  (Submodule.span ℝ {f : Leb 4 R3 | Solenoidal f}).topologicalClosure

/-- L⁴ solenoidal velocity fields. -/
abbrev E := ↥Esub

/-- L² momentum fluxes. -/
abbrev Tensor2 := Leb 2 (Mat 3 3 ℝ)

namespace FastSpace

-- Optional: open scoped FastNormed FastVector FastLp FastSob FastSpace
fast_space ℝ H
fast_space ℝ E
fast_space ℝ Tensor2

end FastSpace

open scoped FastSpace

theorem isClosed_Hsub : IsClosed (Hsub : Set (Sobolev 3 R3)) :=
  isClosed_eq HartleySpace.leray.continuous continuous_id

instance : CompleteSpace H := isClosed_Hsub.completeSpace_coe

instance : SecondCountableTopology H := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Sobolev 3 R3) :=
    (HartleySpace.coeffLIE ℝ).toHomeomorph.secondCountableTopology
  infer_instance

theorem isClosed_Esub : IsClosed (Esub : Set (Leb 4 R3)) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace E := isClosed_Esub.completeSpace_coe

instance : SecondCountableTopology E := by
  have : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

/-- Smooth compactly supported (solenoidal). -/
def H.IsTest (f : H) : Prop :=
  ContDiff ℝ ∞ f.val ∧ HasCompactSupport (f.val : R3 → R3)

/-! ## Operators

Not exposing some choice-based definitions, to limit unfolding costs.
-/

/-- The preferred representative if bounded continuous. -/
@[no_expose]
def E.bcf (f : E) : R3 →ᵇ R3 := contRep f.val

theorem E.bcf_eq_contRep (f : E) : f.bcf = contRep f.val := by rw [E.bcf]

/-- Inclusion H³ → L⁴. -/
@[no_expose]
def incl : H →L[ℝ] E :=
  HartleySpace.realizing fun L => ∀ f, (L f).val =ᵐ[volume] f.val

/-- Similarity action. -/
@[no_expose]
def Sim3.action (p : Sim3) : E →L[ℝ] E :=
  HartleySpace.realizing fun L => ∀ f, (L f).val =ᵐ[volume] p.act f.val

/-- Dilation with velocity scaling (`D_r`, use with `0 < r`). -/
def dilate (r : ℝ) : E →L[ℝ] E :=
  Sim3.action (r, 1, 0)

/-- Plus convention (`τ_{-z}`). -/
def translate (z : R3) : E →L[ℝ] E :=
  Sim3.action (1, 1, z)

/-- Orthogonal action. -/
def rotate (Q : O3) : E →L[ℝ] E :=
  Sim3.action (1, Q, 0)

/-- Heat semigroup (`t ≥ 0`). -/
@[no_expose]
def heatE (t : ℝ) : E →L[ℝ] E :=
  HartleySpace.realizing fun L => ∀ f, (L f).val = heatLp 4 4 t f.val

/-- Heat × Leray × divergence (`t > 0`). -/
@[no_expose]
def stokesE (t : ℝ) : Tensor2 →L[ℝ] E :=
  HartleySpace.realizing fun L => ∀ f, (L f).val = stokesLp 2 4 t f

/-- Pointwise outer product. -/
def outerE : E →L[ℝ] E →L[ℝ] Tensor2 :=
  (outerLp 4 4 2 ℝ).bilinearComp Esub.subtypeL Esub.subtypeL

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
