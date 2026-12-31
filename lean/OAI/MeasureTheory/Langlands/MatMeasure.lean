module

public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Product measure on matrices
-/

@[expose] public noncomputable section

namespace OAI.MeasureTheory.Langlands

open Matrix _root_.MeasureTheory

variable (ι κ : Type*) [Fintype ι] [Fintype κ] {R : Type*} [MeasurableSpace R]

/-- Product measure on matrices (iterated product over rows). -/
def matMeasure (μ : Measure R) : Measure (Matrix ι κ R) :=
  Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ

variable (μ : Measure R) [SigmaFinite μ]

instance : SigmaFinite (matMeasure ι κ μ) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ))

instance [AddGroup R] [TopologicalSpace R] [MeasurableAdd R] [μ.IsAddHaarMeasure] :
    (matMeasure ι κ μ).IsAddHaarMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ))

lemma measurePreserving_uncurry (ν : ι × κ → Measure R) [∀ p, SigmaFinite (ν p)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ R).symm
      (Measure.pi fun i => Measure.pi fun j => ν (i, j)) (Measure.pi ν) := by
  let e := (MeasurableEquiv.curry ι κ R).symm
  refine ⟨e.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have h : e ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi fun j => s (i, j)) := by
    ext
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall]
    rfl
  rw [e.map_apply, h, Measure.pi_pi, Fintype.prod_prod_type]
  simp_rw [Measure.pi_pi]

/-- Matrices as functions of a pair. -/
def matUncurry (R : Type*) [MeasurableSpace R] : Matrix ι κ R ≃ᵐ (ι × κ → R) :=
  (MeasurableEquiv.curry ι κ R).symm

lemma measurePreserving_matUncurry :
    MeasurePreserving (matUncurry ι κ R) (matMeasure ι κ μ) (Measure.pi fun _ => μ) :=
  measurePreserving_uncurry ι κ (fun _ => μ)

lemma measurePreserving_matTranspose :
    MeasurePreserving Matrix.transpose (matMeasure ι κ μ) (matMeasure κ ι μ) :=
  (measurePreserving_matUncurry κ ι μ).symm _ |>.comp <|
    (measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) (Equiv.prodComm ι κ)
      (MeasurableEquiv.refl R) (fun _ => MeasurePreserving.id _)).comp
      (measurePreserving_matUncurry ι κ μ)

end OAI.MeasureTheory.Langlands
