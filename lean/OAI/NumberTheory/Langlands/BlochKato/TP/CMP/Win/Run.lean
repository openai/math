module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Fan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Interpreting a window as a seam

Window at a leaf is in leaf units and its argument is leaf time minus
root time. Thus in the frame the cut is `seam leaf root (Win.run K w)`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win

open Studio _root_.MeasureTheory
open scoped ContDiff

variable (K : Type) [Group K] [TopologicalSpace K]

def run (w : Win) : Seam K := by
  let f (t : ℝ) := Real.exp (t / 2) * w t
  have r : Rapid (cone 4) f := Rapid.compact
    (ContDiff.mul (by fun_prop) w.smooth) (cone_cont _) (w.compact.mul_left)
  exact ⟨fun z => w z.1.toAdd, ⟨coarse K, fun _ _ _ _ => rfl⟩, fun j =>
    let ⟨C,h⟩ := r j; ⟨C, fun _ => h⟩⟩

@[simp] lemma run_apply (w : Win) (z : TimeGroup K) :
    w.run K z = w z.1.toAdd := rfl

lemma run_nonneg (w : Win) : 0 ≤ w.run K := fun _ => w.nonneg _
lemma run_mono : Monotone (run K) := fun _ _ h _ => h _
@[simp] lemma run_zero : run K 0 = 0 := rfl
@[simp] lemma run_add (w v) : run K (w + v) = run K w + run K v := rfl

variable [CompactSpace K]

lemma run_compact (w : Win) : HasCompactSupport (w.run K) := by
  obtain ⟨C,h⟩ := w.compact.exists_bound_of_continuousOn continuousOn_id
  exact Seam.InBox.compact (T := C) (fun _ hx => h _ (subset_tsupport _ hx))

variable [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]

@[simp] lemma run_mass (w : Win) : (w.run K).mass = w.mass := by
  have h : MeasurePreserving (fun z => z.1.toAdd) (TimeGroup.kappa K) volume :=
    TimeGroup.preserving_toAdd.comp measurePreserving_fst
  unfold mass
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    w.smooth.continuous.aestronglyMeasurable]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win
