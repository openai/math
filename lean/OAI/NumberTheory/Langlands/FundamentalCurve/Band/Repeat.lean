module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Scalar

import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-! Repeat scalar profiles upstairs. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory Filter Set Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

lemma onto₁ {G : Type} [Group G] [TopologicalSpace G] :
    Function.Surjective (1 : G →ₜ* Unit) := fun _ => ⟨1, rfl⟩

lemma mass_repeat (P : Scalar) : (P.pull (1 : G →ₜ* Unit)).mass = P.mass :=
  P.mass_pull _ onto₁

lemma mp_repeat : MeasurePreserving (fun z => z.1.toAdd) (kappa G) volume :=
  preserving_toAdd.comp measurePreserving_fst

lemma repeat_apply (P : Scalar) (z : TimeGroup G) : P.pull 1 z = τ P z.1.toAdd := rfl

lemma integral_repeat {f : TimeGroup Unit → ℝ} (hf : Measurable f) :
    (∫ z, f (TimeGroup.map (1 : G →ₜ* Unit) z) ∂kappa G) = ∫ z, f z ∂kappa Unit := by
  have h := kappa_preserving (1 : G →ₜ* Unit) onto₁
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

lemma dist_repeat (P Q : Scalar) :
    dist (P.pull (1 : G →ₜ* Unit)) (Q.pull 1) = dist P Q := by
  rw [Profile.dist_eq, Profile.dist_eq]
  exact integral_repeat ((P.measurable.sub Q.measurable).norm)

lemma interaction_repeat (P Q : Scalar) (z : TimeGroup G) :
    (Q.pull 1).interaction (P.pull 1) z =
      Q.interaction P (TimeGroup.map 1 z) := by
  have h := (Q.measurable.mul continuous_scale.measurable).mul
    (P.measurable.comp (measurable_id.mul_const (TimeGroup.map 1 z)))
  exact integral_repeat (G := G) h

lemma mask_sup (P : Scalar) {s : Set ℝ} (hs : MeasurableSet s) :
    mask P hs ⊔ mask P hs.compl = P := by
  apply τ_ext
  intro a
  change max (τ (mask _ _) a) (τ (mask _ _) a) = _
  rw [τ_mask, τ_mask]
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, indicator_of_notMem (show a ∉ sᶜ by simpa using ha)]
    exact max_eq_left (τ_nn ..)
  · rw [indicator_of_notMem ha, indicator_of_mem (mem_compl ha)]
    exact max_eq_right (τ_nn ..)

lemma mask_inf (P : Scalar) {s : Set ℝ} (hs : MeasurableSet s) :
    mask P hs ⊓ mask P hs.compl = 0 := by
  apply τ_ext
  intro a
  change min (τ (mask _ _) a) (τ (mask _ _) a) = 0
  rw [τ_mask, τ_mask]
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, indicator_of_notMem (show a ∉ sᶜ by simpa using ha)]
    exact min_eq_right (τ_nn ..)
  · rw [indicator_of_notMem ha, indicator_of_mem (mem_compl ha)]
    exact min_eq_left (τ_nn ..)

lemma mask_le (P : Scalar) {s : Set ℝ} (hs : MeasurableSet s) : mask P hs ≤ P :=
  le_sup_left.trans (mask_sup P hs).le

lemma mask_add (P : Scalar) {s : Set ℝ} (hs : MeasurableSet s) :
    P.mass = (mask P hs).mass + (mask P hs.compl).mass := by
  rw [mass_mask, mass_mask, mass_real, integral_add_compl hs (τ_int P)]

lemma mask_interaction (P Q : Scalar) {s : Set ℝ} (hs : MeasurableSet s) :
    Q.interaction P 1 =
      (mask Q hs).interaction (mask P hs) 1 +
      (mask Q hs.compl).interaction (mask P hs.compl) 1 := by
  unfold Profile.interaction
  rw [← integral_add (Profile.integrable_interaction_row ..)
    (Profile.integrable_interaction_row ..)]
  congr 1; ext z
  obtain ⟨a,rfl⟩ := atTime_onto z
  rw [mul_one]
  change τ Q a * _ * τ P a =
    τ (mask Q hs) a * _ * τ (mask P hs) a +
    τ (mask Q hs.compl) a * _ * τ (mask P hs.compl) a
  simp only [τ_mask, indicator]
  by_cases ha : a ∈ s <;> simp [ha]

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
