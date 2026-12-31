module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rail

/-!
# Arrays of rails
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Digit Measurements
variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]

lemma imageAt_le (rs : List (Row p D)) (t) : imageAt rs t ≤ std p _ := by
  rw [imageAt,Sweep.field_eq]
  exact inf_le_left

lemma imageAt_zero (rs : List (Row p D)) : imageAt rs 0 = std p _ := by
  have ⟨h,k⟩ := between_std_iff.mp (imageAt_between rs (t := 0) le_rfl)
  rw [shift_zero] at h
  exact k.antisymm h

lemma shift_image (rs : List (Row p D)) {s t r : ℝ} (hr : 0 ≤ r) (h : t ≤ r+s) :
    shift r (imageAt rs s) ≤ imageAt rs t := by
  rw [imageAt,imageAt,Sweep.field_eq,Sweep.field_eq]
  refine le_inf ((shift_le hr).trans inf_le_left)
    (le_iInf₂ fun b hb => le_inf ((shift_le hr).trans inf_le_left) ?_)
  apply le_trans (shift_mono (inf_le_right.trans (iInf₂_le b hb)))
  rw [Row.lat]
  apply le_trans (shift_mono inf_le_right)
  rw [← comap_shift]
  exact Submodule.comap_mono ((shift_shift_le ..).trans (shift_anti h))

set_option backward.isDefEq.respectTransparency.types false in
lemma mem_image (rs : List (Row p D)) (x : DA p D) (t : ℝ) :
    inc p _ x ∈ imageAt rs t ↔
    ∀ b ∈ rs, inc p _ (b.f x) ∈ shift t (std p _) := by
  rw [imageAt,Sweep.field_eq]
  simp [Row.lat,Sweep.focus, show inc p _ x ∈ std p _ from ⟨_,rfl⟩]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  erw [locMap_inc]; rfl


private lemma flatten {I X Y : Type} [Fintype I] (f : I → X → Y) (rs : List X) (P : Y → Prop) :
    (∀ y ∈ Finset.univ.toList.flatMap (fun i => rs.map (f i)), P y) ↔
      ∀ i, ∀ x ∈ rs, P (f i x) := by
  simp; grind

lemma array (rs : List (Row p D)) (I : Type) [Fintype I] :
    ∃ bs : List (Row p (I → D)), ∀ (x : DA p (I → D)) t,
      inc p _ x ∈ imageAt bs t ↔
      ∀ i, inc p _ (DA.map p (Pi.evalAddMonoidHom _ i) x) ∈ imageAt rs t := by
  let f (i : I) (b : Row p D) : Row p (I → D) :=
    ⟨b.k,b.f.comp (DA.map p (Pi.evalAddMonoidHom _ i)),b.depth⟩
  refine ⟨Finset.univ.toList.flatMap (fun i => rs.map (f i)),fun x t => ?_⟩
  simp only [mem_image,flatten]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
