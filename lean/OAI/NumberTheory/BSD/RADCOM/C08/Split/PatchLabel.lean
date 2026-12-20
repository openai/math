module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.LabelProd
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueTask
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Reindex

/-!
# Labels on patches
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Venue Label

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {ι : Type} {V : Venue C ι} {X Y Z : C.Ob}

/-- Two colors of disjoint patches. -/
theorem twoColors [C.ProductLength] [VenueTask] {p q : ℕ}
    (hx : 0 < X.rk) (hy : 0 < Y.rk) :
    ∃ (V : Venue C (Fin p ⊕ Fin q)) (x : Fin p → V.Patch X) (y : Fin q → V.Patch Y),
      (∀ i j, x i ♢ y j) ∧ (∀ i j, i ≠ j → x i ♢ x j) ∧ (∀ i j, i ≠ j → y i ♢ y j) := by
  obtain ⟨V, e⟩ := VenueTask.finite
    (Sum.elim (fun _ : Fin p => X) (fun _ : Fin q => Y))
    (by rintro (i|j); exact hx; exact hy)
  refine ⟨V, fun i => V.atOne _ (e (.inl i)), fun j => V.atOne _ (e (.inr j)),
    fun _ _ => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩
  all_goals apply apart_atOne; simp [*]

namespace Venue.Patch
variable {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z}


theorem last (d : x ♢ y) (e : x ♢ z) (f : y ♢ z) :
    (x ⋈ y ⋈ z).incl.comp (Slot.last X Y Z) = (y ⋈ z).incl := by
  rwₒ [Slot.last, ← Slot.comp_assoc, assoc', left]

variable [C.ProductLength] [C.Complete]
  {K : Type*} [MeasurableSpace K]

theorem commutes {K' : Type*} [MeasurableSpace K']
    (d : x ♢ y) (L : Label X.End K) (M : Label Y.End K') :
    (x.incl.lab L).Commutes (y.incl.lab M) := by
  rw [← right d, ← left d, Slot.comp_lab, Slot.comp_lab]
  exact Slot.lab_commutes _ (Slot.commute_lab L M)

variable [Group K] [MeasurableMul₂ K] [StandardBorelSpace K]

theorem triangle (d : x ♢ y) (e : x ♢ z) (f : y ♢ z)
    {L : Label (X * Y).End K} {M : Label (Y * Z).End K} {N : Label (X * Z).End K} :
    L.Triangle M N ↔
      IsProd ((x ⋈ y).incl.lab L) ((y ⋈ z).incl.lab M) ((x ⋈ z).incl.lab N) := by
  rwₒ [Slot.triangle, ← (x ⋈ y ⋈ z).incl.lab_prod_iff V.pos,
    ← Slot.comp_lab, ← Slot.comp_lab, ← Slot.comp_lab, right, last, mid]

theorem splits {y : V.Patch X} (d : x ♢ y)
    {L : Label (X * X).End K} {M : Label X.End K} :
    L.Splits M ↔ IsProd (x.incl.lab M) ((x ⋈ y).incl.lab L) (y.incl.lab M) := by

  rwₒ [Slot.splits, ← (x ⋈ y).incl.lab_prod_iff V.pos,
    ← Slot.comp_lab, ← Slot.comp_lab, right, left]

end Venue.Patch

/-- Handful of index inequalities; have this locally for wt. -/
theorem fin3 : (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide

variable [C.ProductLength] [C.Complete] [VenueTask]
  {K : Type*} [MeasurableSpace K] [Group K] [MeasurableMul₂ K] [StandardBorelSpace K]

theorem amp_cocycle (hx : 0 < X.rk) (hy : 0 < Y.rk)
    {L : Label (X * X).End K} (h : L.IsCocycle) :
    ((Slot.amp X Y).lab L).IsCocycle := by
  obtain ⟨V, x, y, d⟩ := twoColors (p := 3) (q := 3) hx hy
  have := fin3
  rwₒ [IsCocycle, Patch.triangle (x := x 0 ⋈ y 0) (y := x 1 ⋈ y 1) (z := x 2 ⋈ y 2),
    ← Slot.comp_lab, ← Slot.comp_lab, ← Slot.comp_lab, Patch.amp, Patch.amp, Patch.amp,
    ← Patch.triangle]
  exact h

end OAI.NumberTheory.BSD.RADCOM.Split
