module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Hook
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Lite
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Paying the hook
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch


open DG _root_.CategoryTheory LatticeModifications Sweep ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {X : RatSlot} {Y : Inn} {r : Schedule} {n : ℕ}
  {F : X.Coef ⥤ Y.slot.Act}

/-- If all pure coefficients land (up to iso) in the home, paying bounded
mass there, all coefficients land in the stand's expansion paying bounded
mass. No home closure or shift compatibility assumed. -/
lemma gives_of_pure (i : X.Q.IsIntegral) (tp : Y.TruePrice)
    (f : TriCat.Exact F)
    (bounded : ∃ m, ∀ v, X.Q.Icc 0 0 v →
      (Y.slot.P I).mass (F.obj v) ≤ m * X.Q.mass v)
    (lands : ∀ v, X.Q.Icc 0 0 v →
      ∃ w ∈ Y.home (r.G.label n), Nonempty (Y.enter.obj (F.obj v) ≅ w)) :
    Y.Gives r n F := by
  obtain ⟨m, bound⟩ := bounded
  let M := max m 1
  have b v : (Y.slot.P I).mass (F.obj v) ≤ M * X.Q.mass v :=
    (bounded_of_pure i f bound v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (X.Q.mass_nonneg v))
  refine ⟨M, le_max_right .., fun w => ⟨b w, ?_⟩⟩
  intro z η e g _ tiny
  rw [← mul_assoc]
  refine bounded_of_pure i (Q := g.Q)
    (f.comp ((tp I).exact.comp (DMap.exact g.G))) ?_ w
  intro v hv
  obtain ⟨u, hu, ⟨j⟩⟩ := lands v hv
  change g.Q.mass (g.G.obj (Y.enter.obj (F.obj v))) ≤ _
  rw [g.Q.mass_iso (g.G.h.mapIso j)]
  calc
    _ ≤ η * (Y.dial.price I).mass u := tiny ⟨hu, rfl⟩
    _ = η * (Y.slot.P I).mass (F.obj v) := by
      rw [← (Y.dial.price I).mass_iso j, (tp I).mass]
    _ ≤ η * M * X.Q.mass v := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (b v) e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
