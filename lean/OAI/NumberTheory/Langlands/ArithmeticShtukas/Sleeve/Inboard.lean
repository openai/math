module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Hook
import OAI.NumberTheory.Langlands.Price.Display

/-! L within the expansion of a home. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open ArithmeticGeometry.Langlands

open LatticeModifications.Sweep _root_.CategoryTheory UpperHalfPlane

/-- The inboard condition is on *full* dial. -/
def Inboard {C : TriCat.{0}} (Q : Price C) {Y : Dial} (home : Set Y.C.Obj)
    (F : C ⥤ Y.C.Obj) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ w,
      (Y.price I).mass (F.obj w) ≤ M * Q.mass w ∧
      (Homes home).expand (F.obj w) (M * Q.mass w)

lemma Inboard.gives {Y : Inn} {r : Schedule} {n} (tp : Y.TruePrice)
    {X : Slot.RatSlot} {F : X.Coef ⥤ Y.dial.C.Obj} {L : X.Coef ⥤ Y.slot.Act}
    (h : Inboard X.Q (Y.home (r.G.label n)) F)
    (lift : ∀ w, Nonempty (Y.enter.obj (L.obj w) ≅ F.obj w)) :
    Y.Gives r n (X := X) L := by
  obtain ⟨M, hM, h⟩ := h
  refine ⟨M, hM, fun w => ?_⟩
  obtain ⟨e⟩ := lift w
  obtain ⟨a, b⟩ := h w
  refine ⟨?_, Stand.expand_mono b e.symm le_rfl⟩
  rw [← (tp I).mass, (Y.dial.price I).mass_iso e]
  exact a
