module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.PatchLabel

/-!
# Descending a splitting
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Venue Label

/-- If two copies of a cut coincide the cut descends. -/
def Descends (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] : Prop :=
  ∀ (X S : C.Ob), 0 < X.rk → 0 < S.rk → ∀ A : C.Cut, A ≤ (X * S).full →
    (Slot.right (X * S) S).cut A = (Slot.mid X S S).cut A →
    A ∈ Set.range (Slot.right X S).cut

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [C.Complete] [VenueTask] {X S : C.Ob}
  {K : Type*} [MeasurableSpace K] [StandardBorelSpace K] [Group K]
  [MeasurableMul₂ K] [MeasurableInv K]

theorem descend_split (desc : Descends C) (hx : 0 < X.rk) (hs : 0 < S.rk)
    {L : Label (X * X).End K} {M : Label (X * S).End K}
    (h : ((Slot.amp X S).lab L).Splits M) :
    ∃ U : Label X.End K, L.Splits U := by
  obtain ⟨V, x, y, d⟩ := twoColors (p := 3) (q := 3) hx hs
  have := fin3
  have h₀ := h
  have h₁ := h
  rwₒ [Patch.splits (x := x 0 ⋈ y 0) (y := x 2 ⋈ y 2),
    ← Slot.comp_lab, Patch.amp] at h₀
  rwₒ [Patch.splits (x := x 0 ⋈ y 1) (y := x 2 ⋈ y 2),
    ← Slot.comp_lab, Patch.amp] at h₁
  have e : (Slot.right (X * S) S).lab M = (Slot.mid X S S).lab M := by
    apply (x 0 ⋈ y 0 ⋈ y 1).incl.lab_inj V.pos
    rwₒ [← Slot.comp_lab, ← Slot.comp_lab, Patch.right, Patch.mid]
    obtain ⟨J, e, f, g⟩ := h₀.inv_right
    exact g.symm.trans (h₁.inv_right.map_eq e f)
  obtain ⟨U, rfl⟩ := (Slot.right X S).exists_lab (by rw [Ob.rk_mul]; exact mul_pos hx hs) M
    (fun A _ => desc X S hx hs _ (M.cut_le_full A)
      (by rw [← Slot.cut_lab, ← Slot.cut_lab, e]))
  rwₒ [← Slot.comp_lab, ← Slot.comp_lab, Patch.right, Patch.right,
    ← Patch.splits] at h₀
  exact ⟨U, h₀⟩

end OAI.NumberTheory.BSD.RADCOM.Split
