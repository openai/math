module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Mosaic.Quilt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Runway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.MaskRect

/-!
# Critical rectangular mask
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad Lot
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable (M : ℕ) [NeZero M]

theorem get_maskRect (pack : Pack.Statement) (h : Excellent A w B E) :
    MaskRect A w B E M := by
  intro x y d ne ι κ _ _ p q a b hp xp hq yq wx wy _ wa pa _ wb qb H r hH hr z hz
  obtain ⟨L, rfl, rfl, pin, rfl, _, prop, apart, width⟩ :=
    runway ne ⟨pa, wa⟩ ⟨qb, wb⟩ (fun _ => id) (fun _ => id) wx wy
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have m : L.Mosaic A w (fun i => four (p i)) (fun j => four (q j)) := {
    toProper := prop
    fx := (show Fan p from ⟨hp, xp⟩).smul h4
    fy := (show Fan q from ⟨hq, yq⟩).smul h4
    pin := by rw [pin, four, Finset.smul_sum]
    width := by simp only [four, ← Finset.smul_sum]; exact width
    disj := by simp only [four, ← Finset.smul_sum]; exact apart
  }
  obtain ⟨out, hout, fit, hf⟩ := Mosaic.quilt pack h m hH hr z hz
  refine ⟨out, (Budget.mem_slot h.radial.closed).mp hout, fun i j => ?_, hf⟩
  have hi := fit i j
  simp only [four, portion_four] at hi
  rw [← neg_sub (z i j)]
  rw [← Budget.slot_add (E := E) h.radial.closed, ← Budget.slot_add (E := E) h.radial.closed]
  exact AddSubgroup.mem_sup.mpr (Submodule.mem_sup.mp (neg_mem hi))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
