module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Value

/-!
Corollary X:exact for coarse readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']


open Assembly Model _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls}
variable {z ℓ q : Plane} {c b d R : ℝ}

def contour (M : Model D.rawData) (a : Apt N) (w : World D) (X : Raw p Ls)
    (z : Plane) : EReal :=
  ⨅ (q : Plane) (_ : q ≠ 0),
    id (α := EReal) (WithBot.some (level a (M.val w 0 X) q)) - ↑⟪z,q⟫

lemma le_contour : ↑b ≤ contour M a w X z ↔ Clear M a w X z b := by
  simp only [contour,le_iInf_iff]
  refine forall₂_congr fun q _ => ?_
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    add_comm,← EReal.coe_add]
  exact WithBot.coe_le_coe

variable [Engine] [Nontrivial N] [Good M]
variable [Bose.SlabAPI]

theorem exact_value (M : Model D.rawData) [Good M]
    (hx : w.Compact X) (a : Apt N) (z : Plane) :
    value w (a.site z) X = min (cusp M a w X 0) (contour M a w X z) := by
  rw [cusp_eq 0 z]
  apply le_antisymm
  · refine iSup₂_le fun b h => ?_
    let r : Radius := ⟨1,one_pos⟩
    obtain ⟨g,k⟩ := (coarse_factor (M := M) hx (box_central r) (box_band _)).mp h
    exact le_min k.le_cusp (le_contour.mpr g)
  · by_contra! e
    obtain ⟨b,l,h⟩ := EReal.exists_between_coe_real e
    obtain ⟨k,g⟩ := lt_min_iff.mp h
    obtain ⟨r,k⟩ := lt_iSup_iff.mp k
    obtain ⟨_,k⟩ := lt_iSup_iff.mp k
    obtain ⟨⟨_,hv,_,j,s⟩,k⟩ := lt_iSup_iff.mp k
    exact l.not_ge (((coarse_factor hx (box_central r) (box_band _)).mpr
      ⟨le_contour.mp g.le,_,hv,_,j,s.mono (EReal.coe_le_coe_iff.mp k.le)⟩).le_value)

lemma cusp_ne_bot (hx : w.Compact X) : cusp M a w X z ≠ ⊥ := by
  obtain ⟨b,g⟩ := exists_grade (M.val w 0 X)
  have h : ↑b ≤ value w (a.site 0) X :=
    (coarse_posted (M := M) hx (fun q => by simpa [eval] using level_base g a q)).le_value
  rw [exact_value M hx] at h
  rw [cusp_eq z 0]
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_min_iff.mp h).1

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
