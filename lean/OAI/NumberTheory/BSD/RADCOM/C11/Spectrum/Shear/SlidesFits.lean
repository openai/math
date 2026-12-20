module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Slide
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Fits
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.FitsAmple

/-!
# Pure sandwiches from shear expansion

Linear twist errors are squeezed into (copies of) twists by
box powers, hence by pure words in the sliding basis.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open CategoryTheory AG C11EC

variable {I : Type}

namespace BiDir
variable (B : BiDir)

def back : mp (I × Fin 2) ⟶ mp (I × Fin 2) :=
  axes fun ij => if ij.2 = 0 then pick (fun _ => B.p) ≫ axis ij.1
    else pick (fun _ => B.r) ≫ axis ij.1

lemma back_subst : B.back ≫ B.subst = 𝟙 (mp (I × Fin 2)) := by
  apply axes_ext; rintro ⟨i,j⟩
  rw [Category.assoc, Category.id_comp, subst_axis]
  simp only [Space.Hom.comp_add, Space.Hom.comp_zsmul, back, axes_axis, ↓reduceIte,
    one_ne_zero, pick_axis, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul, B.zw_pr, B.zw_pr]
  fin_cases j <;> simp

variable [Fintype I]

lemma axisLine_back (T : MonoWord I) :
    (axisLine T).pull B.back = onlyLine B.p T := by
  change ((monoLine T).pull (rename (fun i => (i,0)))).pull B.back = _
  rw [← Line.pull_comp]
  have : B.back ≫ rename (fun i : I => (i,0)) = pick (fun _ => B.p) := by
    apply axes_ext
    simp [back]
  rw [this]
  rfl

end BiDir

variable [Fintype I]

private lemma box_word :
    ∃ T : MonoWord I, monoLine T = boxL axis := by
  classical
  refine ⟨2 • ∑ i : I, FreeAbelianGroup.of (Pi.single i 1), ?_⟩
  rw [map_nsmul, map_sum, boxL_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [monoLine_of, markG_apply, Finset.sum_eq_single i] <;> simp
  intro b hb
  simp [hb]

lemma BiDir.box_back (B : BiDir) (T : MonoWord I) (hT : monoLine T = boxL axis) :
    (boxL axis).pull B.back = B.pureLine T T := by
  change _ = (monoLine T).pull (pick (fun _ => B.p)) + (monoLine T).pull (pick (fun _ => B.r))
  rw [hT, pull_boxL, pull_boxL, pull_boxL]
  simp [boxL, Fintype.sum_prod_type, Fin.sum_univ_two, BiDir.back, Finset.sum_add_distrib]

def BiDir.band (B : BiDir) (D : ℤ) (T R : MonoWord I) (n : ℕ) :
    Line (mp (I × Fin 2)) :=
  (B.slide (n * D)).pureLine (n • R + n^2 • T) (n • R)

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {U : Bundle (mp (I × Fin 2)) κ} {B : BiDir} {D : ℤ} {T : MonoWord I}

theorem Slides.fits [AmpleFacts] (h : Slides U B D T) :
    ∃ R, ∀ n : ℕ, 1 ≤ n → U.Fits (B.band D T (-R) n) (B.band D T R n) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨a,ha⟩ := fits_twists_box (U.pull B.subst) F
  obtain ⟨A,hA⟩ := box_word (I := I)
  refine ⟨a • A, fun n hn => ?_⟩
  obtain ⟨f,hf,ef⟩ := hF n
  rw [← Nat.cast_pow, natCast_zsmul, natCast_zsmul, ← Bundle.twist_twist] at hf
  have z := (((ha n hn).twist (n^2 • axisLine T)).of_unit hf ef).pull
    (B.slide (n * D)).back
  rw [← bundle_pull_comp, BiDir.back_subst, show U.pull (𝟙 _) = U from rfl] at z
  simp only [Line.pull_add, Line.pull_neg, Line.pull_nsmul, BiDir.box_back _ _ hA,
    BiDir.axisLine_back] at z
  convert z using 1 <;>
    simp only [BiDir.band, BiDir.pureLine, map_add, map_nsmul, map_neg,
      smul_add, smul_neg] <;> abel

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
