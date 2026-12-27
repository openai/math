module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap

/-!
# Reduction defects

Composition estimates and two ways to read how much of the
degree increase has been captured at a depth.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.H.Depth
open SharedCat

variable {A : Arith} {X Y Z : A.C}

variable (d : Depth A)

theorem defect_comp_bound (f : X ⟶ Y) (g : Y ⟶ Z) :
    d.defect (f ≫ g) ≤ d.defect f + d.defect g := by
  rw [add_comm, defect_eq _ f, defect, defect]
  simp only [redMap_comp, Subobject.kernel_comp]
  rw [size_eq_subdeg, subdeg_pull, ← size_eq_subdeg]
  exact add_le_add (size_mono inf_le_right) le_rfl

theorem defect_eq_zero_mono (f : X ⟶ Y) :
    d.defect f = 0 ↔ Mono (d.redMap f) := by
  rw [defect, size_eq_zero, Subobject.kernel_eq_bot_iff]

theorem defect_id_zero (X : A.C) : d.defect (𝟙 X) = 0 := by
  rw [defect_eq_zero_mono, redMap_id]
  infer_instance

section
variable [Bundle X] [Bundle Y] [Bundle Z]

theorem iso_of_defect_nonpos (f : X ⟶ Y) (hm : mass X = mass Y) (h : d.defect f ≤ 0) :
    IsIso (d.redMap f) := by
  have := (d.defect_eq_zero_mono f).mp (h.antisymm (d.defect_nonneg f))
  exact isIso_of_mono_of_deg_le _
    ((mass_eq_zero.mpr inferInstance).trans (mass_eq_zero.mpr inferInstance).symm)
    (by rw [deg_red, deg_red, hm])

theorem defect_le_pair (f : X ⟶ Y) (g : Y ⟶ Z) (hm : mass X = mass Y) (hn : mass Y = mass Z) :
    d.defect g ≤ d.defect (f ≫ g) := by
  rw [defect_eq_colen _ _ hn, defect_eq_colen _ _ (hm.trans hn), redMap_comp, Subobject.image_comp]
  exact colen_anti (Subobject.push_le_image ..)

theorem defect_slide {W : A.C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ W} {g' : W ⟶ Z}
    (eq : f ≫ g = f' ≫ g') (hm : mass X = mass Y) (hn : mass Y = mass Z) :
    d.defect g ≤ d.defect f' + d.defect g' := by
  refine (d.defect_le_pair f g hm hn).trans ?_
  rw [eq]
  exact d.defect_comp_bound ..

variable (f : X ⟶ Y)

theorem defect_as_gap (hm : mass X = mass Y) :
    d.defect f = d.gap ⊤ (imageSubobject f) := by
  rw [gap_cokernel, defect_eq, kernel_eq_cokernel _ _ hm]

end

section
variable (f : X ⟶ Y) [IsIso (A.η.map f)] [Bundle X]

omit [Bundle X] in
private theorem lift_image_iso :
    liftCut (imageSubobject f) = ⊤ := by
  rw [liftCut_image, Subobject.image_eq_top_iff]
  infer_instance

include f

omit [Bundle X] in
private theorem mass_iso' : mass X = mass Y :=
  len_iso (asIso (A.η.map f))

private theorem subdeg_image_iso : subdeg (imageSubobject f) = deg X := by
  have : Mono f := (mono_generic_iff f).mp inferInstance
  rw [← Subobject.push_top, subdeg_push_mono, subdeg_top]

theorem gap_image_gen_iso :
    GapLE ⊤ (imageSubobject f) (deg Y - deg X) := by
  refine ⟨by rw [lift_image_iso]; exact le_top, ?_⟩
  rw [dgap, top_sup_eq, subdeg_top, subdeg_image_iso]

/-- Capturing all but ε of the degree. -/
theorem gapLE_down_image_iff [Bundle Y] {ε : ℝ} :
    GapLE (d.down Y) (imageSubobject f) ε ↔ deg Y - deg X ≤ d.defect f + ε := by
  rw [gapLE_iff (by rw [lift_image_iso]; exact le_top), dgap, subdeg_image_iso,
    defect_as_gap _ _ (mass_iso' f), gap_eq, top_inf_eq, subdeg_top]
  constructor <;> intro <;> linarith

end

private theorem gap_top_zero_add (e : Depth A) (S : Subobject X)
    (hd : d.gap ⊤ S = 0) (he : e.gap ⊤ S = 0) :
    (d+e).gap ⊤ S = 0 := by
  rw [gap_eq_zero] at *
  rw [add_down]
  refine he.trans (sup_le ?_ le_sup_right)
  rw [← onSub_top]
  refine (e.onSub_mono hd).trans ?_
  rw [onSub_sup]
  exact sup_le_sup le_rfl (e.onSub_le _)

theorem defect_zero_shift [Bundle X] [Bundle Y] (f : X ⟶ Y) (hm : mass X = mass Y)
    (σ : Shift A) {s : ℝ} (hs : 0 < s) (h : (σ s).defect f = 0) (t : ℝ) :
    (σ t).defect f = 0 := by
  obtain ⟨n,hn⟩ := Archimedean.arch t hs
  rw [defect_as_gap _ _ hm] at *
  refine le_antisymm ((gap_mono _ _ (σ.monotone hn)).trans_eq ?_) (gap_nonneg ..)
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, σ.map_add (nsmul_nonneg hs.le _) hs.le]
    exact gap_top_zero_add _ _ _ ih h

end BSD.P2.H.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
