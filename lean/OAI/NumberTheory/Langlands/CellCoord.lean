module

public import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Coordinates on cells by FB rows

In a scalar local model, every positive-rank object admits such
coordinates. Based change by the chart isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac NNReal
open LForm

universe u v
section
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}

local notation "S" => FB.system C

namespace LForm

/-- Row coordinates. -/
structure Coord (L : LForm P) (A : Row (FB C)) extends Chart L A.obj

def baseCoord (A : Row (FB C)) : Coord (base A.obj) A := ⟨baseChart A.obj⟩

theorem exists_coord [Subsingleton (Eval C)] (L : LForm P) (h : 0 < len (FG C) P) :
    ∃ A, Nonempty (Coord L A) := by
  rw [← (len (FG C)).iso L.chart.iso, len_gen] at h
  exact ⟨(FB.active_of_pos h).row, ⟨⟨L.chart⟩⟩⟩

omit [LocalCore C] [SemTensor C] [TailTensor C] in
theorem cell_subsingleton (L : LForm P) (h : ¬0 < len (FG C) P) : Subsingleton (Cell L) :=
  BT.subsingleton_of_mass_eq_zero _ (by
    rw [mass_cell]
    exact le_antisymm (not_lt.mp h) ((len (FG C)).nonneg P))

namespace Coord

open Geometry.Langlands

variable (a : Coord L A)

include a in
theorem len_eq_dim : len (FG C) P = A.dim := by
  rw [← (len (FG C)).iso a.iso, len_gen]
  rfl

private theorem zero_eq :
    CForm.reframe a.iso (Finish.mk (base A.obj)) = Finish.mk L := by
  rw [CForm.reframe_eq, CForm.integral_mk, CForm.integral_mk]
  exact ⟨a.integral_hom, a.integral_inv⟩

def frame : Cell (base A.obj) ≃o Cell L where
  toFun x := ⟨CForm.reframe a.iso x.val, by
    rw [← a.zero_eq]
    exact (CForm.lip_reframe _).same x.same⟩
  invFun y := ⟨CForm.reframe a.iso.symm y.val, by
    have e := (CForm.lip_reframe a.iso.symm).same y.same
    simp only [← a.zero_eq, CForm.reframe_symm] at e
    exact e⟩
  left_inv x := EBT.Cell.ext (CForm.reframe_symm ..)
  right_inv y := EBT.Cell.ext (CForm.reframe_symm a.iso.symm _)
  map_rel_iff' := CForm.reframe_le_reframe a.iso

variable [LMS.CompletionTheory.{u}]

def place : S A ≃o Cell L := A.asCellOrder.trans a.frame

theorem val_place (x : S A) :
    (a.place x).val = CForm.reframe a.iso (A.asCell x).val := rfl

@[simp] theorem place_zero : a.place 0 = 0 := by
  apply EBT.Cell.ext
  rw [val_place, A.asCell_zero]
  exact a.zero_eq

theorem place_shift (x : S A) (t : ℝ) :
    a.place (BT.shift x t) = BT.shift (a.place x) t := by
  apply EBT.Cell.ext
  rw [val_place, A.asCell_shift]
  exact CForm.reframe_eshift ..

theorem gap_place (x y : S A) :
    gap (a.place x) (a.place y) = A.dim * gap x y := by
  rw [← A.gap_asCell, EBT.Cell.gap_eq, EBT.Cell.gap_eq, val_place, val_place, CForm.egap_reframe]

theorem rk_place (x : S A) : rk (a.place x) = A.dim * rk x := by
  have h := EBT.Cell.gap_sub_gap (a.place x) (a.place 0)
  rw [gap_place, gap_place, gap, gap, inf_comm, place_zero, EBT.Cell.rk_zero, LMS.rk_zero] at h
  linarith

theorem dist_place (x y : S A) :
    dist (a.place x) (a.place y) = √(A.dim) * dist x y := by
  rw [← A.dist_asCell, dist_eq_d₂, dist_eq_d₂]
  simp only [d₂, ← place_shift, ← A.asCell_shift, gap_place, A.gap_asCell]

theorem lip_place : LipschitzWith (Real.toNNReal √(A.dim)) a.place :=
  LipschitzWith.of_dist_le_mul fun x y => by simp [dist_place, Real.sqrt_nonneg]

theorem lip_symm_place : LipschitzWith (Real.toNNReal √(A.dim))⁻¹ a.place.symm :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      le_inv_mul_iff₀ (Real.sqrt_pos.mpr A.dim_pos), ← a.dist_place]
    simp

private theorem place_comparison {x y p : S A} {t}
    (h : IsComparisonPoint x y t p) :
    IsComparisonPoint (a.place x) (a.place y) t (a.place p) := by
  rintro z
  obtain ⟨z,rfl⟩ := a.place.surjective z
  simp only [dist_place, mul_pow]
  linear_combination (√(A.dim)) ^ 2 * h z

include a in
theorem cat : CAT0 (Cell L) where
  comparison x y t h k := by
    obtain ⟨x,rfl⟩ := a.place.surjective x
    obtain ⟨y,rfl⟩ := a.place.surjective y
    exact ⟨_, a.place_comparison (comparison_interp x y h k)⟩

theorem place_interp (x y : S A) (t : ℝ) :
    a.place (interp x y t) = interp (a.place x) (a.place y) t := by
  have h := le_max_left 0 (min t 1)
  have k : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right ..)
  have := a.cat
  simpa only [interp_clamp] using (a.place_comparison (comparison_interp x y h k)).eq h k

end Coord

theorem place_baseCoord [LMS.CompletionTheory.{u}] (A : Row (FB C)) (x : S A) :
    (baseCoord A).place x = A.asCell x := by
  apply EBT.Cell.ext
  rw [Coord.val_place, CForm.reframe_eq]
  exact ⟨(CForm.integral_aid ..).mpr le_rfl, (CForm.integral_aid ..).mpr le_rfl⟩

namespace Cell

omit [LocalCore C] [SemTensor C] [TailTensor C]

theorem lip_project {p : Mor P Q} (hp : p.Epic) :
    LipschitzWith 1 (project (L := L) hp) :=
  LipschitzWith.of_dist_le_mul (by simpa using dist_project (L := L) hp)

theorem lip_restrict {i : Mor P Q} (hi : i.Monic) :
    LipschitzWith 1 (restrict (L := M) hi) :=
  LipschitzWith.of_dist_le_mul (by simpa using dist_restrict (L := M) hi)

theorem lip_sum : LipschitzWith 2 (fun p : Cell L × Cell M => sum p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun x y => (dist_sum ..).trans ?_
  rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
  exact add_le_add (le_max_left ..) (le_max_right ..)

end Cell
end LForm

omit [LocalCore C] [SemTensor C] [TailTensor C] in
theorem CForm.reframe_refl (x : CForm P) : reframe (.refl P) x = x :=
  (reframe_eq _).mpr ⟨(integral_aid ..).mpr le_rfl, (integral_aid ..).mpr le_rfl⟩

end

/-! ## Further operations -/

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}

theorem LForm.Cell.lip_tensor : ∃ c, LipschitzWith c
    (fun p : Cell L × Cell M => tensor p.1 p.2) := by
  obtain ⟨k,hk⟩ := CForm.exists_bound Q
  obtain ⟨h,hh⟩ := CForm.exists_bound P
  refine ⟨k.sqrt + h.sqrt, LipschitzWith.of_dist_le_mul fun x y =>
    (dist_tensor _ _ _ _ hk hh).trans ?_⟩
  rw [NNReal.coe_add, add_mul, Real.coe_sqrt, Real.coe_sqrt, Prod.dist_eq]
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

theorem CForm.reframe_sum_tensor (x : CForm P) (y : CForm Q) (z : CForm R) :
    reframe ((tRight R).bipIso P Q).symm (sum (tensor x z) (tensor y z)) =
      tensor (sum x y) z := by
  rw [reframe_eq, integral_from_sum, integral_to_sum]
  simp only [IsoA.symm_hom, IsoA.symm_inv, AF.bipIso_inl_inv, AF.bipIso_inr_inv,
    AF.bipIso_hom_fst, AF.bipIso_hom_snd]
  have h := (integral_aid z z).mpr le_rfl
  exact ⟨⟨(integral_inl ..).tensor h, (integral_inr ..).tensor h⟩,
    (integral_fst ..).tensor h, (integral_snd ..).tensor h⟩

end OAI.NumberTheory.Langlands
