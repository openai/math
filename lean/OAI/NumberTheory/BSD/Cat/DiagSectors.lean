module

public import OAI.NumberTheory.BSD.Cat.DiagSigns
public import OAI.NumberTheory.BSD.Cat.Mat.Mask

/-!
# The sector diagonal decomposition

Signs, coarsenings and grades for the standard decomposition of a finite
direct sum. Combines the Diag and sectors interfaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open BSD

variable {C : Stage} {ι : Type} (X : ι → C.Obj)

section
variable [Finite ι]

theorem diag_maskHom : Diag (fun i => maskHom X {i}) where
  idem := (ortho_maskHom X).sq
  orth _ _ h := (ortho_maskHom X).mul h
  sum := by
    let := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype, sum_maskHom_one]

theorem diag_maskHom_mask (s : Set ι) :
    (diag_maskHom X).mask s = maskHom X s := by
  classical
  let := Fintype.ofFinite ι
  rw [← s.coe_toFinset, Diag.mask_coe, sum_maskHom]

theorem diag_maskHom_int_apply (w : ι → ℤ) (x : C.pi X) (i : ι) :
    (diag_maskHom X).int w x i = w i • x i := by
  classical
  let := Fintype.ofFinite ι
  change eval X i ((diag_maskHom X).int w x) = _
  rw [Diag.int_eq, finsum_eq_sum_of_fintype, Hom.sum_apply, map_sum]
  simp only [zsmul_eq_mul, Hom.mul_apply, End.intCast_apply, map_zsmul]
  simp [maskHom_apply]

theorem diag_maskHom_sign_apply (w : ι → ℤˣ) (x : C.pi X) (i : ι) :
    (diag_maskHom X).sign w x i = (w i : ℤ) • x i :=
  diag_maskHom_int_apply X _ _ _

end


variable [C.Full] [Fintype ι]

theorem diag_maskHom_blocks :
    (diag_maskHom X).blocks = sectors X := rfl

def sectorSigns [C.Rational] : (sectors X).Signs :=
  (diag_maskHom X).signs

theorem sectorSigns_act [C.Rational] (s : Set ι) (U) :
    (sectorSigns X).act s U =
      (maskHom X sᶜ - maskHom X s).map U := by
  show (diag_maskHom X).signs.act _ _ = _
  rw [Diag.signs_act, Diag.sign_tone, diag_maskHom_mask, diag_maskHom_mask]

section
variable {κ : Type*} [Fintype κ]

theorem diag_maskHom_coarsen_blocks (f : ι → κ) :
    ((diag_maskHom X).coarsen f).blocks = (sectors X).coarsen f :=
  ((diag_maskHom X).blocks_coarsen f).symm

/-- Formula for grading along a coarsening of the sectors. -/
theorem sectors_grade_coarsen [LinearOrder κ] (f : ι → κ) (U) :
    ((sectors X).coarsen f).grade U =
      ⨆ j, (maskHom X {i | f i = j}).map (U ⊓ (sectors X).mask {i | f i ≤ j}) := by
  rw [← diag_maskHom_coarsen_blocks, Diag.grade_eq_iSup]
  simp_rw [diag_maskHom_coarsen_blocks, Diag.cluster, diag_maskHom_mask, Blocks.mask_coarsen]
  rfl

end


variable [LinearOrder ι]

theorem eval_map_sectors_grade (U) (i : ι) :
    (eval X i).map ((sectors X).grade U) =
      (eval X i).map (U ⊓ (sectors X).mask (Set.Iic i)) := by
  have h : (eval X i).comp (maskHom X {i}) = eval X i := by
    exact Hom.ext fun x => maskHom_apply_of_mem X (Set.mem_singleton i) x
  rw [← h, Hom.comp_map, Hom.comp_map, ← diag_maskHom_blocks,
    (diag_maskHom X).proj_map_grade i]

theorem sectors_grade_eq_pi (U) :
    (sectors X).grade U =
      Cut.pi fun i => (eval X i).map (U ⊓ (sectors X).mask (Set.Iic i)) := by
  simp_rw [← eval_map_sectors_grade]
  exact (sectors_split_iff_pi X _).mp ((sectors X).split_grade U)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
