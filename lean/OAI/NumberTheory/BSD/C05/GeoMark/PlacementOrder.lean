module

public import OAI.NumberTheory.BSD.C05.GeoMark.Placement
import OAI.NumberTheory.BSD.C04.Herm.Det
import OAI.NumberTheory.BSD.C04.Herm.Reindex
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Positivity and determinants under placement
-/

public section
set_option autoImplicit false
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.MarkPlace
variable {ι : Type} [Finite ι] (p : MarkPlace ι) (A B : Herm ι ℚ)

theorem slice_put :
    (p.put A).slice p.scope p.scope = ((A.reindex p.eScope).cast ℂ).mat := by
  rw [put, mat, FMat.slice_pad]
  ext
  simp

theorem put_psd : (p.put A).PSD ↔ 0 ≤ A := by
  rw [(p.in_put A).psd_iff, slice_put, ← Herm.nonneg_iff, Herm.cast_nonneg_iff,
    Herm.reindex_nonneg_iff]

theorem put_nonneg : 0 ≤ p.put A ↔ 0 ≤ A := by
  rw [FMat.nonneg_iff, put_psd]

theorem put_le : p.put A ≤ p.put B ↔ A ≤ B := by
  rw [FMat.le_iff, ← put_sub, put_psd, sub_nonneg]

theorem put_pd : (p.put A).PD p.scope ↔ A.PD := by
  have e : (p.put A).PD p.scope ↔ ((p.put A).slice p.scope p.scope).PosDef :=
    ⟨fun h => h.slice, fun h => ⟨p.in_put A,h⟩⟩
  rw [e,slice_put, ← Herm.pd_iff,Herm.pd_cast_iff,Herm.pd_reindex_iff]

theorem det_put : (p.put A).det p.scope = A.det := by
  rw [FMat.det_eq, slice_put, ← Herm.det_eq, Herm.det_cast, Herm.det_reindex]
  simp

end OAI.NumberTheory.BSD.MarkPlace
