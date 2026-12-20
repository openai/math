module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Level
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignAction
import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Grading flags: unconditional laws
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace MRP
open OAI.NumberTheory.ShaFiniteness
open Arr
variable [C.Tensor] [C.Rectangle] [Fintype J] {Λ : Type} [Fintype Λ]
variable {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {d : Display t X π}
namespace Display.Valid
variable (hd : d.Valid)
include hd

private def project (U : Set.Iic X.total.full) :
    WProd (fun r => Set.Iic (d.Y r).total.full) (fun _ => ⟨1, one_pos⟩) :=
  fun r => ⟨d.gradeCut r U, hd.gradeCut_le ..⟩

variable [C.Length] [C.ProductLength] [C.PureRects] [C.Complete]

private theorem project_grade : Grade t.Z.rk hd.project where
  nonneg := t.Z.rk_nonneg
  top := funext fun r => Subtype.ext (hd.gradeCut_full r)
  mono := fun _ _ h r => d.gradeCut_mono r h
  len_eq U := by
    rw [WProd.len_eq]; simp only [one_mul]
    exact hd.sum_len_gradeCut U.2

private theorem atCut_project (r F a) :
    (WProd.get (pushF hd.project F) r).atCut a = d.gradeCut r (F.atCut a) := by
  rw [OAI.NumberTheory.ShaFiniteness.F.atCut, WProd.cut_get, hd.project_grade.toPush.cut_pushF]
  rfl

private theorem get_project (r F) :
    WProd.get (pushF hd.project F) r = d.grade r F := by
  symm; exact Ob.ofCuts_eq fun _ => (hd.atCut_project ..).symm

theorem atCut_grade (r F a) :
    (d.grade r F).atCut a = d.gradeCut r (F.atCut a) := by
  rw [← hd.get_project, hd.atCut_project]

theorem sum_len_grade (F) :
    ∑ r, len (d.grade r F) = t.Z.rk * len F := by
  rw [← hd.project_grade.len_pushF, WProd.len_get]
  simp only [one_mul, hd.get_project]

theorem sum_dist_grade (F G) :
    ∑ r, dist (d.grade r F) (d.grade r G) ^ 2 ≤ t.Z.rk * dist F G ^ 2 := by
  convert hd.project_grade.toPush.dist_pushF_sq_le F G using 1
  rw [WProd.dist_sq_get]; simp only [one_mul, hd.get_project]

private theorem sign_grade (r u F) :
    (d.Y r).signFlag u (d.grade r F) = d.grade r (X.signFlag u F) :=
  atCut_ext fun a => by
    rw [((d.Y r).via_signFlag u).cut, hd.atCut_grade, hd.atCut_grade, (X.via_signFlag u).cut]
    exact hd.diagSign_gradeCut r u (F.atCut_le _)

theorem sum_dispSign_grade (F u) :
    ∑ r, ((d.Y r).dispSign (d.grade r F) u)^2 ≤ t.Z.rk * (X.dispSign F u)^2 := by
  simp_rw [Stack.dispSign_eq, hd.sign_grade]
  exact hd.sum_dist_grade ..

theorem grade_mono (r) : Monotone (d.grade r) := fun _ _ h => le_iff_atCut.mpr fun a => by
  rw [hd.atCut_grade, hd.atCut_grade]
  exact d.gradeCut_mono r (le_iff_atCut.mp h a)

theorem grade_anchor (r a) : d.grade r (anchor a) = anchor a :=
  atCut_ext fun _ => by
    rw [hd.atCut_grade, atCut_anchor, atCut_anchor]
    split
    · exact hd.gradeCut_full _
    · exact hd.gradeCut_bot _

theorem laws : d.Laws where
  rank_part := hd.rank_part
  sum_rank := hd.sum_rank
  sum_len_gradeCut := hd.sum_len_gradeCut
  gradeCut_box := hd.gradeCut_box
  atCut := hd.atCut_grade
  simple r F := by
    rw [simple_iff_atCut, simple_iff_atCut, funext (hd.atCut_grade r F)]
    exact fun h => (Set.range_comp (d.gradeCut r) F.atCut).symm ▸ h.image _
  cap r _ _ _ h :=
    ⟨(hd.grade_anchor ..).symm.le.trans (hd.grade_mono r h.1),
      (hd.grade_mono r h.2).trans (hd.grade_anchor ..).le⟩
  sum_len := hd.sum_len_grade
  sum_dispSign_sq := hd.sum_dispSign_grade
  sum_dispersion τ F := by
    unfold PermObj.dispersion
    rw [← expect_sum_comm, mul_expect]
    refine expect_le_expect fun u _ => ?_
    simp only [result]
    exact hd.sum_dispSign_grade F (fun s => PermCharge.parity (τ s) u)

end Display.Valid

theorem recordLaws : RecordLaws where
  exists_display ht X π := ht.exists_display X π
  laws hd := hd.laws

end MRP
end OAI.NumberTheory.BSD.RADCOM
