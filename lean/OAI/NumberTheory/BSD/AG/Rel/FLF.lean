module
public import OAI.NumberTheory.BSD.AG.Rel.Shape
public import OAI.NumberTheory.BSD.AG.End.Isogeny
import OAI.NumberTheory.BSD.AG.End.FLFMapMore

/-!
# Multiplication maps on auxiliary powers
-/

public section
namespace OAI.NumberTheory.BSD.C11.AuxGeom
open AG

variable [Curve.IsogenyAPI]

theorem flf_curve {n : ℕ} (hn : n ≠ 0) :
    (n • Map.id : Map M M).hom.FLF (n^2) := by
  rw [← natCast_zsmul]
  exact Curve.flf_mul_nat (Curve.good_spec auxCurve Kalg) n hn

theorem flf_pow (ι : Type) [Fintype ι] {n : ℕ} (hn : n ≠ 0) :
    (n • Map.id : Map (pow ι) (pow ι)).hom.FLF ((n^2) ^ Fintype.card ι) := by
  rw [← Finset.card_univ,← Finset.prod_const]
  exact Hom.FLF.pi_endo (Spec Kalg)
    (g := fun _ : ι => n • Hom.id M.bare) (fun _ => flf_curve hn)

end OAI.NumberTheory.BSD.C11.AuxGeom
